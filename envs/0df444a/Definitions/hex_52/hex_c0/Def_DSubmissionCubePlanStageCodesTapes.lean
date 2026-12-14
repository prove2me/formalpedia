-- Prove2me | Definitions.hex_52.hex_c0.Def_DSubmissionCubePlanStageCodesTapes
-- name    : DSubmissionCubePlanStageCodesTapes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:15:26.317677+00:00
-- url     : https://prove2.me/theorems/52c0e54a-4c25-50a8-bc9c-364de6999675
-- title:
--   D module Submission.Cube.PlanStageCodesTapes
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_56.hex_e5.Def_DSubmissionCubePlanStageCodesKit
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_18.hex_3d.Def_DSubmissionMultiscalePlanStageCodesRAM
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Stage A1 (codes), the code-list tapes and the bank tapes on any bench above `b1`

Cube port of `Multiscale/PlanStageCodesTapes.lean` (credit to its authors). -/

namespace Cube.PlanStageCodes
open Multiscale Multiscale.PlanStageCodes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.PlanCanList (ofList ofList_look filter_dry)
open Cube.PlannerSpec (b1 small)

noncomputable section

/-! ## Generic list tapes -/

theorem pair01_eq : ofList 0 [0, 1] = Tape.tab 2 fun j => j := by
  unfold ofList
  exact PlanCanList.tab_congr fun e he => by
    have he' : e < 2 := by simpa using he
    interval_cases e <;> rfl

theorem pair01_dry {ι : Type} {b : Bench false ι} {S : ι → ℕ} :
    b.Dry S (a w) fun _ => ofList 0 [0, 1] :=
  ((arrayNow (t := w) (Nick.wc 2) (fun _ j => j) (chop (Nick.wc 2)).close).congr fun _ =>
    pair01_eq.symm).dry (Small.const _ 2)

/-- Filter of a stored list by a derived word predicate. -/
theorem filterL_dry {κ : Type} {q : Bench false κ} {S : κ → ℕ} (X : κ → List ℕ)
    (hX : q.Dry S (a w) fun e => ofList 0 (X e)) (M : κ → ℕ) (hM : Small q.size M)
    (hMS : Small S M) (hl : ∀ e, (X e).length ≤ M e) (hb : ∀ e, ∀ x ∈ X e, x ≤ M e)
    (Q : κ → ℕ → ℕ)
    (hQ : ∀ v : During (fun e => (X e).length) → ℕ,
      (q.scan fun e => (X e).length).Grain (fun d => S d.i) v →
      (q.scan fun e => (X e).length).Grain (fun d => S d.i) fun d => Q d.i (v d)) :
    q.Dry S (a w) fun e => ofList 0 ((X e).filter fun x => decide (Q e x ≠ 0)) := by
  have hn : q.Grain S fun e => (X e).length := dryLen hX (hM.mono hl)
  have hnS : Small S fun e => (X e).length := hMS.mono hl
  let r := q.scan fun e => (X e).length
  have ir : r.Instant q During.i := Instant.scan q _
  have itx := lookG (b := r) (S := fun d => S d.i) (L := fun d : During _ => X d.i)
    (Dry.transfer hX ir) (chopG hn) (hM.reindex During.i) fun d => hb d.i
  have h := filter_dry (t := w) hn hnS (fun e j => decide (Q e ((X e).getD j 0) ≠ 0)) _
    (fun e j => (X e).getD j 0) (hQ _ itx).dry (fun d => by simp) itx.dry
  refine h.congr fun e => ?_
  conv_rhs => rw [PlanCanList.filter_eq_filter_range (X e) 0]
  rfl

section Tapes
variable {κ : Type} {q : Bench false κ} {f : κ → ℕ}

local notation "Sq" => fun e => small (f e)

theorem trG (n : κ → ℕ) {x : κ → ℕ} (hx : q.Grain (fun e => small (f e)) x) :
    (q.scan n).Grain (fun d => small (f d.i)) fun d => x d.i :=
  Grain.transfer (f := During.i) hx (Instant.scan q n)

theorem letT (g : q.Instant b1 f) {r : κ → ℕ} (hr : q.Grain (fun e => small (f e)) r)
    (hb : ∀ e, 2 ^ r e ≤ U (f e)) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (letCodes (r e)) := by
  have hrS : Small (fun e => small (f e)) r :=
    UqS.mono fun e => (Nat.lt_two_pow_self).le.trans (hb e)
  refine sufN_dry hr hrS (fun _ _ => [0, 1]) (fun _ j => 2 ^ j) pair01_dry
    (twoPowG (scanI g r) (chopG hr) fun d =>
      (Nat.pow_le_pow_right (by norm_num) d.hj.le).trans (hb d.i))
    (fun e => U (f e)) (Uq g) UqS (fun e s hs => ?_) (fun e j _ => ?_)
  · have h := letCodes_bound (r e) s hs
    have h2 : 2 ^ s ≤ U (f e) := (Nat.pow_le_pow_right (by norm_num) hs).trans (hb e)
    exact ⟨h.2.trans h2, fun x hx => ((h.1 x hx).le).trans h2⟩
  · have := twelve_le_U (f e)
    exact ⟨by simp; omega, fun x hx => by simp at hx; omega⟩

theorem OFT (g : q.Instant b1 f) {i p : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i)
    (hp : q.Grain (fun e => small (f e)) p) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (OF (f e) (i e) (p e)) := by
  have hL := letT g (rG g hp) fun e => two_pow_rL_le _ _
  have hF := filterL_dry (fun e => letCodes (rL (f e) (p e))) hL (fun e => U (f e)) (Uq g) UqS
    (fun e => (letCodes_len _).trans (two_pow_rL_le _ _))
    (fun e x hx => ((letCodes_lt _ x hx).le).trans (two_pow_rL_le _ _))
    (fun _ x => if 0 < x then 1 else 0) fun v hv => (Grain.wc 0).cmp hv
  refine (Dry.branch (eqG (blkG g hp) hi).dry single_dry hF).congr fun e => ?_
  unfold OF
  split_ifs
  · rfl
  · congr 1; exact List.filter_congr fun x _ => by split_ifs <;> simp_all

theorem OIT (g : q.Instant b1 f) {i p : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i)
    (hp : q.Grain (fun e => small (f e)) p) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (OI (f e) (i e) (p e)) :=
  (Dry.branch (eqG (blkG g hp) hi).dry single_dry
    (letT g (rG g hp) fun e => two_pow_rL_le _ _)).congr fun e => by unfold OI; split_ifs <;> rfl

theorem OBT {i p : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i)
    (g : q.Instant b1 f) (hp : q.Grain (fun e => small (f e)) p) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (OB (f e) (i e) (p e)) :=
  (Dry.branch (eqG (blkG g hp) hi).dry single_dry pair01_dry).congr fun e => by
    unfold OB; split_ifs <;> rfl

theorem LS' : Small (fun e => small (f e)) fun e => Policy.L (f e) := UqS.mono fun e => L_le_U _

theorem jS' : Small (fun d : During (fun e => Policy.L (f e)) => small (f d.i)) During.j :=
  (LS'.reindex During.i).mono fun d => d.hj.le

theorem formCT (g : q.Instant b1 f) {i : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (formC (f e) (i e)) := by
  have LG := (LN g).grain fun e => small (f e)
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG LG
  exact sufN_dry LG LS' (fun e => OF (f e) (i e)) (fun e p => wOff (f e) p)
    (OFT sc (trG _ hi) j) (twoPowG sc (offG sc j jS') fun d => two_pow_offL_le _ _)
    (fun e => U (f e)) (Uq g) UqS
    (fun e s hs => let h := labelSuf_bound (f e) (OF (f e) (i e)) (OF_bound _ _) s hs
      ⟨h.2.trans (W_le_U _), fun x hx => ((h.1 x hx).le).trans (W_le_U _)⟩)
    (fun e p _ => ⟨(OF_bound _ _ _).2.trans (two_pow_rL_le _ _),
      fun x hx => (((OF_bound _ _ _).1 x hx).le).trans (two_pow_rL_le _ _)⟩)

theorem formI0T (g : q.Instant b1 f) {i : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (formI0 (f e) (i e)) := by
  have LG := (LN g).grain fun e => small (f e)
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG LG
  exact sufN_dry LG LS' (fun e => OI (f e) (i e)) (fun e p => wOff (f e) p)
    (OIT sc (trG _ hi) j) (twoPowG sc (offG sc j jS') fun d => two_pow_offL_le _ _)
    (fun e => U (f e)) (Uq g) UqS
    (fun e s hs => let h := labelSuf_bound (f e) (OI (f e) (i e)) (OI_bound _ _) s hs
      ⟨h.2.trans (W_le_U _), fun x hx => ((h.1 x hx).le).trans (W_le_U _)⟩)
    (fun e p _ => ⟨(OI_bound _ _ _).2.trans (two_pow_rL_le _ _),
      fun x hx => (((OI_bound _ _ _).1 x hx).le).trans (two_pow_rL_le _ _)⟩)

theorem formSzG (g : q.Instant b1 f) {c : κ → ℕ} (hc : q.Grain (fun e => small (f e)) c) :
    q.Grain (fun e => small (f e)) fun e => formSz (f e) (c e) := by
  have LG := (LN g).grain fun e => small (f e)
  have sc := scanI g fun e => Policy.L (f e)
  have t := (Grain.wc 0).cmp (digG sc (trG _ hc) (chopG LG) jS')
  exact Multiscale.PlanCanParams.sumG LG LS' (fun e p => if 0 < dig (f e) (c e) p then 1 else 0) t.dry
    ((Uq g).mono fun e => (sum_le_of_le_one _ _ fun p => by split_ifs <;> simp).trans (L_le_U _))

theorem formIT (g : q.Instant b1 f) {i s : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i)
    (hs : q.Grain (fun e => small (f e)) s) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (formI (f e) (i e) (s e)) := by
  have hb := labelSuf_bound
  exact filterL_dry (fun e => formI0 (f e) (i e)) (formI0T g hi) (fun e => U (f e)) (Uq g) UqS
    (fun e => (labelSuf_bound _ _ (OI_bound _ _) _ le_rfl).2.trans (W_le_U _))
    (fun e x hx => ((labelSuf_bound _ _ (OI_bound _ _) _ le_rfl).1 x hx).le.trans (W_le_U _))
    (fun e c => eqN (formSz (f e) c) (s e))
    fun v hv => eqG (formSzG (scanI g _) hv) (trG _ hs)

theorem flipCT (g : q.Instant b1 f) {i : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (flipC (f e) (i e)) := by
  have LG := (LN g).grain fun e => small (f e)
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG LG
  have h2 : ∀ k : ℕ, 2 ^ Policy.L k ≤ U k := fun k => two_pow_le_U_of_le_L _ _ le_rfl
  exact sufN_dry LG LS' (fun e => OB (f e) (i e)) (fun _ p => 2 ^ p)
    (OBT (trG _ hi) sc j) (twoPowG sc j fun d => two_pow_le_U_of_le_L _ _ d.hj.le)
    (fun e => U (f e)) (Uq g) UqS
    (fun e s hs => let h := flipSuf_bound (f e) (i e) s hs
      ⟨h.2.trans (h2 _), fun x hx => ((h.1 x hx).le).trans (h2 _)⟩)
    (fun e p _ => ⟨(OB_bound _ _ _).2.trans ((twelve_le_U _).trans' (by norm_num)),
      fun x hx => (((OB_bound _ _ _).1 x hx).le).trans ((twelve_le_U _).trans' (by norm_num))⟩)

theorem flipC_len (k i : ℕ) : (flipC k i).length ≤ 2 ^ Policy.L k :=
  (flipSuf_bound k i _ le_rfl).2

theorem flipPT (g : q.Instant b1 f) {i : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (flipP (f e) (i e)) := by
  have hC := flipCT g hi
  have h2 : ∀ k : ℕ, 2 ^ Policy.L k ≤ U k := fun k => two_pow_le_U_of_le_L _ _ le_rfl
  have hn : q.Grain (fun e => small (f e)) fun e => (flipC (f e) (i e)).length :=
    dryLen hC ((Uq g).mono fun e => (flipC_len _ _).trans (h2 _))
  have hnn := hn.mul hn
  have hsq : ∀ e, (flipC (f e) (i e)).length * (flipC (f e) (i e)).length ≤ U (f e) := fun e =>
    (Nat.mul_le_mul (flipC_len _ _) (flipC_len _ _)).trans ((sq_le_W2 _).trans (W2_le_U _))
  have hnnS : Small (fun e => small (f e)) fun e =>
      (flipC (f e) (i e)).length * (flipC (f e) (i e)).length := UqS.mono hsq
  let n2 := fun e => (flipC (f e) (i e)).length * (flipC (f e) (i e)).length
  have sc := scanI g n2
  have j := chopG hnn
  have ir : (q.scan n2).Instant q During.i := Instant.scan q _
  have hCb : ∀ e, ∀ x ∈ flipC (f e) (i e), x ≤ U (f e) := fun e x hx =>
    ((flipSuf_bound _ _ _ le_rfl).1 x hx).le.trans (h2 _)
  have l1 := lookG (b := q.scan n2) (S := fun d => small (f d.i))
    (L := fun d : During n2 => flipC (f d.i) (i d.i)) (Dry.transfer hC ir)
    (j.div (trG _ hn)) ((Uq g).reindex During.i) fun d => hCb d.i
  have l2 := lookG (b := q.scan n2) (S := fun d => small (f d.i))
    (L := fun d : During n2 => flipC (f d.i) (i d.i)) (Dry.transfer hC ir)
    (j.residue (trG _ hn)) ((Uq g).reindex During.i) fun d => hCb d.i
  have P2 := twoPowG sc (trG _ ((LN g).grain fun e => small (f e))) fun d => h2 _
  have ent := l1.add (P2.mul l2)
  refine (arrayG (t := w) hnn hnnS (fun e e' =>
    (flipC (f e) (i e)).getD (e' / (flipC (f e) (i e)).length) 0 +
      2 ^ Policy.L (f e) * (flipC (f e) (i e)).getD (e' % (flipC (f e) (i e)).length) 0)
    ent.dry).congr fun e => ?_
  unfold flipP
  rw [ofList_flatMap_map]

theorem flipDG (g : q.Instant b1 f) {i δ : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i)
    (hδ : q.Grain (fun e => small (f e)) δ) :
    q.Grain (fun e => small (f e)) fun e => flipD (f e) (i e) (δ e) := by
  have LG := (LN g).grain fun e => small (f e)
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG LG
  have t := (eqG (blkG sc j) (trG _ hi)).mul
    (bitG sc (trG _ hδ) j fun d => two_pow_le_U_of_le_L _ _ d.hj.le)
  exact Multiscale.PlanCanParams.sumG LG LS' (fun e p => eqN (blkL (f e) p) (i e) * bitN (δ e) p) t.dry
    ((Uq g).mono fun e => (sum_le_of_le_one _ _ fun p =>
      (Nat.mul_le_mul (eqN_le _ _) (bitN_le _ _)).trans (by norm_num)).trans (L_le_U _))

theorem flipIT (g : q.Instant b1 f) {i s : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i)
    (hs : q.Grain (fun e => small (f e)) s) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (flipI (f e) (i e) (s e)) := by
  have h2 : ∀ k : ℕ, 2 ^ Policy.L k ≤ U k := fun k => two_pow_le_U_of_le_L _ _ le_rfl
  exact filterL_dry (fun e => flipP (f e) (i e)) (flipPT g hi) (fun e => U (f e)) (Uq g) UqS
    (fun e => (flipP_bound _ _).2.trans ((sq_le_W2 _).trans (W2_le_U _)))
    (fun e x hx => ((flipP_bound _ _).1 x hx).le.trans ((sq_le_W2 _).trans (W2_le_U _)))
    (fun e x => eqN (flipD (f e) (i e) (x / 2 ^ Policy.L (f e))) (s e))
    fun v hv => eqG (flipDG (scanI g _) (trG _ hi)
      (hv.div (twoPowG (scanI g _) (trG _ ((LN g).grain fun e => small (f e))) fun d => h2 _)))
      (trG _ hs)

theorem sizeG (g : q.Instant b1 f) {i : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i) :
    q.Grain (fun e => small (f e)) fun e => sizeN (f e) (i e) := by
  have LG := (LN g).grain fun e => small (f e)
  have sc := scanI g fun e => Policy.L (f e)
  exact Multiscale.PlanCanParams.sumG LG LS' (fun e p => eqN (blkL (f e) p) (i e))
    (eqG (blkG sc (chopG LG)) (trG _ hi)).dry
    ((Uq g).mono fun e => (sum_le_of_le_one _ _ fun p => eqN_le _ _).trans (L_le_U _))

/-! ## The bank tapes -/

theorem formBT (g : q.Instant b1 f) {i s : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i)
    (hs : q.Grain (fun e => small (f e)) s) (hsL : ∀ e, s e ≤ Policy.L (f e)) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (formB (f e) (i e) (s e)) := by
  have hI := formIT g hi hs
  have hlen : q.Grain (fun e => small (f e)) fun e => (formI (f e) (i e) (s e)).length :=
    dryLen hI ((Uq g).mono fun e => (formI_len_W _ _ _).trans (W_le_U _))
  have hlog := (hlen.logtwo (UqS.mono fun e => (formI_len_W _ _ _).trans (W_le_U _)))
  have hfuel : q.Grain (fun e => small (f e)) fun e => formFuelN (f e) (i e) (s e) :=
    ((twoPowG g hs fun e => two_pow_le_U_of_le_L _ _ (hsL e)).mul (hlog.add (Grain.wc 1))).add
      (Grain.wc 1)
  exact greedy_dry (fun e => formC (f e) (i e)) (fun e => formI (f e) (i e) (s e))
    (fun e => formFuelN (f e) (i e) (s e)) (fun e => formF (f e)) (formCT g hi) hI hfuel
    (UqS.mono fun e => (formFuel_le _ _ _ (hsL e)).trans_eq rfl) (fun e => U (f e)) (Uq g) UqS
    (fun e => (formC_bound _ _).2.trans (W2_le_U _)) (fun e => (formI_bound _ _ _).2.trans (W2_le_U _))
    (fun e x hx => ((formC_bound _ _).1 x hx).trans (W2_le_U _))
    (fun e x hx => ((formI_bound _ _ _).1 x hx).trans (W2_le_U _))
    fun r h u v hr hu hv => formFG (Instant.next hr g) hu hv

theorem flipBT (g : q.Instant b1 f) {i s : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i)
    (hs : q.Grain (fun e => small (f e)) s) (hsL : ∀ e, s e ≤ Policy.L (f e)) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (flipB (f e) (i e) (s e)) := by
  have hI := flipIT g hi hs
  have hlen : q.Grain (fun e => small (f e)) fun e => (flipI (f e) (i e) (s e)).length :=
    dryLen hI ((Uq g).mono fun e => (flipI_bound _ _ _).2.trans (W2_le_U _))
  have hlog := (hlen.logtwo (UqS.mono fun e => (flipI_bound _ _ _).2.trans (W2_le_U _)))
  have hfuel : q.Grain (fun e => small (f e)) fun e => flipFuelN (f e) (i e) (s e) :=
    ((((sizeG g hi).add (Grain.wc 1)).mul
      (twoPowG g hs fun e => two_pow_le_U_of_le_L _ _ (hsL e))).mul (hlog.add (Grain.wc 1))).add
      (Grain.wc 1)
  exact greedy_dry (fun e => flipC (f e) (i e)) (fun e => flipI (f e) (i e) (s e))
    (fun e => flipFuelN (f e) (i e) (s e)) (fun e => flipF (f e) (i e)) (flipCT g hi) hI hfuel
    (UqS.mono fun e => (flipFuel_le _ _ _ (hsL e)).trans_eq rfl) (fun e => U (f e)) (Uq g) UqS
    (fun e => (flipC_bound _ _).2.trans (W2_le_U _)) (fun e => (flipI_bound _ _ _).2.trans (W2_le_U _))
    (fun e x hx => ((flipC_bound _ _).1 x hx).trans (W2_le_U _))
    (fun e x hx => ((flipI_bound _ _ _).1 x hx).trans (W2_le_U _))
    fun r h u v hr hu hv =>
      flipFG (Instant.next hr g) (Grain.transfer (f := h) hi hr) hu hv

end Tapes

end

end Cube.PlanStageCodes


