-- Prove2me | Definitions.hex_eb.hex_81.Def_DSubmissionCubePlanStageKeysRAM
-- name    : DSubmissionCubePlanStageKeysRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:19:59.360895+00:00
-- url     : https://prove2.me/theorems/eb81f4a9-c924-5a4c-aa29-1bc80982b3bc
-- title:
--   D module Submission.Cube.PlanStageKeysRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e6.hex_b4.Def_DSubmissionCubePlanStageKeysPure
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_52.hex_c0.Def_DSubmissionCubePlanStageCodesTapes
import Definitions.hex_34.hex_7f.Def_DSubmissionCubePlanStageCodesLists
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

/-! # Stage A2 (keys), word derivations on any bench above `b2`

Cube port of `Multiscale/PlanStageKeysRAM.lean` (credit to its authors).

Every word of `PlanStageKeysPure` (`nq`, `maskN`, `cardN`, `commonN`, `ellN`, `locN`, `sepN`,
`admN`, `formIdxN`, `flipIdxN`, `keyEqN`, …) is a `Grain` (measure `small`) on every bench `q`
with `q.Instant b2 f`, in the style of `PlanStageCodesKit`. The bank tapes are read from the
`codes` value of `b2` (`FLT`, `GLT`). -/

namespace Cube.PlanStageKeys
open Multiscale Multiscale.PlanStageCodes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.PlanCanList (ofList optEnc ofList_look filter_dry find_dry count_grain)
open Cube.PlannerSpec (b1 b2 small Sh Bk)
open Cube.PlanStageCodes

noncomputable section

/-! ## Bounds -/

theorem FL_len (k i s : ℕ) (hs : s ≤ Policy.L k) : (FL k i s).length ≤ U k := by
  rw [FL, List.length_map]
  exact (Cover.greedy_length _ _ _ _).trans ((formFuel_eq k i s).trans_le (formFuel_le k i s hs))

theorem GL_len (k i s : ℕ) (hs : s ≤ Policy.L k) : (GLs k i s).length ≤ U k := by
  rw [GLs, List.length_map]
  exact (Cover.greedy_length _ _ _ _).trans ((flipFuel_eq k i s).trans_le (flipFuel_le k i s hs))

theorem FL_mem (k i s : ℕ) : ∀ x ∈ FL k i s, x ≤ U k := fun x hx => by
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hx
  exact ((Sh k).labelCode_lt ℓ).le.trans (W_le_U k)

theorem GL_mem (k i s : ℕ) : ∀ x ∈ GLs k i s, x ≤ U k := fun x hx => by
  obtain ⟨φ, -, rfl⟩ := List.mem_map.1 hx
  exact (flipCode_lt φ).le.trans ((two_pow_L_le_W k).trans (W_le_U k))

theorem getD_le_U {L : List ℕ} {M : ℕ} (h : ∀ x ∈ L, x ≤ M) (e : ℕ) : L.getD e 0 ≤ M :=
  getD_le_of_bound L e M h

section Kit
variable {κ : Type} {q : Bench false κ} {f : κ → ℕ}

theorem g1of (g : q.Instant b2 f) : q.Instant b1 f :=
  Instant.next g (Instant.extend b1 PlannerSpec.codes)

theorem scanI2 (g : q.Instant b2 f) (n : κ → ℕ) : (q.scan n).Instant b2 fun d => f d.i :=
  Instant.next (Instant.scan q n) g

theorem codesM (g : q.Instant b2 f) :
    q.Moves (fun _ => 0) PlannerSpec.TCodes fun e => PlannerSpec.codes (f e) :=
  Moves.transfer (P := fun _ => 0) (Moves.snd (envNow b2)) g

theorem WN (g : q.Instant b1 f) : q.Nick fun e => WidthPlan.W (f e) :=
  ⟨(prmM g).snd.snd.snd.snd.snd.snd.snd.snd.fst, (Uq g).mono fun e => W_le_U _⟩

/-- A sum over the positions `p < L`. -/
theorem sumLG (g : q.Instant b1 f) (t : κ → ℕ → ℕ)
    (ht : (q.scan fun e => Policy.L (f e)).Grain (fun d => small (f d.i)) fun d => t d.i d.j)
    (hb : ∀ e, ∑ p ∈ range (Policy.L (f e)), t e p ≤ U (f e)) :
    q.Grain (fun e => small (f e)) fun e => ∑ p ∈ range (Policy.L (f e)), t e p :=
  Multiscale.PlanCanParams.sumG ((LN g).grain _) LS' t ht.dry ((Uq g).mono hb)

theorem dS' : Small (fun e => small (f e)) fun e => Policy.d (f e) := UqS.mono fun e => d_le_U _

/-- A sum over the blocks `i < d`. -/
theorem sumDG (g : q.Instant b1 f) (t : κ → ℕ → ℕ)
    (ht : (q.scan fun e => Policy.d (f e)).Grain (fun d => small (f d.i)) fun d => t d.i d.j)
    (hb : ∀ e, ∑ i ∈ range (Policy.d (f e)), t e i ≤ U (f e)) :
    q.Grain (fun e => small (f e)) fun e => ∑ i ∈ range (Policy.d (f e)), t e i :=
  Multiscale.PlanCanParams.sumG ((dN g).grain _) dS' t ht.dry ((Uq g).mono hb)

theorem sum_L_le (k : ℕ) (t : ℕ → ℕ) (h : ∀ p, t p ≤ 1) : ∑ p ∈ range (Policy.L k), t p ≤ U k :=
  (sum_le_of_le_one _ _ h).trans (L_le_U k)

theorem b01 {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) : x * y ≤ 1 := by
  interval_cases x <;> interval_cases y <;> simp

theorem nqG (g : q.Instant b1 f) {c₁ c₂ p : κ → ℕ} (h₁ : q.Grain (fun e => small (f e)) c₁)
    (h₂ : q.Grain (fun e => small (f e)) c₂) (hp : q.Grain (fun e => small (f e)) p)
    (hpS : Small (fun e => small (f e)) p) :
    q.Grain (fun e => small (f e)) fun e => nq (f e) (c₁ e) (c₂ e) (p e) :=
  Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (eqG (digG g h₁ hp hpS) (digG g h₂ hp hpS))

section Pair
variable (g : q.Instant b1 f) {c₁ c₂ : κ → ℕ} (h₁ : q.Grain (fun e => small (f e)) c₁)
  (h₂ : q.Grain (fun e => small (f e)) c₂)
include g h₁ h₂

theorem nqL : (q.scan fun e => Policy.L (f e)).Grain (fun d => small (f d.i))
    fun d => nq (f d.i) (c₁ d.i) (c₂ d.i) d.j :=
  nqG (scanI g _) (trG _ h₁) (trG _ h₂) (chopG ((LN g).grain fun e => small (f e))) jS'

theorem maskNG : q.Grain (fun e => small (f e)) fun e => maskN (f e) (c₁ e) (c₂ e) := by
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG ((LN g).grain fun e => small (f e))
  refine sumLG g (fun e p => nq (f e) (c₁ e) (c₂ e) p * 2 ^ p)
    ((nqL g h₁ h₂).mul (twoPowG sc j fun d => two_pow_le_U_of_le_L _ _ d.hj.le)) fun e => ?_
  show maskN _ _ _ ≤ _
  rw [maskN_eq]
  exact ((maskCode_lt _).le.trans (two_pow_L_le_W _)).trans (W_le_U _)

theorem cardNG : q.Grain (fun e => small (f e)) fun e => cardN (f e) (c₁ e) (c₂ e) :=
  sumLG g (fun e p => nq (f e) (c₁ e) (c₂ e) p) (nqL g h₁ h₂) fun e =>
    sum_L_le _ _ fun _ => nq_le _ _ _ _

theorem commonNG : q.Grain (fun e => small (f e)) fun e => commonN (f e) (c₁ e) (c₂ e) := by
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG ((LN g).grain fun e => small (f e))
  refine sumLG g (fun e p => (1 - nq (f e) (c₁ e) (c₂ e) p) * dig (f e) (c₁ e) p * 2 ^ offL (f e) p)
    (((Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (nqL g h₁ h₂)).mul (digG sc (trG _ h₁) j jS')).mul
      (twoPowG sc (offG sc j jS') fun d => two_pow_offL_le _ _)) fun e => ?_
  show commonN _ _ _ ≤ _
  rw [commonN_eq]
  exact ((Sh _).labelCode_lt _).le.trans (W_le_U _)

theorem ellNG : q.Grain (fun e => small (f e)) fun e => ellN (f e) (c₁ e) (c₂ e) := by
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG ((LN g).grain fun e => small (f e))
  refine sumLG g (fun e p => nq (f e) (c₁ e) (c₂ e) p * (rL (f e) p - 1))
    ((nqL g h₁ h₂).mul (Multiscale.PlanCanParams.grain_sub (rG sc j) (Grain.wc 1))) fun e => ?_
  refine le_trans ?_ (lb_le_U _)
  rw [labelBits_eq']
  exact sum_le_sum fun p _ => (Nat.mul_le_mul_right _ (nq_le _ _ _ _)).trans (by omega)

theorem locNG {i : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i) :
    q.Grain (fun e => small (f e)) fun e => locN (f e) (c₁ e) (c₂ e) (i e) := by
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG ((LN g).grain fun e => small (f e))
  exact sumLG g (fun e p => eqN (blkL (f e) p) (i e) * nq (f e) (c₁ e) (c₂ e) p)
    ((eqG (blkG sc j) (trG _ hi)).mul (nqL g h₁ h₂)) fun e =>
      sum_L_le _ _ fun _ => b01 (eqN_le _ _) (nq_le _ _ _ _)

theorem dOffNG {p : κ → ℕ} (hp : q.Grain (fun e => small (f e)) p)
    (hpS : Small (fun e => small (f e)) p) :
    q.Grain (fun e => small (f e)) fun e => dOffN (f e) (c₁ e) (c₂ e) (p e) := by
  have sc := scanI g p
  have j := chopG hp
  have jS : Small (fun d : During p => small (f d.i)) During.j := (hpS.reindex During.i).mono fun d => d.hj.le
  refine Multiscale.PlanCanParams.sumG hp hpS (fun e q => nq (f e) (c₁ e) (c₂ e) q * (rL (f e) q - 1))
    ((nqG sc (trG _ h₁) (trG _ h₂) j jS).mul (Multiscale.PlanCanParams.grain_sub (rG sc j) (Grain.wc 1))).dry
    ((Uq g).mono fun e => ?_)
  refine le_trans ?_ ((offL_le (f e) (p e)).trans (lb_le_U _))
  exact sum_le_sum fun q _ => (Nat.mul_le_mul_right _ (nq_le _ _ _ _)).trans (by omega)

end Pair

theorem optEnc_snd (o : Option ℕ) : (optEnc o).2 = o.getD 0 := by cases o <;> rfl

theorem find_getD_le (P : ℕ → Bool) (n : ℕ) : ((List.range n).find? P).getD 0 ≤ n := by
  rw [← optEnc_snd]; exact PlanCanList.optEnc_find_snd_lt P n

theorem ite_lt_one_ne (x : ℕ) : ((if x < 1 then 1 else 0) ≠ 0) ↔ x = 0 := by
  split_ifs <;> omega

/-! ## Separation, admissibility -/

section Words
variable (g : q.Instant b1 f) {c₁ c₂ i : κ → ℕ} (h₁ : q.Grain (fun e => small (f e)) c₁)
  (h₂ : q.Grain (fun e => small (f e)) c₂) (hi : q.Grain (fun e => small (f e)) i)
include g h₁ h₂ hi

theorem sepNG {l : κ → ℕ} (hl : q.Grain (fun e => small (f e)) l) :
    q.Grain (fun e => small (f e)) fun e => sepN (f e) (l e) (c₁ e) (c₂ e) (i e) := by
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG ((LN g).grain fun e => small (f e))
  have pd : ∀ {c : κ → ℕ}, q.Grain (fun e => small (f e)) c →
      (q.scan fun e => Policy.L (f e)).Grain (fun d => small (f d.i)) fun d =>
        pdot (rL (f d.i) d.j) (dig (f d.i) (l d.i) d.j) (dig (f d.i) (c d.i) d.j) := fun hc =>
    pdotG sc (rG sc j) (fun d => two_pow_rL_le _ _) (digG sc (trG _ hl) j jS') (digG sc (trG _ hc) j jS')
  exact sumLG g _ (((eqG (blkG sc j) (trG _ hi)).mul (nqL g h₁ h₂)).mul
    (Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (((pd h₁).add (pd h₂)).residue (Grain.wc 2)))) fun e =>
      sum_L_le _ _ fun _ => b01 (b01 (eqN_le _ _) (nq_le _ _ _ _)) (by omega)

theorem colL {l φ : κ → ℕ} (hl : q.Grain (fun e => small (f e)) l)
    (hφ : q.Grain (fun e => small (f e)) φ) :
    (q.scan fun e => Policy.L (f e)).Grain (fun d => small (f d.i)) fun d =>
      colN (f d.i) (l d.i) (φ d.i) (c₁ d.i) d.j := by
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG ((LN g).grain fun e => small (f e))
  exact ((pdotG sc (rG sc j) (fun d => two_pow_rL_le _ _) (digG sc (trG _ hl) j jS')
    (digG sc (trG _ h₁) j jS')).add
      (bitG sc (trG _ hφ) j fun d => two_pow_le_U_of_le_L _ _ d.hj.le)).residue (Grain.wc 2)

theorem admNG {l φ : κ → ℕ} (hl : q.Grain (fun e => small (f e)) l)
    (hφ : q.Grain (fun e => small (f e)) φ) :
    q.Grain (fun e => small (f e)) fun e => admN (f e) (φ e) (l e) (c₁ e) (c₂ e) (i e) := by
  have sc := scanI g fun e => Policy.L (f e)
  have j := chopG ((LN g).grain fun e => small (f e))
  have col := colL g h₁ h₂ hi hl hφ
  have cle : ∀ e p, colN (f e) (l e) (φ e) (c₁ e) p ≤ 1 := fun e p => by unfold colN; omega
  have A := sumLG g (fun e p => eqN (blkL (f e) p) (i e) * nq (f e) (c₁ e) (c₂ e) p *
      colN (f e) (l e) (φ e) (c₁ e) p) (((eqG (blkG sc j) (trG _ hi)).mul (nqL g h₁ h₂)).mul col)
    fun e => sum_L_le _ _ fun p => b01 (b01 (eqN_le _ _) (nq_le _ _ _ _)) (cle e p)
  have R := sumLG g (fun e p => eqN (blkL (f e) p) (i e) * (1 - nq (f e) (c₁ e) (c₂ e) p) *
      (1 - colN (f e) (l e) (φ e) (c₁ e) p))
    (((eqG (blkG sc j) (trG _ hi)).mul (Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (nqL g h₁ h₂))).mul
      (Multiscale.PlanCanParams.grain_sub (Grain.wc 1) col))
    fun e => sum_L_le _ _ fun p => b01 (b01 (eqN_le _ _) (by omega)) (by omega)
  exact (A.cmp (Grain.wc 1)).mul (eqG R ((Multiscale.PlanCanParams.grain_sub (sizeG g hi)
    (locNG g h₁ h₂ hi)).div (Grain.wc 2)))

end Words

/-! ## The bank tapes of `codes` -/

section Banks
variable (g : q.Instant b2 f) {i s : κ → ℕ} (hi : q.Grain (fun e => small (f e)) i)
  (hs : q.Grain (fun e => small (f e)) s) (hid : ∀ e, i e < Policy.d (f e))
  (hsz : ∀ e, s e ≤ sizeN (f e) (i e))
include g hi hs hid hsz

theorem bankLook (e : κ) :
    ((PlannerSpec.codes (f e)).2.look (i e) (Ty.blank (a PlannerSpec.TBank))).look (s e)
      (Ty.blank PlannerSpec.TBank) = (ofList 0 (FL (f e) (i e) (s e)), ofList 0 (GLs (f e) (i e) (s e))) := by
  have h1 : i e < (Sh (f e)).d := hid e
  have h2 : s e < (Sh (f e)).size (i e) + 1 := by rw [size_eq]; have := hsz e; omega
  simp only [PlannerSpec.codes, Tape.look_tab, h1, h2, if_true]
  rfl

theorem FLT : q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (FL (f e) (i e) (s e)) :=
  (Dry.fst (Dry.look (Dry.look (Dry.snd ((codesM g).dunes (fun e => small (f e)))) hi.dry)
    hs.dry)).congr fun e => by rw [bankLook g hi hs hid hsz]

theorem GLT : q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (GLs (f e) (i e) (s e)) :=
  (Dry.snd (Dry.look (Dry.look (Dry.snd ((codesM g).dunes (fun e => small (f e)))) hi.dry)
    hs.dry)).congr fun e => by rw [bankLook g hi hs hid hsz]

end Banks

/-! ## First form, first flip -/

section Search
variable (g : q.Instant b2 f) {c₁ c₂ i : κ → ℕ} (h₁ : q.Grain (fun e => small (f e)) c₁)
  (h₂ : q.Grain (fun e => small (f e)) c₂) (hi : q.Grain (fun e => small (f e)) i)
  (hid : ∀ e, i e < Policy.d (f e))
include g h₁ h₂ hi hid

theorem sL (e : κ) : sOf (f e) (c₁ e) (c₂ e) (i e) ≤ Policy.L (f e) := locN_le _ _ _ _

theorem FLs : q.Dry (fun e => small (f e)) (a w) fun e =>
    ofList 0 (FL (f e) (i e) (sOf (f e) (c₁ e) (c₂ e) (i e))) :=
  FLT g hi (locNG (g1of g) h₁ h₂ hi) hid fun _ => locN_le_size _ _ _ _

theorem GLs' : q.Dry (fun e => small (f e)) (a w) fun e =>
    ofList 0 (GLs (f e) (i e) (sOf (f e) (c₁ e) (c₂ e) (i e))) :=
  GLT g hi (locNG (g1of g) h₁ h₂ hi) hid fun _ => locN_le_size _ _ _ _

theorem formIdxG : q.Grain (fun e => small (f e)) fun e => formIdxN (f e) (c₁ e) (c₂ e) (i e) := by
  have g1 := g1of g
  have T := FLs g h₁ h₂ hi hid
  have hb : ∀ e, (FL (f e) (i e) (sOf (f e) (c₁ e) (c₂ e) (i e))).length ≤ U (f e) :=
    fun e => FL_len _ _ _ (sL g h₁ h₂ hi hid e)
  have hn := dryLen T ((Uq g1).mono hb)
  have hnS := (UqS (f := f)).mono hb
  have ir := Instant.scan q fun e => (FL (f e) (i e) (sOf (f e) (c₁ e) (c₂ e) (i e))).length
  have ent := lookG (b := q.scan fun e => (FL (f e) (i e) (sOf (f e) (c₁ e) (c₂ e) (i e))).length)
    (S := fun d => small (f d.i))
    (L := fun d : During _ => FL (f d.i) (i d.i) (sOf (f d.i) (c₁ d.i) (c₂ d.i) (i d.i)))
    (Dry.transfer T ir) (chopG hn) ((Uq g1).reindex During.i) fun d => FL_mem (f d.i) (i d.i) _
  have pv := (sepNG (scanI g1 _) (trG _ h₁) (trG _ h₂) (trG _ hi) ent).cmp (Grain.wc 1)
  have hf := find_dry hn hnS (fun e j => decide (sepN (f e)
    ((FL (f e) (i e) (sOf (f e) (c₁ e) (c₂ e) (i e))).getD j 0) (c₁ e) (c₂ e) (i e) = 0)) _ pv.dry
    fun d => by rw [ite_lt_one_ne, decide_eq_true_iff]
  exact ⟨(Dry.snd hf).congr fun e => optEnc_snd _,
    (Uq g1).mono fun e => (find_getD_le _ _).trans (hb e)⟩

theorem formCodeG : q.Grain (fun e => small (f e)) fun e => formCodeN (f e) (c₁ e) (c₂ e) (i e) :=
  lookG (FLs g h₁ h₂ hi hid) (formIdxG g h₁ h₂ hi hid) (Uq (g1of g)) fun e => FL_mem _ _ _

theorem flipIdxG : q.Grain (fun e => small (f e)) fun e => flipIdxN (f e) (c₁ e) (c₂ e) (i e) := by
  have g1 := g1of g
  have T := GLs' g h₁ h₂ hi hid
  have hb : ∀ e, (GLs (f e) (i e) (sOf (f e) (c₁ e) (c₂ e) (i e))).length ≤ U (f e) :=
    fun e => GL_len _ _ _ (sL g h₁ h₂ hi hid e)
  have hn := dryLen T ((Uq g1).mono hb)
  have hnS := (UqS (f := f)).mono hb
  have ir := Instant.scan q fun e => (GLs (f e) (i e) (sOf (f e) (c₁ e) (c₂ e) (i e))).length
  have ent := lookG (b := q.scan fun e => (GLs (f e) (i e) (sOf (f e) (c₁ e) (c₂ e) (i e))).length)
    (S := fun d => small (f d.i))
    (L := fun d : During _ => GLs (f d.i) (i d.i) (sOf (f d.i) (c₁ d.i) (c₂ d.i) (i d.i)))
    (Dry.transfer T ir) (chopG hn) ((Uq g1).reindex During.i) fun d => GL_mem (f d.i) (i d.i) _
  have pv := admNG (scanI g1 _) (trG _ h₁) (trG _ h₂) (trG _ hi) (trG _ (formCodeG g h₁ h₂ hi hid)) ent
  have hf := find_dry hn hnS (fun e j => decide (admN (f e)
    ((GLs (f e) (i e) (sOf (f e) (c₁ e) (c₂ e) (i e))).getD j 0) (formCodeN (f e) (c₁ e) (c₂ e) (i e))
      (c₁ e) (c₂ e) (i e) ≠ 0)) _ pv.dry fun d => by rw [decide_eq_true_iff]
  exact ⟨(Dry.snd hf).congr fun e => optEnc_snd _,
    (Uq g1).mono fun e => (find_getD_le _ _).trans (hb e)⟩

end Search

/-! ## Key equality -/

theorem two_d_le_U (k : ℕ) : 2 * Policy.d k ≤ U k := by
  have h1 : Policy.d k ≤ WidthPlan.W k :=
    (Multiscale.PlanCanParams.blocks_le _).trans (L1_le_W k)
  have h2 := W_pos' k
  have : WidthPlan.W k ≤ WidthPlan.W k ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold U; omega

section Eq
variable (g : q.Instant b2 f) {c₁ c₂ c₁' c₂' : κ → ℕ} (h₁ : q.Grain (fun e => small (f e)) c₁)
  (h₂ : q.Grain (fun e => small (f e)) c₂) (h₁' : q.Grain (fun e => small (f e)) c₁')
  (h₂' : q.Grain (fun e => small (f e)) c₂')
include g h₁ h₂ h₁' h₂'

theorem mmNG : q.Grain (fun e => small (f e)) fun e => mmN (f e) (c₁ e) (c₂ e) (c₁' e) (c₂' e) := by
  have g1 := g1of g
  have sc := scanI2 g fun e => Policy.d (f e)
  have j := chopG ((dN g1).grain fun e => small (f e))
  have hid : ∀ d : During fun e => Policy.d (f e), d.j < Policy.d (f d.i) := fun d => d.hj
  have t1 := Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (eqG (formIdxG sc (trG _ h₁) (trG _ h₂) j hid)
    (formIdxG sc (trG _ h₁') (trG _ h₂') j hid))
  have t2 := Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (eqG (flipIdxG sc (trG _ h₁) (trG _ h₂) j hid)
    (flipIdxG sc (trG _ h₁') (trG _ h₂') j hid))
  refine sumDG g1 _ (t1.add t2) fun e => ?_
  refine le_trans ?_ (two_d_le_U _)
  calc _ ≤ ∑ i ∈ range (Policy.d (f e)), 2 := sum_le_sum fun i _ => by omega
    _ = 2 * Policy.d (f e) := by simp [mul_comm]

theorem keyEqNG :
    q.Grain (fun e => small (f e)) fun e => keyEqN (f e) (c₁ e) (c₂ e) (c₁' e) (c₂' e) :=
  ((eqG (maskNG (g1of g) h₁ h₂) (maskNG (g1of g) h₁' h₂')).mul
    (eqG (commonNG (g1of g) h₁ h₂) (commonNG (g1of g) h₁' h₂'))).mul
    ((mmNG g h₁ h₂ h₁' h₂').cmp (Grain.wc 1))

end Eq

/-! ## Position lists -/

theorem L_lt_U (k : ℕ) : Policy.L k < U k := (L1_le_W k).trans (W_le_U k)

/-- A filtered position list `(range L).filter P`. -/
theorem posT (g : q.Instant b1 f) (P : κ → ℕ → Bool) (pv : During (fun e => Policy.L (f e)) → ℕ)
    (hpv : (q.scan fun e => Policy.L (f e)).Grain (fun d => small (f d.i)) pv)
    (hP : ∀ d : During (fun e => Policy.L (f e)), P d.i d.j = true ↔ pv d ≠ 0) :
    q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 ((List.range (Policy.L (f e))).filter (P e)) :=
  (filter_dry (t := w) ((LN g).grain _) LS' P pv (fun _ j => j) hpv.dry hP
    (chopG ((LN g).grain fun e => small (f e))).dry).congr fun e => by
      rw [List.map_id']; rfl

theorem posLen (k : ℕ) (P : ℕ → Bool) : ((List.range (Policy.L k)).filter P).length ≤ U k :=
  ((List.length_filter_le _ _).trans (by simp)).trans (L_lt_U k).le

theorem posMem (k : ℕ) (P : ℕ → Bool) : ∀ x ∈ (List.range (Policy.L k)).filter P, x ≤ U k :=
  fun x hx => (List.mem_range.1 (List.mem_filter.1 hx).1).le.trans (L_lt_U k).le

/-- Reading a filtered position list at a derived index. -/
theorem posLook (g : q.Instant b1 f) (P : κ → ℕ → Bool)
    (hT : q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 ((List.range (Policy.L (f e))).filter (P e)))
    {x : κ → ℕ} (hx : q.Grain (fun e => small (f e)) x) :
    q.Grain (fun e => small (f e)) fun e => ((List.range (Policy.L (f e))).filter (P e)).getD (x e) 0 :=
  lookG hT hx (Uq g) fun e => posMem _ _

theorem posLenG (g : q.Instant b1 f) (P : κ → ℕ → Bool)
    (hT : q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 ((List.range (Policy.L (f e))).filter (P e))) :
    q.Grain (fun e => small (f e)) fun e => ((List.range (Policy.L (f e))).filter (P e)).length :=
  dryLen hT ((Uq g).mono fun e => posLen _ _)

/-! ## The key encoding of a pair -/

theorem blk_lt_d (k p : ℕ) (hp : p < Policy.L k) : blkL k p < Policy.d k := by
  unfold blkL; rw [if_pos hp]; exact Cube.PlanStageParams.blkN_lt _ _ hp


section Enc
variable (g : q.Instant b2 f) {c₁ c₂ : κ → ℕ} (h₁ : q.Grain (fun e => small (f e)) c₁)
  (h₂ : q.Grain (fun e => small (f e)) c₂)
include g h₁ h₂

theorem ptNG : q.Grain (fun e => small (f e)) fun e => ptN (f e) (c₁ e) (c₂ e) := by
  have g1 := g1of g
  have hf := find_dry ((LN g1).grain _) LS' (fun e p => decide (nq (f e) (c₁ e) (c₂ e) p = 0)) _
    (Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (nqL g1 h₁ h₂)).dry fun d => by
      have := nq_le (f d.i) (c₁ d.i) (c₂ d.i) d.j
      rw [decide_eq_true_iff]; omega
  exact ⟨(Dry.snd hf).congr fun e => optEnc_snd _,
    (Uq g1).mono fun e => (find_getD_le _ _).trans (L_lt_U _).le⟩

theorem psNG : q.Grain (fun e => small (f e)) fun e => psN (f e) (c₁ e) (c₂ e) := by
  have g1 := g1of g
  have j := chopG ((LN g1).grain fun e => small (f e))
  have hf := find_dry ((LN g1).grain _) LS' (fun e p => decide (p ≠ ptN (f e) (c₁ e) (c₂ e))) _
    (Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (eqG j (trG _ (ptNG g h₁ h₂)))).dry fun d => by
      rw [decide_eq_true_iff, eqN_eq]; split_ifs <;> simp_all
  exact ⟨(Dry.snd hf).congr fun e => optEnc_snd _,
    (Uq g1).mono fun e => (find_getD_le _ _).trans (L_lt_U _).le⟩

theorem hsNG : q.Grain (fun e => small (f e)) fun e => hsN (f e) (c₁ e) (c₂ e) :=
  (cardNG (g1of g) h₁ h₂).cmp ((LN (g1of g)).grain _)

theorem hdNG : q.Grain (fun e => small (f e)) fun e => hdN (f e) (c₁ e) (c₂ e) :=
  (((cardNG (g1of g) h₁ h₂).cmp ((LN (g1of g)).grain _)).mul (Multiscale.PlanCanParams.grain_sub
    (Multiscale.PlanCanParams.grain_sub ((LN (g1of g)).grain _) (cardNG (g1of g) h₁ h₂)) (Grain.wc 1))).congr
    fun e => by unfold hdN; split_ifs <;> simp

theorem SLT : q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (SL (f e) (c₁ e) (c₂ e)) := by
  have g1 := g1of g
  have j := chopG ((LN g1).grain fun e => small (f e))
  refine posT g1 (fun e p => decide (p ≠ psN (f e) (c₁ e) (c₂ e) ∧ p ≠ ptN (f e) (c₁ e) (c₂ e)))
    _ ((Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (eqG j (trG _ (psNG g h₁ h₂)))).mul
      (Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (eqG j (trG _ (ptNG g h₁ h₂))))) fun d => ?_
  rw [decide_eq_true_iff, eqN_eq, eqN_eq]; split_ifs <;> simp_all

theorem DL1T : q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (DL1 (f e) (c₁ e) (c₂ e)) := by
  have g1 := g1of g
  have j := chopG ((LN g1).grain fun e => small (f e))
  refine posT g1 (fun e p => decide (nq (f e) (c₁ e) (c₂ e) p = 0 ∧ p ≠ ptN (f e) (c₁ e) (c₂ e)))
    _ ((Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (nqL g1 h₁ h₂)).mul
      (Multiscale.PlanCanParams.grain_sub (Grain.wc 1) (eqG j (trG _ (ptNG g h₁ h₂))))) fun d => ?_
  have := nq_le (f d.i) (c₁ d.i) (c₂ d.i) d.j
  rw [decide_eq_true_iff, eqN_eq, mul_ne_zero_iff]
  split_ifs <;> simp_all <;> omega

theorem DL2T : q.Dry (fun e => small (f e)) (a w) fun e => ofList 0 (DL2 (f e) (c₁ e) (c₂ e)) :=
  posT (g1of g) (fun e p => decide (nq (f e) (c₁ e) (c₂ e) p ≠ 0)) _ (nqL (g1of g) h₁ h₂)
    fun d => by rw [decide_eq_true_iff]

theorem srcTabT : q.Dry (fun e => small (f e)) (a w) fun e =>
    Tape.tab (Policy.L (f e) - 1) (srcPosN (f e) (c₁ e) (c₂ e)) := by
  have g1 := g1of g
  have nG := Multiscale.PlanCanParams.grain_sub ((LN g1).grain fun e => small (f e)) (Grain.wc 1)
  have sc := scanI2 g fun e => Policy.L (f e) - 1
  have j := chopG nG
  have ent := Dry.branch j.dry (trG _ (ptNG g h₁ h₂)).dry
    (posLook (scanI g1 _) _ (Dry.transfer (SLT g h₁ h₂) (Instant.scan q _))
      (Multiscale.PlanCanParams.grain_sub j (Grain.wc 1))).dry
  exact arrayG (t := w) nG (LS'.mono fun _ => Nat.sub_le _ _) _ (ent.congr fun d => rfl)

theorem dstTabT : q.Dry (fun e => small (f e)) (a w) fun e =>
    Tape.tab (Policy.L (f e) - 1) (dstPosN (f e) (c₁ e) (c₂ e)) := by
  have g1 := g1of g
  have nG := Multiscale.PlanCanParams.grain_sub ((LN g1).grain fun e => small (f e)) (Grain.wc 1)
  have ir := Instant.scan q fun e => Policy.L (f e) - 1
  have sc1 := scanI g1 fun e => Policy.L (f e) - 1
  have j := chopG nG
  have T1 := Dry.transfer (DL1T g h₁ h₂) ir
  have T2 := Dry.transfer (DL2T g h₁ h₂) ir
  have l1 := posLenG sc1 _ T1
  have ent := Dry.branch (j.cmp l1).dry
    (posLook sc1 _ T2 (Multiscale.PlanCanParams.grain_sub j l1)).dry (posLook sc1 _ T1 j).dry
  exact arrayG (t := w) nG (LS'.mono fun _ => Nat.sub_le _ _) _ (ent.congr fun d => by
    show (if (if d.j < (DL1 (f d.i) (c₁ d.i) (c₂ d.i)).length then 1 else 0) = 0 then
      (DL2 (f d.i) (c₁ d.i) (c₂ d.i)).getD (d.j - (DL1 (f d.i) (c₁ d.i) (c₂ d.i)).length) 0
      else (DL1 (f d.i) (c₁ d.i) (c₂ d.i)).getD d.j 0) = dstPosN _ _ _ _
    unfold dstPosN
    by_cases h : d.j < (DL1 (f d.i) (c₁ d.i) (c₂ d.i)).length <;> simp only [h, if_true, if_false]
    simp)

theorem dOffTabT : q.Dry (fun e => small (f e)) (a w) fun e =>
    Tape.tab (Policy.L (f e)) (dOffN (f e) (c₁ e) (c₂ e)) := by
  have g1 := g1of g
  have LG := (LN g1).grain fun e => small (f e)
  exact arrayG (t := w) LG LS' _ (dOffNG (scanI g1 _) (trG _ h₁) (trG _ h₂) (chopG LG) jS').dry

theorem colFormTabT : q.Dry (fun e => small (f e)) (a w) fun e =>
    Tape.tab (Policy.L (f e)) (colFormN (f e) (c₁ e) (c₂ e)) := by
  have g1 := g1of g
  have LG := (LN g1).grain fun e => small (f e)
  have sc := scanI2 g fun e => Policy.L (f e)
  have sc1 := scanI g1 fun e => Policy.L (f e)
  have j := chopG LG
  have hid : ∀ d : During fun e => Policy.L (f e), blkL (f d.i) d.j < Policy.d (f d.i) :=
    fun d => blk_lt_d _ _ d.hj
  exact arrayG (t := w) LG LS' _
    (digG sc1 (formCodeG sc (trG _ h₁) (trG _ h₂) (blkG sc1 j) hid) j jS').dry

theorem colFlipTabT : q.Dry (fun e => small (f e)) (a w) fun e =>
    Tape.tab (Policy.L (f e)) (colFlipN (f e) (c₁ e) (c₂ e)) := by
  have g1 := g1of g
  have LG := (LN g1).grain fun e => small (f e)
  have sc := scanI2 g fun e => Policy.L (f e)
  have sc1 := scanI g1 fun e => Policy.L (f e)
  have j := chopG LG
  have hid : ∀ d : During fun e => Policy.L (f e), blkL (f d.i) d.j < Policy.d (f d.i) :=
    fun d => blk_lt_d _ _ d.hj
  have v := lookG (GLs' sc (trG _ h₁) (trG _ h₂) (blkG sc1 j) hid)
    (flipIdxG sc (trG _ h₁) (trG _ h₂) (blkG sc1 j) hid) (Uq sc1) fun d => GL_mem _ _ _
  exact arrayG (t := w) LG LS' _
    (bitG sc1 v j fun d => two_pow_le_U_of_le_L _ _ d.hj.le).dry

theorem statesT : q.Dry (fun e => small (f e)) (a PlannerSpec.TState) fun e =>
    Tape.tab (Policy.d (f e)) fun i =>
      (locN (f e) (c₁ e) (c₂ e) i, formIdxN (f e) (c₁ e) (c₂ e) i, flipIdxN (f e) (c₁ e) (c₂ e) i) := by
  have g1 := g1of g
  have dG := (dN g1).grain fun e => small (f e)
  have sc := scanI2 g fun e => Policy.d (f e)
  have j := chopG dG
  have hid : ∀ d : During fun e => Policy.d (f e), d.j < Policy.d (f d.i) := fun d => d.hj
  exact arrayG (t := PlannerSpec.TState) dG dS' _
    ((locNG (scanI g1 _) (trG _ h₁) (trG _ h₂) j).dry.pair
      ((formIdxG sc (trG _ h₁) (trG _ h₂) j hid).dry.pair (flipIdxG sc (trG _ h₁) (trG _ h₂) j hid).dry))

theorem keyEncT : q.Dry (fun e => small (f e)) PlannerSpec.KeyEnc fun e => keyEncC (f e) (c₁ e) (c₂ e) := by
  have g1 := g1of g
  exact ((maskNG g1 h₁ h₂).dry.pair ((commonNG g1 h₁ h₂).dry.pair (ellNG g1 h₁ h₂).dry)).pair
    ((statesT g h₁ h₂).pair
      (((ptNG g h₁ h₂).dry.pair ((psNG g h₁ h₂).dry.pair ((hsNG g h₁ h₂).dry.pair (hdNG g h₁ h₂).dry))).pair
        (((srcTabT g h₁ h₂).pair ((dstTabT g h₁ h₂).pair (dOffTabT g h₁ h₂))).pair
          ((colFormTabT g h₁ h₂).pair (colFlipTabT g h₁ h₂)))))

end Enc

end Kit

end

end Cube.PlanStageKeys


