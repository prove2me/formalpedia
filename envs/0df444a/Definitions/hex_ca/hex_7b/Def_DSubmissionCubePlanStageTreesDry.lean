-- Prove2me | Definitions.hex_ca.hex_7b.Def_DSubmissionCubePlanStageTreesDry
-- name    : DSubmissionCubePlanStageTreesDry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:39:41.233152+00:00
-- url     : https://prove2.me/theorems/ca7b620a-111a-5198-848e-7ec0c4607934
-- title:
--   D module Submission.Cube.PlanStageTreesDry
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_de.hex_d8.Def_DSubmissionMultiscalePlanStageTreesDry
import Definitions.hex_16.hex_71.Def_DSubmissionCubePlanStageTreesKit
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_13.hex_f9.Def_DSubmissionMultiscalePlanStageTreesMath
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

set_option autoImplicit false

/-! # D2 helper: the `Dry` derivation of the tree tables

On `b3` (params, codes, keyTab) the stage binds three tables and then reads them:

* `StT` (`stt_dry`): the block states, one product-range filter per block (`gStates`);
* `LvT true`, `LvT false` (`lv_dry`): all levels `0..d` of the ingress and egress trees;
  level `n` is `n` filter steps from level `0` (`dLevel`, `dStep`);
* on `c3` the outputs: ingress/egress levels with their flags (`dFlagLevel`), egress folds
  (`dFold`), the leaf index of every local label (`leaf_dry`, a search) and the free directory
  (`dir_dry`, a filter over keys).

The local-label numerics (red source code, `Dst` test, packed local index) enter only through
`LocalCodes`; `stage_trees_of` is the stage for any such interface.

Cube port of `Multiscale/PlanStageTreesDry.lean` (credit to its authors). Only the declarations
that read the width plan are copied, with
`Multiscale.{WidthPlan,Policy,PlannerSpec,PlanCanParams}` replaced by the cube modules (cube
read-backs of the parameter tuple in `Cube/PlanPortFacts3.lean`); cube names in
`Cube.PlanStageTrees` shadow the multiscale ones. The generic declarations (`decide_lt_iff`
`look_ofList_cases` `decide_ne_iff` `tapeW` `tapeEq_iff` `eqW` `leaf_word_iff` `dir_word_iff`) are
imported unchanged from `Multiscale.PlanStageTrees`. -/

namespace Cube.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty OAI.PowerSaving.Binary
open Finset Filter Bench
open Cube.WidthPlan Cube.PlannerSpec
open Multiscale (Shape)
open Multiscale.PlannerSpec (finTab maskCode flipCode TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol
  TEnds TRoutes TSpec TGroup TCharged TLabel Cell can_of_prog)
open Multiscale.PlanStageTrees
open Multiscale.PlanCanParams (grain_sub grain_lift sumG)
noncomputable section

/-! ## The states table -/

/-- A bound on every bank length and every block state count. -/
def Bst (k : ℕ) : ℕ := 2 ^ (5 * (Sh k).L + labelBits k + 3)

theorem Bst_small : Small small Bst := by
  refine ((Small.const _ 8).mul ((Small.self _).mul ((Small.self _).mul (Small.self _)))).mono
    fun k => ?_
  have h1 : Bst k ≤ 2 ^ 3 * (2 ^ smallExp k * (2 ^ smallExp k * 2 ^ smallExp k)) := by
    unfold Bst
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by
      have : (Sh k).L = Policy.L k := rfl
      unfold smallExp; omega)
  have h2 : 2 ^ smallExp k ≤ small k := Nat.le_add_right _ _
  calc Bst k ≤ _ := h1
    _ ≤ 8 * (small k * (small k * small k)) := by
      norm_num; exact Nat.mul_le_mul h2 (Nat.mul_le_mul h2 h2)

theorem size_le (k i : ℕ) : (Sh k).size i ≤ (Sh k).L := by
  unfold Shape.size; exact (card_le_univ _).trans (by simp)

theorem block_bits_le (k i : ℕ) : ∑ p ∈ (Sh k).block i, (Sh k).r p ≤ labelBits k :=
  sum_le_sum_of_subset (subset_univ _)

theorem st_bound (k i : ℕ) : 2 ^ (5 * (Sh k).size i + ∑ p ∈ (Sh k).block i, (Sh k).r p + 3) ≤ Bst k :=
  Nat.pow_le_pow_right (by norm_num) (by have := size_le k i; have := block_bits_le k i; omega)

theorem forms_le (k i s : ℕ) (hs : s ≤ (Sh k).size i) : ((Bk k).forms i s).length ≤ Bst k := by
  refine le_trans ?_ ((Multiscale.InputsWidth.states_numeric ((Sh k).size i) _).trans (st_bound k i))
  have h := (Sh k).greedyBanks_forms_length i s
  have h2 : 2 ^ s ≤ 2 ^ (Sh k).size i := Nat.pow_le_pow_right (by norm_num) hs
  have h3 := Nat.mul_le_mul_right (∑ p ∈ (Sh k).block i, (Sh k).r p + 1) h2
  have h4 : 1 ≤ ((Sh k).size i + 1) * 2 ^ (Sh k).size i * (2 * (Sh k).size i + 1) + 1 := by omega
  calc ((Bk k).forms i s).length ≤ 2 ^ (Sh k).size i * (∑ p ∈ (Sh k).block i, (Sh k).r p + 1) + 1 := by
        show ((Sh k).greedyBanks.forms i s).length ≤ _; omega
    _ ≤ ((Sh k).size i + 1) * ((2 ^ (Sh k).size i * (∑ p ∈ (Sh k).block i, (Sh k).r p + 1) + 1) *
        (((Sh k).size i + 1) * 2 ^ (Sh k).size i * (2 * (Sh k).size i + 1) + 1)) :=
      (Nat.le_mul_of_pos_right _ h4).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem flips_le (k i s : ℕ) (hs : s ≤ (Sh k).size i) : ((Bk k).flips i s).length ≤ Bst k := by
  refine le_trans ?_ ((Multiscale.InputsWidth.states_numeric ((Sh k).size i) _).trans (st_bound k i))
  have h := (Sh k).greedyBanks_flips_length i s
  have h2 : 2 ^ s ≤ 2 ^ (Sh k).size i := Nat.pow_le_pow_right (by norm_num) hs
  have h3 := Nat.mul_le_mul_right (2 * (Sh k).size i + 1) (Nat.mul_le_mul_left ((Sh k).size i + 1) h2)
  have h4 : 1 ≤ 2 ^ (Sh k).size i * (∑ p ∈ (Sh k).block i, (Sh k).r p + 1) + 1 := by omega
  calc ((Bk k).flips i s).length ≤ ((Sh k).size i + 1) * 2 ^ (Sh k).size i * (2 * (Sh k).size i + 1) + 1 := by
        show ((Sh k).greedyBanks.flips i s).length ≤ _; omega
    _ ≤ ((Sh k).size i + 1) * ((2 ^ (Sh k).size i * (∑ p ∈ (Sh k).block i, (Sh k).r p + 1) + 1) *
        (((Sh k).size i + 1) * 2 ^ (Sh k).size i * (2 * (Sh k).size i + 1) + 1)) :=
      (Nat.le_mul_of_pos_left _ h4).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem nF_le (k i s : ℕ) : nF k i s ≤ Bst k := by
  by_cases h : i < (Sh k).d ∧ s ≤ (Sh k).size i
  · rw [nF_eq k i s h.1 h.2]; exact forms_le k i s h.2
  · rw [nF, bank_ge k i s h]; exact Nat.zero_le _

theorem nG_le (k i s : ℕ) : nG k i s ≤ Bst k := by
  by_cases h : i < (Sh k).d ∧ s ≤ (Sh k).size i
  · rw [nG_eq k i s h.1 h.2]; exact flips_le k i s h.2
  · rw [nG, bank_ge k i s h]; exact Nat.zero_le _

/-- The per-block state count, computed from the banks. -/
def Mst (k i : ℕ) : ℕ := ∑ s ∈ range (sizeN k i + 1), nF k i s * nG k i s

theorem Mst_eq (k i : ℕ) (hi : i < (Sh k).d) : Mst k i = (Shape.states (Sh k) (Bk k) i).length := by
  rw [states_length, Mst, sizeN_eq]
  exact sum_congr rfl fun s hs => by
    have hs := mem_range.1 hs
    rw [nF_eq k i s hi (by omega), nG_eq k i s hi (by omega)]

theorem Mst_le (k i : ℕ) : Mst k i ≤ Bst k := by
  by_cases hi : i < (Sh k).d
  · rw [Mst_eq k i hi]; exact (Multiscale.InputsWidth.states_length_le (Sh k) i).trans (st_bound k i)
  · unfold Mst
    rw [sum_eq_zero fun s _ => by rw [nF, bank_ge k i s (by tauto)]; simp [Ty.blank, Tape.empty]]
    exact Nat.zero_le _

theorem states_numeric_eq (k i : ℕ) (hi : i < (Sh k).d) :
    Multiscale.PlanCanList.ofList zS (Shape.states (Sh k) (Bk k) i) =
      Multiscale.PlanCanList.ofList (Ty.blank TState) (((List.range ((sizeN k i + 1) * Mst k i)).filter fun j =>
        decide (j % Mst k i < nF k i (j / Mst k i) * nG k i (j / Mst k i))).map fun j =>
          ((j / Mst k i, j % Mst k i / nG k i (j / Mst k i), j % Mst k i % nG k i (j / Mst k i)) :
            TState.T)) := by
  have hM : ∀ s, s < (Sh k).size i + 1 → ((Bk k).forms i s).length * ((Bk k).flips i s).length ≤ Mst k i :=
    fun s hs => by
      rw [Mst_eq k i hi, states_length]
      exact single_le_sum (f := fun s => ((Bk k).forms i s).length * ((Bk k).flips i s).length)
        (fun _ _ => Nat.zero_le _) (mem_range.2 hs)
  rw [states_eq _ _ i (Mst k i) hM, sizeN_eq]
  have hq : ∀ j ∈ List.range (((Sh k).size i + 1) * Mst k i), j / Mst k i ≤ (Sh k).size i := by
    intro j hj
    have hj := List.mem_range.1 hj
    have : j / Mst k i < (Sh k).size i + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
    omega
  have hf : ((List.range (((Sh k).size i + 1) * Mst k i)).filter fun j =>
      decide (j % Mst k i < ((Bk k).forms i (j / Mst k i)).length * ((Bk k).flips i (j / Mst k i)).length)) =
      (List.range (((Sh k).size i + 1) * Mst k i)).filter fun j =>
        decide (j % Mst k i < nF k i (j / Mst k i) * nG k i (j / Mst k i)) :=
    List.filter_congr fun j hj => by rw [nF_eq k i _ hi (hq j hj), nG_eq k i _ hi (hq j hj)]
  rw [hf]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [nG_eq k i _ hi (hq j (List.mem_of_mem_filter hj))]

theorem inst_self : b3.Instant b3 id := ⟨envNow b3, Small.self _⟩

theorem L1_small : Small small fun k => (Sh k).L + 1 :=
  (bnd_small.add (Small.const _ 1)).mono fun k => by have := L_le_bnd k; omega

section Gen
variable {κ : Type} {c : Bench false κ} {π : κ → ℕ}

theorem gNF (hc : c.Instant b3 π) {i s : κ → ℕ} (hi : c.Grain (SM π) i) (hs : c.Grain (SM π) s) :
    c.Grain (SM π) fun z => nF (π z) (i z) (s z) :=
  ⟨dLen (Dry.fst (dBank hc hi hs)) ((cS hc Bst_small).mono fun _ => nF_le _ _ _),
    (cS hc Bst_small).mono fun _ => nF_le _ _ _⟩

theorem gNG (hc : c.Instant b3 π) {i s : κ → ℕ} (hi : c.Grain (SM π) i) (hs : c.Grain (SM π) s) :
    c.Grain (SM π) fun z => nG (π z) (i z) (s z) :=
  ⟨dLen (Dry.snd (dBank hc hi hs)) ((cS hc Bst_small).mono fun _ => nG_le _ _ _),
    (cS hc Bst_small).mono fun _ => nG_le _ _ _⟩

theorem sizeN_le (k i : ℕ) : sizeN k i ≤ (Sh k).L := by rw [sizeN_eq]; exact size_le k i

theorem gMst (hc : c.Instant b3 π) {i : κ → ℕ} (hi : c.Grain (SM π) i) :
    c.Grain (SM π) fun z => Mst (π z) (i z) := by
  have hn := (gSize hc hi).add (Grain.wc 1)
  have hc' := inst_scan hc fun z => sizeN (π z) (i z) + 1
  exact sumG hn ((cSm (π := π) L1_small).mono fun z => by have := sizeN_le (π z) (i z); omega)
    (fun z s => nF (π z) (i z) s * nG (π z) (i z) s)
    ((gNF hc' (grain_lift hi) (chopG hn)).mul (gNG hc' (grain_lift hi) (chopG hn))).dry
    ((cS hc Bst_small).mono fun z => Mst_le _ _)

theorem gStates (hc : c.Instant b3 π) {i : κ → ℕ} (hi : c.Grain (SM π) i)
    (hib : ∀ z, i z < (Sh (π z)).d) :
    c.Dry (SM π) (a TState) fun z => Multiscale.PlanCanList.ofList zS (Shape.states (Sh (π z)) (Bk (π z)) (i z)) := by
  have hM := gMst hc hi
  have hn := ((gSize hc hi).add (Grain.wc 1)).mul hM
  have hk : Small (SM π) fun z => (sizeN (π z) (i z) + 1) * Mst (π z) (i z) :=
    (cSm (π := π) (L1_small.mul Bst_small)).mono fun z =>
      Nat.mul_le_mul (by have := sizeN_le (π z) (i z); omega) (Mst_le _ _)
  have hc' := inst_scan hc fun z => (sizeN (π z) (i z) + 1) * Mst (π z) (i z)
  have hj := chopG hn
  have hM' := grain_lift (n := fun z => (sizeN (π z) (i z) + 1) * Mst (π z) (i z)) hM
  have hi' := grain_lift (n := fun z => (sizeN (π z) (i z) + 1) * Mst (π z) (i z)) hi
  have hq := hj.div hM'
  have hr := hj.residue hM'
  have hG := gNG hc' hi' hq
  have hpv := Grain.cmp hr ((gNF hc' hi' hq).mul hG)
  have hg := Dry.pair hq.dry (Dry.pair (hr.div hG).dry (hr.residue hG).dry)
  refine (Multiscale.PlanCanList.filter_dry hn hk _ _ _ hpv.dry (fun d => decide_lt_iff _ _) hg).congr
    fun z => (states_numeric_eq _ _ (hib z)).symm

end Gen

theorem stt_dry : b3.Dry small (a (a TState)) StT := by
  have hn := gd inst_self
  have hc' := inst_scan inst_self fun k => (Sh k).d
  exact arrayG (t := a TState) hn ((Small.self _).mono fun k => (d_le_L k).trans
      ((L_le_bnd k).trans (bnd_lt_small k).le))
    (fun k i => Multiscale.PlanCanList.ofList zS (Shape.states (Sh k) (Bk k) i))
    (gStates hc' (chopG hn) fun z => z.hj)

/-! ## Bounds on encoded states and nodes -/

def LvB (k : ℕ) : ℕ := W k ^ 10

theorem LvB_small : Small small LvB := W_small.pow 10

theorem level_len_le (src : Bool) (k n : ℕ) (hn : n ≤ (Sh k).d) :
    (Shape.level (Sh k) (Bk k) (okF src k) n).length ≤ LvB k :=
  Multiscale.InputsWidth.level_le (Sh k) (Cube.WidthPlan.r_pos k) (d_le_L k) _ n hn

def GoodS (k : ℕ) (x : TState.T) : Prop := x.1 ≤ Bst k ∧ x.2.1 ≤ Bst k ∧ x.2.2 ≤ Bst k

theorem L_le_Bst (k : ℕ) : (Sh k).L ≤ Bst k := by
  unfold Bst
  have : (Sh k).L < 2 ^ (Sh k).L := Nat.lt_two_pow_self
  have : 2 ^ (Sh k).L ≤ 2 ^ (5 * (Sh k).L + labelBits k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem goodS_zero (k : ℕ) : GoodS k zS := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem goodS_mem (k i : ℕ) (c : Shape.BState) (hc : c ∈ Shape.states (Sh k) (Bk k) i) : GoodS k c := by
  unfold Shape.states at hc
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨s, hs, j, hj, φ, hφ, rfl⟩ := hc
  exact ⟨(Nat.lt_succ_iff.1 hs).trans ((size_le k i).trans (L_le_Bst k)),
    hj.le.trans (forms_le k i s (by omega)), hφ.le.trans (flips_le k i s (by omega))⟩

theorem goodS_ofList (k : ℕ) (l : List Shape.BState) (hl : ∀ c ∈ l, GoodS k c) (r : ℕ) :
    GoodS k ((Multiscale.PlanCanList.ofList zS l).look r zS) := by
  rcases look_ofList_cases zS l r with h | h
  · rw [h]; exact goodS_zero k
  · exact hl _ h

theorem goodS_st (k j r : ℕ) : GoodS k (((StT k).look j (Ty.blank (a TState))).look r zS) := by
  by_cases hj : j < (Sh k).d
  · have : (StT k).look j (Ty.blank (a TState)) = Multiscale.PlanCanList.ofList zS (Shape.states (Sh k) (Bk k) j) := by
      simp only [StT, Tape.look_tab, hj, ↓reduceIte]
    rw [this]; exact goodS_ofList k _ (goodS_mem k j) r
  · have : (StT k).look j (Ty.blank (a TState)) = Ty.blank (a TState) := by
      simp only [StT, Tape.look_tab, hj, ↓reduceIte]
    rw [this]; exact goodS_zero k

theorem st_len_le (k j : ℕ) : ((StT k).look j (Ty.blank (a TState))).len ≤ Bst k := by
  by_cases hj : j < (Sh k).d
  · have : (StT k).look j (Ty.blank (a TState)) = Multiscale.PlanCanList.ofList zS (Shape.states (Sh k) (Bk k) j) := by
      simp only [StT, Tape.look_tab, hj, ↓reduceIte]
    rw [this, Multiscale.PlanCanList.ofList_len, ← Mst_eq k j hj]; exact Mst_le k j
  · have : (StT k).look j (Ty.blank (a TState)) = Ty.blank (a TState) := by
      simp only [StT, Tape.look_tab, hj, ↓reduceIte]
    rw [this]; exact Nat.zero_le _

def GoodN (k : ℕ) (x : NodeT.T) : Prop :=
  x.1 < W k ∧ x.2.1 ≤ LvB k ∧ x.2.2.len ≤ (Sh k).d ∧ ∀ r, GoodS k (x.2.2.look r zS)

theorem W_pos (k : ℕ) : 0 < W k := Nat.two_pow_pos _

theorem goodN_zero (k : ℕ) : GoodN k zN :=
  ⟨W_pos k, Nat.zero_le _, Nat.zero_le _, fun r => by
    show GoodS k ((Ty.blank (a TState)).look r zS)
    simp only [Ty.blank, Tape.empty, Tape.look]; split_ifs <;> first | exact goodS_zero k | omega⟩

theorem goodN_level (src : Bool) (k n : ℕ) (hn : n ≤ (Sh k).d) (q : ℕ) :
    GoodN k ((Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) n)).look q zN) := by
  rw [Multiscale.PlanCanList.ofList_look]
  by_cases hq : q < (Shape.level (Sh k) (Bk k) (okF src k) n).length
  · obtain ⟨g1, g2⟩ := encLevel_getD (Sh k) (Bk k) (okF src k) n q hq
    have hmem := Shape.getD_mem_level _ _ _ _ _ hq
    have hpar : ((encLevel (Sh k) (Bk k) (okF src k) n).getD q zN).2.1 ≤ LvB k := by
      cases n with
        | zero =>
          have hq' : q < (encLevel (Sh k) (Bk k) (okF src k) 0).length := by rwa [encLevel_length]
          rw [List.getD_eq_getElem _ _ hq']; simp [encLevel, encNode]
        | succ i =>
          rw [encLevel_parent _ _ _ i q hq]
          exact ((Shape.level_succ_getD _ _ _ i q hq).1.le).trans (level_len_le src k i (by omega))
    generalize ((Sh k).level (Bk k) (okF src k) n).getD q ((Sh k).labelOf 0, []) = nd at g1 g2 hmem
    obtain ⟨v, cs⟩ := nd
    obtain ⟨hl, hall⟩ := (Shape.mem_level _ _ _ _ _ _).1 hmem
    refine ⟨?_, hpar, ?_, ?_⟩
    · rw [g1]; exact (Sh k).labelCode_lt _
    · rw [g2, Multiscale.PlanCanList.ofList_len, hl]; exact hn
    · intro r; rw [g2]
      show GoodS k ((Multiscale.PlanCanList.ofList zS cs).look r zS)
      refine goodS_ofList k _ (fun c hc => ?_) r
      obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hc
      have := (hall e (by omega)).1
      rw [List.getD_eq_getElem _ _ he] at this
      exact goodS_mem k e _ this
  · rw [Multiscale.PlanCanList.getD_of_le _ (by rw [encLevel_length]; omega)]; exact goodN_zero k

/-! ## The level tables -/

abbrev c1 : Bench false ℕ := b3.extend (a (a TState)) StT

theorem inst_c1 : c1.Instant b3 id := Instant.extend (t := a (a TState)) b3 StT

theorem lvl_len_le (src : Bool) (k n : ℕ) (hn : n ≤ (Sh k).d) :
    (Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) n)).len ≤ LvB k := by
  rw [Multiscale.PlanCanList.ofList_len, encLevel_length]; exact level_len_le src k n hn

theorem d_small : Small small fun k => (Sh k).d + 1 :=
  L1_small.mono fun k => by have := d_le_L k; omega

section Gen2
variable {κ : Type} {c : Bench false κ} {π : κ → ℕ}

theorem gW (hc : c.Instant b3 π) : c.Grain (SM π) fun x => W (π x) :=
  (gRead hc (F := fun k => (params k).2.2.2.2.2.2.2.2.1)
    (Moves.fst (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd (Moves.snd
    (Moves.snd b3par))))))))) (W_small.mono fun k => by rw [Cube.PlanPortFacts3.params_W])).congr
    fun x => Cube.PlanPortFacts3.params_W _

theorem gS1 (hc : c.Instant b3 π) {v : κ → TState.T} (hv : c.Dry (SM π) TState v)
    (hg : ∀ z, GoodS (π z) (v z)) : c.Grain (SM π) fun z => (v z).1 :=
  ⟨Dry.fst hv, (cS hc Bst_small).mono fun z => (hg z).1⟩
theorem gS2 (hc : c.Instant b3 π) {v : κ → TState.T} (hv : c.Dry (SM π) TState v)
    (hg : ∀ z, GoodS (π z) (v z)) : c.Grain (SM π) fun z => (v z).2.1 :=
  ⟨Dry.fst (Dry.snd hv), (cS hc Bst_small).mono fun z => (hg z).2.1⟩
theorem gS3 (hc : c.Instant b3 π) {v : κ → TState.T} (hv : c.Dry (SM π) TState v)
    (hg : ∀ z, GoodS (π z) (v z)) : c.Grain (SM π) fun z => (v z).2.2 :=
  ⟨Dry.snd (Dry.snd hv), (cS hc Bst_small).mono fun z => (hg z).2.2⟩

theorem gN1 (hc : c.Instant b3 π) {v : κ → NodeT.T} (hv : c.Dry (SM π) NodeT v)
    (hg : ∀ z, GoodN (π z) (v z)) : c.Grain (SM π) fun z => (v z).1 :=
  ⟨Dry.fst hv, (cS hc W_small).mono fun z => (hg z).1.le⟩
theorem gN2 (hc : c.Instant b3 π) {v : κ → NodeT.T} (hv : c.Dry (SM π) NodeT v)
    (hg : ∀ z, GoodN (π z) (v z)) : c.Grain (SM π) fun z => (v z).2.1 :=
  ⟨Dry.fst (Dry.snd hv), (cS hc LvB_small).mono fun z => (hg z).2.1⟩
theorem gN3 (hc : c.Instant b3 π) {v : κ → NodeT.T} (hv : c.Dry (SM π) NodeT v)
    (hg : ∀ z, GoodN (π z) (v z)) : c.Grain (SM π) fun z => (v z).2.2.len :=
  ⟨dLen (Dry.snd (Dry.snd hv)) ((cS hc d_small).mono fun z => by have := (hg z).2.2.1; omega),
    (cS hc d_small).mono fun z => by have := (hg z).2.2.1; omega⟩

/-- Appending a state to a state tape. -/
theorem dAppend {T : κ → Tape TState.T} {x : κ → TState.T} (hT : c.Dry (SM π) (a TState) T)
    (hx : c.Dry (SM π) TState x) (hl : c.Grain (SM π) fun z => (T z).len)
    (hs : Small (SM π) fun z => (T z).len + 1) :
    c.Dry (SM π) (a TState) fun z => appendT (T z) (x z) := by
  have hn := hl.add (Grain.wc 1)
  have hj := chopG hn
  have hcmp := Grain.cmp hj (grain_lift (n := fun z => (T z).len + 1) hl)
  exact arrayG (t := TState) hn hs _ (Dry.branch hcmp.dry (Dry.transfer hx (Instant.scan c _))
    (Dry.look (Dry.transfer hT (Instant.scan c _)) hj.dry))

theorem dStT (hc : c.Instant c1 π) {j : κ → ℕ} (hj : c.Grain (SM π) j) :
    c.Dry (SM π) (a TState) fun z => (StT (π z)).look (j z) (Ty.blank (a TState)) :=
  Dry.look ((Moves.transfer (cherry (W := fun _ => 0) (t := a (a TState)) b3 StT) hc).dunes _) hj.dry

/-- One level step on any bench reaching `c1`. -/
theorem dStep (src : Bool) (hc : c.Instant c1 π) {j : κ → ℕ} (hj : c.Grain (SM π) j)
    (hjd : ∀ z, j z < (Sh (π z)).d) {X : κ → Tape NodeT.T} (hX : c.Dry (SM π) (a NodeT) X)
    (hXe : ∀ z, X z = Multiscale.PlanCanList.ofList zN (encLevel (Sh (π z)) (Bk (π z)) (okF src (π z)) (j z))) :
    c.Dry (SM π) (a NodeT) fun z =>
      Multiscale.PlanCanList.ofList zN (encLevel (Sh (π z)) (Bk (π z)) (okF src (π z)) (j z + 1)) := by
  have hb : c.Instant b3 π := Instant.next hc inst_c1
  have hgX : ∀ z q, GoodN (π z) ((X z).look q zN) := fun z q => by
    rw [hXe z]; exact goodN_level src _ _ (hjd z).le q
  have hst := dStT hc hj
  have hlX : c.Grain (SM π) fun z => (X z).len :=
    ⟨dLen hX ((cS hb LvB_small).mono fun z => by rw [hXe z]; exact lvl_len_le src _ _ (hjd z).le),
      (cS hb LvB_small).mono fun z => by rw [hXe z]; exact lvl_len_le src _ _ (hjd z).le⟩
  have hlS : c.Grain (SM π) fun z => ((StT (π z)).look (j z) (Ty.blank (a TState))).len :=
    ⟨dLen hst ((cS hb Bst_small).mono fun z => st_len_le _ _),
      (cS hb Bst_small).mono fun z => st_len_le _ _⟩
  have hn := hlX.mul hlS
  have hk : Small (SM π) fun z => (X z).len * ((StT (π z)).look (j z) (Ty.blank (a TState))).len :=
    (cSm (π := π) (LvB_small.mul Bst_small)).mono fun z => Nat.mul_le_mul
      (by rw [hXe z]; exact lvl_len_le src _ _ (hjd z).le) (st_len_le _ _)
  set n := fun z => (X z).len * ((StT (π z)).look (j z) (Ty.blank (a TState))).len
  have hcs : (c.scan n).Instant c1 fun d => π d.i := Instant.next (Instant.scan c n) hc
  have hcsb : (c.scan n).Instant b3 fun d => π d.i := Instant.next hcs inst_c1
  have hr := chopG hn
  have hlS' := grain_lift (n := n) hlS
  have hq := hr.div hlS'
  have hm := hr.residue hlS'
  have hnode := Dry.look (Dry.transfer hX (Instant.scan c n)) hq.dry
  have hstt := Dry.look (Dry.transfer hst (Instant.scan c n)) hm.dry
  have gs : ∀ d : During n, GoodS (π d.i)
      (((StT (π d.i)).look (j d.i) (Ty.blank (a TState))).look
        (d.j % ((StT (π d.i)).look (j d.i) (Ty.blank (a TState))).len) zS) :=
    fun d => goodS_st _ _ _
  have gn : ∀ d : During n, GoodN (π d.i) ((X d.i).look (d.j / ((StT (π d.i)).look (j d.i)
      (Ty.blank (a TState))).len) zN) := fun d => hgX _ _
  have hu := gN1 hcsb hnode gn
  have hpv := gOk src hcsb (grain_lift hj) (gS1 hcsb hstt gs) (gS2 hcsb hstt gs) (gS3 hcsb hstt gs) hu
  have hT := Dry.snd (Dry.snd hnode)
  have hl := gN3 hcsb hnode gn
  have happ := dAppend hT hstt hl ((cSm (π := fun d : During n => π d.i) d_small).mono fun d =>
    Nat.add_le_add_right (gn d).2.2.1 1)
  have hg := Dry.pair hu.dry (Dry.pair hq.dry happ)
  refine (Multiscale.PlanCanList.filter_dry hn hk (fun z r => okN src (π z) (j z)
      (((StT (π z)).look (j z) (Ty.blank (a TState))).look
        (r % ((StT (π z)).look (j z) (Ty.blank (a TState))).len) zS)
      ((X z).look (r / ((StT (π z)).look (j z) (Ty.blank (a TState))).len) zN).1) _
    (fun z r => ((((X z).look (r / ((StT (π z)).look (j z) (Ty.blank (a TState))).len) zN).1,
        r / ((StT (π z)).look (j z) (Ty.blank (a TState))).len,
        appendT ((X z).look (r / ((StT (π z)).look (j z) (Ty.blank (a TState))).len) zN).2.2
          (((StT (π z)).look (j z) (Ty.blank (a TState))).look
            (r % ((StT (π z)).look (j z) (Ty.blank (a TState))).len) zS)) : NodeT.T))
      hpv.dry (fun d => okN_iff _ _ _ _ _ _ _) hg).congr
    fun z => ?_
  rw [lvl_step src (π z) (j z) (hjd z), ← hXe z]

theorem dLevel0 (src : Bool) (hc : c.Instant b3 π) :
    c.Dry (SM π) (a NodeT) fun z => Multiscale.PlanCanList.ofList zN (encLevel (Sh (π z)) (Bk (π z)) (okF src (π z)) 0) := by
  have hn := gW hc
  have h0 : (c.scan fun z => W (π z)).Dry (fun d => SM π d.i) (a TState) fun _ => Tape.tab 0 fun _ => zS :=
    arrayG (t := TState) (Grain.wc 0) (Small.const _ 0) (fun _ _ => zS)
      ((Dry.wc 0).pair ((Dry.wc 0).pair (Dry.wc 0)))
  refine (arrayG (t := NodeT) hn (cSm (π := π) W_small) (fun z u => (u, 0, Tape.tab 0 fun _ => zS))
    ((chopG hn).dry.pair ((Dry.wc 0).pair h0))).congr fun z => (level0_eq src (π z)).symm

/-- Level `n` of a tree, by `n` steps from level `0`. -/
theorem dLevel (src : Bool) (hc : c.Instant c1 π) {n : κ → ℕ} (hn : c.Grain (SM π) n)
    (hnd : ∀ z, n z ≤ (Sh (π z)).d) :
    c.Dry (SM π) (a NodeT) fun z => Multiscale.PlanCanList.ofList zN (encLevel (Sh (π z)) (Bk (π z)) (okF src (π z)) (n z)) := by
  have hk : Small (SM π) n := (cSm (π := π) d_small).mono fun z => by have := hnd z; omega
  let x : κ → ℕ → T (a NodeT) := fun z j => Multiscale.PlanCanList.ofList zN (encLevel (Sh (π z)) (Bk (π z)) (okF src (π z)) j)
  have hcb : (c.climbs n (a NodeT) x).Instant c1 fun d => π d.i :=
    Instant.next (Multiscale.PlanCanList.climbs_scan c n hn.small (a NodeT) x) (Instant.next (Instant.scan c n) hc)
  exact cycleG hn hk x (dLevel0 src (Instant.next hc inst_c1))
    (dStep src hcb (strideG hn x) (fun d => by have := d.hj; have := hnd d.i; omega)
      (Dry.token c n (SM π) x) fun _ => rfl)

end Gen2

theorem lv_dry (src : Bool) : c1.Dry small (a (a NodeT)) (LvT src) := by
  have hb : c1.Instant b3 id := inst_c1
  have hn := (gd hb).add (Grain.wc 1)
  have hcs : (c1.scan fun k => (Sh k).d + 1).Instant c1 During.i := Instant.scan c1 _
  exact arrayG (t := a NodeT) hn ((Small.self _).mono fun k => by
      have := (d_le_L k).trans_lt ((L_le_bnd k).trans_lt (bnd_lt_small k))
      show (Sh k).d + 1 ≤ small k; omega)
    (fun k n => Multiscale.PlanCanList.ofList zN (encLevel (Sh k) (Bk k) (okF src k) n))
    (dLevel src hcs (chopG hn) fun d => by have := d.hj; omega)

/-! ## The output tables -/

abbrev c2 : Bench false ℕ := c1.extend (a (a NodeT)) (LvT true)
abbrev c3 : Bench false ℕ := c2.extend (a (a NodeT)) (LvT false)

theorem inst_c2 : c2.Instant c1 id := Instant.extend (t := a (a NodeT)) c1 (LvT true)
theorem inst_c3 : c3.Instant c2 id := Instant.extend (t := a (a NodeT)) c2 (LvT false)
theorem inst_c3_c1 : c3.Instant c1 id := Instant.next inst_c3 inst_c2
theorem inst_c3_b3 : c3.Instant b3 id := Instant.next inst_c3_c1 inst_c1

theorem goodN_lvl (src : Bool) (k n : ℕ) (hn : n ≤ (Sh k).d) (q : ℕ) :
    GoodN k ((lvl src k n).look q zN) := by
  rw [lvl_eq src k n hn]; exact goodN_level src k n hn q

theorem lvl_len (src : Bool) (k n : ℕ) (hn : n ≤ (Sh k).d) : (lvl src k n).len ≤ LvB k := by
  rw [lvl_eq src k n hn]; exact lvl_len_le src k n hn

theorem state_eq_word (x y : TState.T) :
    (!decide (x = y)) = true ↔ (1 - eqW x.1 y.1 * eqW x.2.1 y.2.1 * eqW x.2.2 y.2.2) ≠ 0 := by
  obtain ⟨a1, a2, a3⟩ := x; obtain ⟨b1, b2, b3⟩ := y
  simp only [eqW, Bool.not_eq_true', decide_eq_false_iff_not, Prod.mk.injEq]
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;> simp [h1, h2, h3]

section Gen3
variable {κ : Type} {c : Bench false κ} {π : κ → ℕ}

theorem gLtD {x y : κ → ℕ} (hx : c.Dry (SM π) w x) (hy : c.Dry (SM π) w y) :
    c.Grain (SM π) fun z => if x z < y z then 1 else 0 :=
  ⟨PolyCan.wlt hx hy, (Small.const _ 1).mono fun _ => by split <;> omega⟩

theorem gEqD {x y : κ → ℕ} (hx : c.Dry (SM π) w x) (hy : c.Dry (SM π) w y) :
    c.Grain (SM π) fun z => eqW (x z) (y z) :=
  (grain_sub (Grain.wc 1) ((gLtD hx hy).add (gLtD hy hx))).congr fun z => by
    unfold eqW
    rcases lt_trichotomy (x z) (y z) with h | h | h
    · simp [h, h.ne, Nat.lt_asymm h]
    · simp [h]
    · simp [h, h.ne', Nat.lt_asymm h]

theorem dLv (src : Bool) (hc : c.Instant c3 π) {n : κ → ℕ} (hn : c.Dry (SM π) w n) :
    c.Dry (SM π) (a NodeT) fun z => lvl src (π z) (n z) := by
  cases src
  · exact Dry.look ((Moves.transfer (cherry (W := fun _ => 0) (t := a (a NodeT)) c2 (LvT false)) hc).dunes _) hn
  · exact Dry.look ((Moves.transfer (cherry (W := fun _ => 0) (t := a (a NodeT)) c1 (LvT true))
      (Instant.next hc inst_c3)).dunes _) hn

theorem gLvLen (src : Bool) (hc : c.Instant c3 π) {n : κ → ℕ} (hn : c.Dry (SM π) w n)
    (hnd : ∀ z, n z ≤ (Sh (π z)).d) : c.Grain (SM π) fun z => (lvl src (π z) (n z)).len :=
  ⟨dLen (dLv src hc hn) ((cS (Instant.next hc inst_c3_b3) LvB_small).mono fun z => lvl_len _ _ _ (hnd z)),
    (cS (Instant.next hc inst_c3_b3) LvB_small).mono fun z => lvl_len _ _ _ (hnd z)⟩

/-- `tapeW` of two state tapes, the first of bounded length. -/
theorem gTapeW {X Y : κ → Tape TState.T} (hX : c.Dry (SM π) (a TState) X) (hY : c.Dry (SM π) (a TState) Y)
    (hl : c.Grain (SM π) fun z => (X z).len) (hs : Small (SM π) fun z => (X z).len)
    (hYl : c.Grain (SM π) fun z => (Y z).len) :
    c.Grain (SM π) fun z => tapeW (X z) (Y z) := by
  have hj := chopG hl
  have hX1 := Dry.look (Dry.transfer hX (Instant.scan c fun z => (X z).len)) hj.dry
  have hY1 := Dry.look (Dry.transfer hY (Instant.scan c fun z => (X z).len)) hj.dry
  have he := ((gEqD (Dry.fst hX1) (Dry.fst hY1)).mul (gEqD (Dry.fst (Dry.snd hX1)) (Dry.fst (Dry.snd hY1)))).mul
    (gEqD (Dry.snd (Dry.snd hX1)) (Dry.snd (Dry.snd hY1)))
  have hcnt := Multiscale.PlanCanList.count_grain hl hs (fun z j => !decide ((X z).look j zS = (Y z).look j zS)) _
    (grain_sub (Grain.wc 1) he).dry fun d => state_eq_word _ _
  exact ((gEqD hl.dry hYl.dry).mul (gEqD hcnt.dry (Dry.wc 0))).congr fun z => rfl

/-- One ingress (`want = 1`, parent first) or egress (`want = 0`, index first) level. -/
theorem dFlagLevel (src : Bool) (want : ℕ) (hc : c.Instant c3 π) {i : κ → ℕ} (hi : c.Grain (SM π) i)
    (hid : ∀ z, i z < (Sh (π z)).d) :
    c.Dry (SM π) (a Desc) fun z => Tape.tab (lvl src (π z) (i z + 1)).len fun e =>
      ((if src then ((lvl src (π z) (i z + 1)).look e zN).2.1 else e),
        Tape.tab (2 * (m (π z) + Cube.WidthPlan.a (π z)))
        (flagN (π z) want (i z) (((lvl src (π z) (i z + 1)).look e zN).2.2.look (i z) zS).1
          (((lvl src (π z) (i z + 1)).look e zN).2.2.look (i z) zS).2.1
          (((lvl src (π z) (i z + 1)).look e zN).2.2.look (i z) zS).2.2
          ((lvl src (π z) (i z + 1)).look e zN).1)) := by
  have hi1 := hi.add (Grain.wc 1)
  have hn := gLvLen src hc hi1.dry fun z => hid z
  have hk : Small (SM π) fun z => (lvl src (π z) (i z + 1)).len :=
    (cSm (π := π) LvB_small).mono fun z => lvl_len _ _ _ (hid z)
  set n := fun z => (lvl src (π z) (i z + 1)).len
  have hcs : (c.scan n).Instant c3 fun d => π d.i := Instant.next (Instant.scan c n) hc
  have hcsb : (c.scan n).Instant b3 fun d => π d.i := Instant.next hcs inst_c3_b3
  have he := chopG hn
  have hnode := Dry.look (Dry.transfer (dLv src hc hi1.dry) (Instant.scan c n)) he.dry
  have gn : ∀ d : During n, GoodN (π d.i) ((lvl src (π d.i) (i d.i + 1)).look d.j zN) :=
    fun d => goodN_lvl _ _ _ (hid d.i) _
  have hi' := grain_lift (n := n) hi
  have hst := Dry.look (Dry.snd (Dry.snd hnode)) hi'.dry
  have gs : ∀ d : During n, GoodS (π d.i)
      (((lvl src (π d.i) (i d.i + 1)).look d.j zN).2.2.look (i d.i) zS) := fun d => (gn d).2.2.2 _
  have hfl := gFlags hcsb want hi' (gS1 hcsb hst gs) (gS2 hcsb hst gs) (gS3 hcsb hst gs) (gN1 hcsb hnode gn)
  have hfst : (c.scan n).Dry (fun d => SM π d.i) w fun d =>
      if src then ((lvl src (π d.i) (i d.i + 1)).look d.j zN).2.1 else d.j := by
    cases src
    · exact he.dry
    · exact (gN2 hcsb hnode gn).dry
  exact arrayG (t := Desc) hn hk _ (Dry.pair hfst hfl)

theorem dIngress (hc : c.Instant c3 π) {i : κ → ℕ} (hi : c.Grain (SM π) i)
    (hid : ∀ z, i z < (Sh (π z)).d) :
    c.Dry (SM π) (a Desc) fun z => (Sh (π z)).ingressLevel (Bk (π z)) (m (π z)) (i z) :=
  (dFlagLevel true 1 hc hi hid).congr fun z => (ingress_eq (π z) (i z) (hid z)).symm

theorem dEgress (hc : c.Instant c3 π) {i : κ → ℕ} (hi : c.Grain (SM π) i)
    (hid : ∀ z, i z < (Sh (π z)).d) :
    c.Dry (SM π) (a Desc) fun z => (Sh (π z)).egressLevel (Bk (π z)) (m (π z)) (i z) :=
  (dFlagLevel false 0 hc hi hid).congr fun z => (egress_eq (π z) (i z) (hid z)).symm

theorem dFold (hc : c.Instant c3 π) {i : κ → ℕ} (hi : c.Grain (SM π) i)
    (hid : ∀ z, i z < (Sh (π z)).d) :
    c.Dry (SM π) Dir fun z => (Sh (π z)).egressFold (Bk (π z)) (i z) := by
  have hn := gLvLen false hc hi.dry fun z => (hid z).le
  have hk : Small (SM π) fun z => (lvl false (π z) (i z)).len :=
    (cSm (π := π) LvB_small).mono fun z => lvl_len _ _ _ (hid z).le
  set n := fun z => (lvl false (π z) (i z)).len
  have hcs : (c.scan n).Instant c3 fun d => π d.i := Instant.next (Instant.scan c n) hc
  have he := chopG hn
  have hi1 := (grain_lift (n := n) hi).add (Grain.wc 1)
  have hm := gLvLen false hcs hi1.dry fun d => hid d.i
  have hmk : Small (fun d : During n => SM π d.i) fun d => (lvl false (π d.i) (i d.i + 1)).len :=
    (cSm (π := fun d : During n => π d.i) LvB_small).mono fun d => lvl_len _ _ _ (hid d.i)
  set n2 := fun d : During n => (lvl false (π d.i) (i d.i + 1)).len
  have hcs2 : ((c.scan n).scan n2).Instant c3 fun d => π d.i.i := Instant.next (Instant.scan _ n2) hcs
  have hcb2 : ((c.scan n).scan n2).Instant b3 fun d => π d.i.i := Instant.next hcs2 inst_c3_b3
  have hj := chopG hm
  have hnode := Dry.look (Dry.transfer (dLv false hcs hi1.dry) (Instant.scan _ n2)) hj.dry
  have gn : ∀ d : During n2, GoodN (π d.i.i) ((lvl false (π d.i.i) (i d.i.i + 1)).look d.j zN) :=
    fun d => goodN_lvl _ _ _ (hid d.i.i) _
  have hpv := gEq (gN2 hcb2 hnode gn) (grain_lift (n := n2) he)
  have hf := Multiscale.PlanCanList.filter_dry (t := p w w) hm hmk (fun d c => decide (((lvl false (π d.i) (i d.i + 1)).look c zN).2.1 = d.j))
    _ (fun _ c => (0, c)) hpv.dry
    (fun d => eq_word_iff (((lvl false (π d.i.i) (i d.i.i + 1)).look d.j zN).2.1) d.i.j)
    ((Dry.wc 0).pair hj.dry)
  have ha := arrayG (t := a (p w w)) hn hk (fun z e => Multiscale.PlanCanList.ofList (Ty.blank (p w w))
    (((List.range (lvl false (π z) (i z + 1)).len).filter fun c =>
      decide (((lvl false (π z) (i z + 1)).look c zN).2.1 = e)).map fun c => (0, c))) hf
  refine ha.congr fun z => ?_
  rw [fold_eq (π z) (i z) (hid z)]
  rfl

end Gen3

/-! ## Leaves and the free directory, parametric in the local-label numerics -/

/-- The numeric interface of the free-rectangle local labels (coset coordinates): the label
code of the red source of local label `l` of key `e`, a word deciding `Dst`, and the packed
local index of a blue label; each with its specification and a `Dry` derivation on any bench
reaching `b3`. -/
structure LocalCodes where
  srcC : ℕ → ℕ → ℕ → ℕ
  dstW : ℕ → ℕ → ℕ → ℕ
  pkW : ℕ → ℕ → ℕ → ℕ
  src_spec : ∀ k e l, e < nK k → l < 2 ^ ell k e → srcC k e l = (Sh k).labelCode (srcLoc k e l)
  dst_spec : ∀ k j (v : (Sh k).Label), j < nK k →
    (dstW k j ((Sh k).labelCode v) ≠ 0 ↔ (Bk k).Dst (key k j) v)
  pk_spec : ∀ k j (v : (Sh k).Label), j < nK k → (Bk k).Dst (key k j) v →
    pkW k j ((Sh k).labelCode v) =
      AdaptiveDFT.FlatLabelConvolutionRAM.pack ((Sh k).ell (key k j)) ((Sh k).localOf (Bk k) (key k j) v)
  src_dry : ∀ {κ : Type} {c : Bench false κ} {π : κ → ℕ}, c.Instant b3 π → ∀ {e l : κ → ℕ},
    c.Grain (SM π) e → c.Grain (SM π) l → (∀ z, e z < nK (π z)) → (∀ z, l z < 2 ^ ell (π z) (e z)) →
    c.Dry (SM π) w fun z => srcC (π z) (e z) (l z)
  dst_dry : ∀ {κ : Type} {c : Bench false κ} {π : κ → ℕ}, c.Instant b3 π → ∀ {j u : κ → ℕ},
    c.Grain (SM π) j → c.Grain (SM π) u → (∀ z, j z < nK (π z)) → (∀ z, u z < W (π z)) →
    c.Dry (SM π) w fun z => dstW (π z) (j z) (u z)
  pk_dry : ∀ {κ : Type} {c : Bench false κ} {π : κ → ℕ}, c.Instant b3 π → ∀ {j u : κ → ℕ},
    c.Grain (SM π) j → c.Grain (SM π) u → (∀ z, j z < nK (π z)) → (∀ z, u z < W (π z)) →
    c.Dry (SM π) w fun z => pkW (π z) (j z) (u z)

def KT (k : ℕ) : Tape KeyEnc.T := (keyTab k).1

theorem KT_len (k : ℕ) : (KT k).len = nK k := rfl

theorem KT_look (k e : ℕ) (he : e < nK k) : (KT k).look e (Ty.blank KeyEnc) = keyEnc k (key k e) := by
  have h : KT k = Tape.tab (nK k) fun e => keyEnc k (key k e) := rfl
  rw [h, Tape.look_tab, if_pos he]

theorem nK_le (k : ℕ) : nK k ≤ W k * W k := Multiscale.InputsWidth.keyList_length_le (Sh k) (Bk k)

theorem kst_len_le (k j : ℕ) : ((KT k).look j (Ty.blank KeyEnc)).2.1.len ≤ (Sh k).d := by
  by_cases hj : j < nK k
  · rw [KT_look k j hj]
    show (Multiscale.PlanCanList.ofList (0, 0, 0) ((Sh k).keyStates (key k j))).len ≤ _
    rw [Multiscale.PlanCanList.ofList_len]; simp [Shape.keyStates]
  · have h : KT k = Tape.tab (nK k) fun e => keyEnc k (key k e) := rfl
    rw [h, Tape.look_tab, if_neg hj]; exact Nat.zero_le _

theorem kell_le (k j : ℕ) : ((KT k).look j (Ty.blank KeyEnc)).1.2.2 ≤ bnd k := by
  by_cases hj : j < nK k
  · rw [KT_look k j hj]
    have h1 := Multiscale.InputsWidth.ell_le (Sh k) (key k j)
    have h2 : (keyEnc k (key k j)).1.2.2 = (Sh k).ell (key k j) := by simp only [keyEnc]
    have h3 : (Sh k).labelBits = labelBits k := rfl
    rw [h2, h3] at *; exact h1.trans (Nat.le_add_right _ _)
  · have h : KT k = Tape.tab (nK k) fun e => keyEnc k (key k e) := rfl
    rw [h, Tape.look_tab, if_neg hj]; exact Nat.zero_le _

section Gen4
variable {κ : Type} {c : Bench false κ} {π : κ → ℕ}

theorem dKT (hc : c.Instant b3 π) {j : κ → ℕ} (hj : c.Dry (SM π) w j) :
    c.Dry (SM π) KeyEnc fun z => (KT (π z)).look (j z) (Ty.blank KeyEnc) :=
  Dry.look ((rd hc (Moves.fst b3key)).dunes _) hj

theorem gNK (hc : c.Instant b3 π) : c.Grain (SM π) fun z => nK (π z) :=
  Grain.congr (x := fun z => (KT (π z)).len)
    ⟨dLen ((rd hc (Moves.fst b3key)).dunes _) ((cS hc (W_small.mul W_small)).mono fun z => by
      rw [KT_len]; exact nK_le _),
    (cS hc (W_small.mul W_small)).mono fun z => by rw [KT_len]; exact nK_le _⟩ fun z => KT_len _

theorem gKstLen (hc : c.Instant b3 π) {j : κ → ℕ} (hj : c.Dry (SM π) w j) :
    c.Grain (SM π) fun z => ((KT (π z)).look (j z) (Ty.blank KeyEnc)).2.1.len :=
  ⟨dLen (Dry.fst (Dry.snd (dKT hc hj))) ((cS hc d_small).mono fun z => by have := kst_len_le (π z) (j z); omega),
    (cS hc d_small).mono fun z => by have := kst_len_le (π z) (j z); omega⟩

/-- The leaf index word `leafN`. -/
theorem dLeafN (hc : c.Instant c3 π) {lc : κ → ℕ} (hlc : c.Dry (SM π) w lc) {ks : κ → Tape TState.T}
    (hks : c.Dry (SM π) (a TState) ks) (hksl : c.Grain (SM π) fun z => (ks z).len) :
    c.Dry (SM π) w fun z => leafN (π z) (lc z) (ks z) := by
  have hb : c.Instant b3 π := Instant.next hc inst_c3_b3
  have hd := gd hb
  have hn := gLvLen true hc hd.dry fun z => le_rfl
  have hk : Small (SM π) fun z => (lvl true (π z) (Sh (π z)).d).len :=
    (cSm (π := π) LvB_small).mono fun z => lvl_len _ _ _ le_rfl
  set n := fun z => (lvl true (π z) (Sh (π z)).d).len
  have hcsb : (c.scan n).Instant b3 fun d => π d.i := Instant.next (Instant.scan c n) hb
  have hj := chopG hn
  have hnode := Dry.look (Dry.transfer (dLv true hc hd.dry) (Instant.scan c n)) hj.dry
  have gn : ∀ d : During n, GoodN (π d.i) ((lvl true (π d.i) (Sh (π d.i)).d).look d.j zN) :=
    fun d => goodN_lvl _ _ _ le_rfl _
  have hT := Dry.snd (Dry.snd hnode)
  have hlc' := Dry.transfer hlc (Instant.scan c n)
  have hks' := Dry.transfer hks (Instant.scan c n)
  have hpv := (gEqD (Dry.fst hnode) hlc').mul
    (gTapeW hT hks' (gN3 hcsb hnode gn)
      ((cSm (π := fun d : During n => π d.i) d_small).mono fun d => (gn d).2.2.1.trans (Nat.le_succ _))
      (grain_lift hksl))
  have hf := Multiscale.PlanCanList.find_dry hn hk (fun z j => decide (((lvl true (π z) (Sh (π z)).d).look j zN).1 = lc z) &&
      tapeEq ((lvl true (π z) (Sh (π z)).d).look j zN).2.2 (ks z)) _ hpv.dry
    (fun d => leaf_word_iff _ _ _ _)
  exact (Dry.snd hf).congr fun z => rfl

end Gen4

/-! ## The leaf and directory tables -/

def ellR (k e : ℕ) : ℕ := ((KT k).look e (Ty.blank KeyEnc)).1.2.2

theorem ellR_eq (k e : ℕ) (he : e < nK k) : ellR k e = ell k e := by
  unfold ellR; rw [KT_look k e he]; simp only [keyEnc]; rfl

theorem kst_eq (k e : ℕ) (he : e < nK k) :
    ((KT k).look e (Ty.blank KeyEnc)).2.1 = Multiscale.PlanCanList.ofList zS ((Sh k).keyStates (key k e)) := by
  rw [KT_look k e he]; simp only [keyEnc]; rfl

theorem inst_c3_self : c3.Instant c3 id := ⟨envNow c3, Small.self _⟩

theorem twoE_small : Small small fun k => 2 ^ bnd k := (Small.self _).mono two_bnd_le

theorem leaf_dry (Lc : LocalCodes) : c3.Dry small (a (a w)) fun k =>
    Tape.tab (nK k) fun e => Tape.tab (2 ^ ell k e) fun l => (Sh k).leafIndex (Bk k) (key k e) (srcLoc k e l) := by
  have hb : c3.Instant b3 id := inst_c3_b3
  have hn := gNK hb
  set n := fun k => nK (id k)
  have hcs : (c3.scan n).Instant c3 During.i := Instant.scan c3 n
  have hcsb : (c3.scan n).Instant b3 During.i := Instant.next hcs inst_c3_b3
  have hE := chopG hn
  have hell : (c3.scan n).Grain (fun d => SM id d.i) fun d => ellR d.i d.j :=
    ⟨Dry.snd (Dry.snd (Dry.fst (dKT hcsb hE.dry))), (cS hcsb bnd_small).mono fun d => kell_le _ _⟩
  have h2 := gTwo hcsb hell fun d => kell_le _ _
  set n2 := fun d : During n => 2 ^ ellR d.i d.j
  have hcs2 : ((c3.scan n).scan n2).Instant c3 fun d => d.i.i := Instant.next (Instant.scan _ n2) hcs
  have hcs2b : ((c3.scan n).scan n2).Instant b3 fun d => d.i.i := Instant.next hcs2 inst_c3_b3
  have hE' := grain_lift (n := n2) hE
  have hlc := Lc.src_dry hcs2b hE' (chopG h2) (fun d => d.i.hj) fun d => by
    have h : d.j < 2 ^ ellR d.i.i d.i.j := d.hj
    rw [ellR_eq d.i.i d.i.j d.i.hj] at h; exact h
  have hks := Dry.fst (Dry.snd (dKT hcs2b hE'.dry))
  have hksl := gKstLen hcs2b hE'.dry
  have hleaf := dLeafN hcs2 hlc hks hksl
  have hin := arrayG (t := w) h2 ((cSm (π := fun d : During n => d.i) twoE_small).mono fun d =>
      Nat.pow_le_pow_right (by norm_num) (kell_le _ _))
    (fun d l => leafN d.i (Lc.srcC d.i d.j l) ((KT d.i).look d.j (Ty.blank KeyEnc)).2.1) hleaf
  have hout := arrayG (t := a w) hn ((W_small.mul W_small).mono fun k => nK_le k)
    (fun k e => Tape.tab (2 ^ ellR k e) fun l => leafN k (Lc.srcC k e l) ((KT k).look e (Ty.blank KeyEnc)).2.1) hin
  refine hout.congr fun k => Multiscale.PlanCanList.tab_congr fun e he => ?_
  rw [ellR_eq k e he]
  refine Multiscale.PlanCanList.tab_congr fun l hl => ?_
  rw [leaf_eq, ← Lc.src_spec k e l he hl, kst_eq k e he]

theorem dir_dry (Lc : LocalCodes) : c3.Dry small Dir fun k => (Sh k).freeDirectory (Bk k) := by
  have hb : c3.Instant b3 id := inst_c3_b3
  have hd := gd hb
  have hn := gLvLen false inst_c3_self hd.dry fun _ => le_rfl
  have hk : Small small fun k => (lvl false k (Sh k).d).len := LvB_small.mono fun k => lvl_len _ _ _ le_rfl
  set n := fun k => (lvl false (id k) (Sh (id k)).d).len
  have hcs : (c3.scan n).Instant c3 During.i := Instant.scan c3 n
  have hcsb : (c3.scan n).Instant b3 During.i := Instant.next hcs inst_c3_b3
  have he := chopG hn
  have hnode := Dry.look (Dry.transfer (dLv false inst_c3_self hd.dry) (Instant.scan c3 n)) he.dry
  have gn : ∀ d : During n, GoodN d.i ((lvl false d.i (Sh d.i).d).look d.j zN) :=
    fun d => goodN_lvl _ _ _ le_rfl _
  have hK := gNK hcsb
  set n2 := fun d : During n => nK d.i
  have hcs2 : ((c3.scan n).scan n2).Instant c3 fun d => d.i.i := Instant.next (Instant.scan _ n2) hcs
  have hcs2b : ((c3.scan n).scan n2).Instant b3 fun d => d.i.i := Instant.next hcs2 inst_c3_b3
  have hj := chopG hK
  have hnode' := Dry.transfer hnode (Instant.scan _ n2)
  have gn' : ∀ d : During n2, GoodN d.i.i ((lvl false d.i.i (Sh d.i.i).d).look d.i.j zN) := fun d => gn d.i
  have hu := gN1 hcs2b hnode' gn'
  have hX := Dry.fst (Dry.snd (dKT hcs2b hj.dry))
  have hXl := gKstLen hcs2b hj.dry
  have hY := Dry.snd (Dry.snd hnode')
  have hYl := gN3 hcs2b hnode' gn'
  have htw := gTapeW hX hY hXl ((cSm (π := fun d : During n2 => d.i.i) d_small).mono fun d =>
    (kst_len_le _ _).trans (Nat.le_succ _)) hYl
  have hdw := Lc.dst_dry hcs2b hj hu (fun d => d.hj) fun d => (gn' d).1
  have hpk := Lc.pk_dry hcs2b hj hu (fun d => d.hj) fun d => (gn' d).1
  have hf := Multiscale.PlanCanList.filter_dry (t := p w w) hK ((cSm (π := fun d : During n => d.i) (W_small.mul W_small)).mono
      fun d => nK_le _)
    (fun d j => tapeEq ((KT d.i).look j (Ty.blank KeyEnc)).2.1 ((lvl false d.i (Sh d.i).d).look d.j zN).2.2 &&
      decide (Lc.dstW d.i j ((lvl false d.i (Sh d.i).d).look d.j zN).1 ≠ 0))
    _ (fun d j => (j, Lc.pkW d.i j ((lvl false d.i (Sh d.i).d).look d.j zN).1))
    (Dry.branch htw.dry (Dry.wc 0) hdw) (fun d => dir_word_iff _ _ _) (Dry.pair hj.dry hpk)
  have hout := arrayG (t := a (p w w)) hn hk (fun k e => Multiscale.PlanCanList.ofList (Ty.blank (p w w))
    (((List.range (nK k)).filter fun j =>
      tapeEq ((KT k).look j (Ty.blank KeyEnc)).2.1 ((lvl false k (Sh k).d).look e zN).2.2 &&
        decide (Lc.dstW k j ((lvl false k (Sh k).d).look e zN).1 ≠ 0)).map fun j =>
      (j, Lc.pkW k j ((lvl false k (Sh k).d).look e zN).1))) hf
  refine hout.congr fun k => ?_
  rw [dir_eq k (fun j u => decide (Lc.dstW k j u ≠ 0)) (Lc.pkW k)
    (fun j hj v => decide_eq_decide.2 (Lc.dst_spec k j v hj)) (fun j hj v hv => Lc.pk_spec k j v hj hv)]
  unfold dirN
  have e1 : n k = (lvl false k (Sh k).d).len := rfl
  rw [e1]
  refine Multiscale.PlanCanList.tab_congr fun e _ => ?_
  have e2 : Ty.blank (p w w) = ((0, 0) : ℕ × ℕ) := rfl
  rw [e2, show KT k = (keyTab k).1 from rfl]

theorem dSmall_d : Small small fun k => (Sh k).d :=
  d_small.mono fun _ => Nat.le_succ _

theorem trees_c3 (Lc : LocalCodes) : c3.Dry small TTrees trees := by
  have hb : c3.Instant b3 id := inst_c3_b3
  have hd := gd hb
  have hcs : (c3.scan fun k => (Sh k).d).Instant c3 During.i := Instant.scan c3 _
  have hj := chopG hd
  have hrev : (c3.scan fun k => (Sh k).d).Grain (fun d => SM id d.i) fun d => (Sh d.i).d - 1 - d.j :=
    grain_sub (grain_sub (grain_lift hd) (Grain.wc 1)) hj
  have hrevd : ∀ d : During fun k => (Sh (id k)).d, (Sh d.i).d - 1 - d.j < (Sh d.i).d := fun d => by
    have h : d.j < (Sh d.i).d := d.hj
    omega
  have hI := arrayG (t := a Desc) hd dSmall_d (fun k i => (Sh k).ingressLevel (Bk k) (m k) i)
    (dIngress hcs hj fun d => d.hj)
  have hE := arrayG (t := a Desc) hd dSmall_d (fun k i => (Sh k).egressLevel (Bk k) (m k) ((Sh k).d - 1 - i))
    (dEgress hcs hrev hrevd)
  have hF := arrayG (t := Dir) hd dSmall_d (fun k i => (Sh k).egressFold (Bk k) ((Sh k).d - 1 - i))
    (dFold hcs hrev hrevd)
  exact ((hI.pair (hE.pair hF)).pair ((leaf_dry Lc).pair (dir_dry Lc))).congr fun _ => rfl

/-- **D2, parametric in the local-label numerics.** -/
theorem stage_trees_of (Lc : LocalCodes) : b3.Dry small TTrees trees :=
  PolyCan.bind stt_dry (PolyCan.bind (lv_dry true)
    (PolyCan.bind (Dry.transfer (lv_dry false) inst_c2 : c2.Dry small (a (a NodeT)) (LvT false)) (trees_c3 Lc)))
end
end Cube.PlanStageTrees


