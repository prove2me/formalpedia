-- Prove2me | Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
-- name    : Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T17:45:21.668998+00:00
-- url     : https://prove2.me/theorems/d2db3744-0dc7-4d3b-868b-a84eb257ce52
-- title:
--   Is Ample LBOf Rel Ample Of Is Affine
-- statement:
--   Definitions and structural lemmas for Is Ample LBOf Rel Ample Of Is Affine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsAmpleLBOfRelAmpleOfIsAffine.lean

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_coord
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_basicOpen
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_62.hex_61.Thm_GlobalTheory_nonzeroLocus_genSec
import Theorems.hex_19.hex_69.Thm_GlobalTheory_nonzeroLocus_inf_powSecFn
import Theorems.hex_c8.hex_af.Thm_GlobalTheory_nonzeroLocus_secCast
import Theorems.hex_74.hex_46.Thm_GlobalTheory_nonzeroLocus_secOfPowPow
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_nonzeroLocus_secPow
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_nonzeroLocus_secToPow
import Theorems.hex_3b.hex_49.Thm_GlobalTheory_nonzeroLocus_secToPowPow
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


set_option autoImplicit false
noncomputable section
namespace GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}}
def IsGenerated (L : LB X) : Prop :=
  ∃ (n : ℕ) (s : Fin n → L.Sec), ⨆ i, nonzeroLocus (s i) = ⊤
structure IsAmpleLB (L : LB X) : Prop where

  isLB : L.IsLB

  compactSpace : CompactSpace X

  exists_affine : ∀ x : X, ∃ n, 1 ≤ n ∧ ∃ s : (lbPow L n).Sec, x ∈ nonzeroLocus s ∧ IsAffineOpen (nonzeroLocus s)
variable {L M : LB X}
section Generated
theorem IsGenerated.exists_mem (h : IsGenerated L) (x : X) : ∃ s : L.Sec, x ∈ nonzeroLocus s := by
  obtain ⟨n, s, hs⟩ := h
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hs.ge (Set.mem_univ x))
  exact ⟨s i, hi⟩
theorem IsGenerated.isLB (h : IsGenerated L) : L.IsLB := by
  have coc : ∀ (y : X) i j k, y ∈ L.U i → y ∈ L.U j → y ∈ L.U k →
      gm (𝟙 X) y (L.U i ⊓ L.U j) (L.g i j) * gm (𝟙 X) y (L.U j ⊓ L.U k) (L.g j k) =
        gm (𝟙 X) y (L.U i ⊓ L.U k) (L.g i k) := fun y i j k hi hj hk => by
    obtain ⟨s, hs⟩ := h.exists_mem y
    have u := (mem_nonzeroLocus_iff_isUnit s hk).1 hs
    refine Units.ext (u.mul_right_cancel ?_)
    rw [Units.val_mul, mul_assoc, ← gs_compat s (𝟙 X) y hj hk, ← gs_compat s (𝟙 X) y hi hj,
      ← gs_compat s (𝟙 X) y hi hk]
  refine ⟨top_le_iff.1 fun y _ => ?_, fun i => unit_ext fun y hy => ?_, fun i j k => unit_ext fun y hy => ?_⟩
  · obtain ⟨s, hs⟩ := h.exists_mem y
    exact Opens.mem_iSup.2 (exists_chart_of_mem_nonzeroLocus hs)
  · rw [gm_res (𝟙 X) y _ hy, map_one]
    exact mul_eq_left.1 (coc y i i i hy hy hy)
  · rw [map_mul, gm_res (𝟙 X) y _ hy, gm_res (𝟙 X) y _ hy, gm_res (𝟙 X) y _ hy]
    exact coc y i j k hy.1.1 hy.1.2 hy.2
theorem isGenerated_of_gen (hL : L.IsLB) (t : L.Gen) (ht : t.IsGen) : IsGenerated L :=
  ⟨1, fun _ => DVR.genSec t ht, by simp only [nonzeroLocus_genSec hL, iSup_const]⟩
theorem isGenerated_triv (X : Scheme.{0}) : IsGenerated (LB.triv X) :=
  isGenerated_of_gen (LB.isLB_triv X) ⟨fun _ => 1⟩ fun _ _ => by simp only [map_one, mul_one]
theorem IsGenerated.pull (h : IsGenerated L) (f : Y ⟶ X) : IsGenerated (L.pull f) := by
  obtain ⟨n, s, hs⟩ := h
  refine ⟨n, fun i => secPull (s i) f, top_le_iff.1 fun y _ => ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hs.ge (Set.mem_univ (f y)))
  exact Opens.mem_iSup.2 ⟨i, (nonzeroLocus_secPull (s i) f).ge hi⟩
end Generated
section Ample
theorem isAmpleLB_of_cover (hL : L.IsLB) {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Finite ι] (s : ι → (lbPow L n).Sec)
    (hs : ⨆ i, nonzeroLocus (s i) = ⊤) (ha : ∀ i, IsAffineOpen (nonzeroLocus (s i))) : IsAmpleLB L where
  isLB := hL
  compactSpace := ⟨by
    have e : (Set.univ : Set X) = ⋃ i, (nonzeroLocus (s i) : Set X) := by
      rw [← Opens.coe_iSup, hs, Opens.coe_top]
    rw [e]
    exact isCompact_iUnion fun i => (ha i).isCompact⟩
  exists_affine x := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hs.ge (Set.mem_univ x))
    exact ⟨n, hn, s i, hi, ha i⟩
theorem isAmpleLB_pow_iff (hL : L.IsLB) {k : ℕ} (hk : 1 ≤ k) : IsAmpleLB (lbPow L k) ↔ IsAmpleLB L := by
  refine ⟨fun h => ⟨hL, h.compactSpace, fun x => ?_⟩, fun h => ⟨isLB_lbPow hL k, h.compactSpace, fun x => ?_⟩⟩
  · obtain ⟨n, hn, s, hs, ha⟩ := h.exists_affine x
    have e := nonzeroLocus_secOfPowPow s
    exact ⟨k * n, Nat.mul_pos hk hn, secOfPowPow s, e.ge hs, e ▸ ha⟩
  · obtain ⟨n, hn, s, hs, ha⟩ := h.exists_affine x
    have e : nonzeroLocus (secToPowPow (secCast (Nat.mul_comm n k) (secPow s k))) = nonzeroLocus s := by
      rw [nonzeroLocus_secToPowPow, nonzeroLocus_secCast, nonzeroLocus_secPow s hk]
    exact ⟨n, hn, _, e.ge hs, e ▸ ha⟩
end Ample
section Inhabitants
theorem isAmpleLB_of_isQuasiAffine [X.IsQuasiAffine] (hL : L.IsLB) : IsAmpleLB L := by
  refine ⟨hL, inferInstance, fun x => ?_⟩
  obtain ⟨k, hk⟩ := exists_chart hL x
  obtain ⟨_, ⟨r, hr, rfl⟩, hx, hle⟩ := Opens.isBasis_iff_nbhd.1 (Scheme.IsQuasiAffine.isBasis_basicOpen X) hk
  obtain ⟨u, hu⟩ := exists_sec_nonzeroLocus_eq_basicOpen hL r k hle
  have e : nonzeroLocus (secToPow u 1) = X.basicOpen r := (nonzeroLocus_secToPow u le_rfl).trans hu
  exact ⟨1, le_rfl, secToPow u 1, e.ge hx, e ▸ hr⟩
theorem isAmpleLB_of_isAffine [IsAffine X] (hL : L.IsLB) : IsAmpleLB L := isAmpleLB_of_isQuasiAffine hL
theorem isAmpleLB_triv_iff : IsAmpleLB (LB.triv X) ↔ X.IsQuasiAffine := by
  refine ⟨fun h => ?_, fun _ => isAmpleLB_of_isQuasiAffine (LB.isLB_triv X)⟩
  have := h.compactSpace
  refine Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen X fun x => ?_
  obtain ⟨n, -, s, hs, ha⟩ := h.exists_affine x
  have e : nonzeroLocus s = X.basicOpen (U := ⊤) (powSecFn s PUnit.unit) :=
    (inf_top_eq _).symm.trans (nonzeroLocus_inf_powSecFn s PUnit.unit)
  exact ⟨powSecFn s PUnit.unit, e ▸ ha, e.le hs⟩
theorem isAmple_projective_O_one (R : Type) [CommRing R] (N : ℕ) : IsAmpleLB (ProjSpace.O1 R N) :=
  isAmpleLB_of_cover (ProjSpace.O1_isLB R N) le_rfl (fun k => secToPow (ProjSpace.coord R N k) 1)
    (by simp only [nonzeroLocus_secToPow _ le_rfl, ProjSpace.iSup_nonzeroLocus_coord])
    fun k => by
      rw [nonzeroLocus_secToPow _ le_rfl, ProjSpace.nonzeroLocus_coord]
      exact ProjSpace.isAffineOpen_chart R N k
example [Nonempty X] (L : LB X) [IsEmpty L.ι] : ¬ IsGenerated L ∧ ¬ IsAmpleLB L := by
  have h : ¬ L.IsLB := fun h => by
    obtain ⟨i, -⟩ := exists_chart h (Classical.arbitrary X)
    exact isEmptyElim i
  exact ⟨fun h' => h h'.isLB, fun h' => h h'.isLB⟩
example : IsAmpleLB (LB.triv (Sp ℤ)) ∧ IsGenerated (LB.triv (Sp ℤ)) :=
  ⟨isAmpleLB_of_isAffine (LB.isLB_triv _), isGenerated_triv _⟩
example (h : ¬ X.IsSeparated) : IsGenerated (LB.triv X) ∧ ¬ IsAmpleLB (LB.triv X) :=
  ⟨isGenerated_triv X, fun h' => h (have := isAmpleLB_triv_iff.1 h'; inferInstance)⟩
example : IsAmpleLB (lbPow (ProjSpace.O1 ℚ 2) 3) :=
  (isAmpleLB_pow_iff (ProjSpace.O1_isLB ℚ 2) (by norm_num)).2 (isAmple_projective_O_one ℚ 2)
end Inhabitants
end GlobalTheory


