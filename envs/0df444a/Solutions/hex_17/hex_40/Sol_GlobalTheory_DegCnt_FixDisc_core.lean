-- Prove2me | solution 1 for GlobalTheory.DegCnt.FixDisc.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:11.727234+00:00
-- url     : https://prove2.me/submissions/0041785e-db73-496c-bd49-ede24b15dd82

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_28.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedData
import Theorems.hex_5b.hex_8c.Thm_GlobalTheory_DegCnt_FixDisc_lattice_map
import Theorems.hex_c7.hex_65.Thm_P2M_GlobalTheory_DegCnt_FixDisc_idx_gmap__5fad5dddc642
import Theorems.hex_a5.hex_14.Thm_GlobalTheory_DegCnt_FixDisc_mem_fixSp
import Theorems.hex_23.hex_50.Thm_GlobalTheory_DegCnt_FixDisc_exists_proj_aut
import Theorems.hex_b9.hex_ab.Thm_GlobalTheory_DegCnt_FixDisc_flip_nondeg
import Theorems.hex_fd.hex_49.Thm_GlobalTheory_DegCnt_FixDisc_disc_latIn
import Theorems.hex_10.hex_9e.Thm_GlobalTheory_DegCnt_FixDisc_exists_same_index
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c0.hex_01.Thm_GlobalTheory_Mass_DiscOrder_idxN_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.FixDisc
open GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.FixDisc
theorem _root_.solution {H : HermSpace K V} (hK : IsCMUnram K) (hP : PD H.B.flip) {η : V ≃ₗ[K] V}
    (hη : ∀ x y, H.B (η x) (η y) = H.B x y) {g : ℕ} (hg : 0 < g) {A D : Submodule (𝓞 K) V}
    (hA : Submodule.IsLattice K A) (hD : Submodule.IsLattice K D) (hle : D ≤ Formalism.HermitianLatticesTheory.dual H.B.flip A)
    (hfix : ∀ t ∈ fixSp η, t ∈ D → t ∈ A)
    (hpair : ∀ y ∈ D, (g : K)⁻¹ • (y - η y) ∈ Formalism.HermitianLatticesTheory.dual H.B.flip A) :
    (discN (hRes H.B.flip (fixSp η)) (latIn (fixSp η) A) : ℝ) ≤
      (2 / (g : ℝ)) ^ (2 * (Module.finrank K V - Module.finrank K (fixSp η)) * fDeg K) *
        idxN (Formalism.HermitianLatticesTheory.dual H.B.flip A) D := by
  obtain ⟨p, F, p1, p2, p3, hF, hN⟩ := exists_proj_aut hK hP hη hg
  obtain ⟨B, C, hB, hC, hBC, hDC, hi, hBm⟩ := exists_same_index p p1 hD
  have dl := (dualLattice (𝓞 K) K V H.B.flip (flip_isSymm H) (flip_nondeg hP) star_algebraMap_ringOfIntegers_mem_range A hA).1
  have key : ∀ b ∈ gmap F B, ∃ m : fixSp η, (m : V) ∈ D ∧ ∃ y ∈ D, b = m + (g : K)⁻¹ • (y - η y) := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨m, hm, y, hy, rfl⟩ := hBm b hb
    refine ⟨m, hm, y, hy, ?_⟩
    change F _ = _
    rw [hF, map_add, map_sub, p1, p1, sub_self, add_zero, map_add, map_sub, (mem_fixSp η m).1 m.2,
      (mem_fixSp η (p y)).1 (p y).2]
    congr 2
    abel
  have h1 : gmap F B ≤ Formalism.HermitianLatticesTheory.dual H.B.flip A := by
    intro b hb
    obtain ⟨m, hm, y, hy, rfl⟩ := key b hb
    exact Submodule.add_mem _ (hle hm) (hpair y hy)
  have h2 : gmap F B ≤ (latIn (fixSp η) A).comap (p.restrictScalars (𝓞 K)) := by
    intro b hb
    obtain ⟨m, hm, y, hy, rfl⟩ := key b hb
    change ((p _ : fixSp η) : V) ∈ A
    rw [map_add, map_smul, p3, smul_zero, add_zero, p1]
    exact hfix m m.2 hm
  have hFB : Submodule.IsLattice K (gmap F B) := lattice_map hB (F : V →ₗ[K] V) F.surjective
  have h3 : idxN (Formalism.HermitianLatticesTheory.dual H.B.flip A) ((latIn (fixSp η) A).comap (p.restrictScalars (𝓞 K))) ≤
      idxN (Formalism.HermitianLatticesTheory.dual H.B.flip A) (gmap F B) :=
    AddSubgroup.relIndex_le_of_le_left ((Submodule.toAddSubgroup_le _ _).mpr h2) (idxN_ne_zero hFB dl.fg)
  have h4 := congrArg (fun q : ℚ => (q : ℝ)) (idx_gmap' dl hB hC F hBC hDC hi hle h1)
  simp only [Rat.cast_mul, Rat.cast_natCast] at h4
  rw [disc_latIn hP p p1 p2 hA]
  refine (Nat.cast_le.2 h3).trans ?_
  rw [h4]
  exact mul_le_mul_of_nonneg_right hN (by positivity)
end GlobalTheory.DegCnt.FixDisc
