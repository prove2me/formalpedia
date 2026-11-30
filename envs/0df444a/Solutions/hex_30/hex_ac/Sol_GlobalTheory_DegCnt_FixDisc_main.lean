-- Prove2me | solution 1 for GlobalTheory.DegCnt.FixDisc.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:09:04.737589+00:00
-- url     : https://prove2.me/submissions/33b2a062-2ca7-4520-8e5a-fdcf794b7527

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_28.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedData
import Theorems.hex_3d.hex_70.Thm_GlobalTheory_DegCnt_FixDisc_lattice_of_idx
import Theorems.hex_a5.hex_14.Thm_GlobalTheory_DegCnt_FixDisc_mem_fixSp
import Theorems.hex_b9.hex_ab.Thm_GlobalTheory_DegCnt_FixDisc_flip_nondeg
import Theorems.hex_17.hex_40.Thm_GlobalTheory_DegCnt_FixDisc_core
import Theorems.hex_ac.hex_47.Thm_Formalism_HermitianLatticesTheory_dualBasic
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_d9.hex_0f.Thm_GlobalTheory_HermLat_mem_isomGrp
import Theorems.hex_75.hex_10.Thm_GlobalTheory_Mass_DiscOrder_idxN_dual
import Theorems.hex_23.hex_e4.Thm_GlobalTheory_Mass_DiscOrder_idxN_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.FixDisc
open GlobalTheory.Mass.DiscOrder
namespace GlobalTheory.DegCnt.FixDisc
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → GlobalTheory.Mass.PD H.B.flip → ∀ (L₀ : Submodule (𝓞 K) V) (g j D₀ : ℕ), GlobalTheory.Mass.IsIntLat H.B.flip L₀ → GlobalTheory.Mass.discN H.B.flip L₀ = D₀ → GenBy (Formalism.HermitianLatticesTheory.dual H.B.flip L₀) L₀ 1 → 2 ≤ g → ∀ (x x' : ℕ), 1 ≤ x → 1 ≤ x' → ∀ p ∈ Trip H g L₀ j x x', (GlobalTheory.Mass.discN (GlobalTheory.Mass.hRes H.B.flip (fixSp p.2.2)) (GlobalTheory.Mass.latIn (fixSp p.2.2) (fixLat p.1.2)) : ℝ) ≤ (2 / (g : ℝ)) ^ (2 * ((Module.finrank K V) - Module.finrank K (fixSp p.2.2)) * (Formalism.HermitianLatticesTheory.fDeg K)) * D₀ * x * x' := by
  intro K V _ _ _ _ _ _ _ _ H hK hP L₀ g j D₀ hL hD₀ _ hg x x' hx hx' p hp
  obtain ⟨⟨-, -, m1, i1, -⟩, ⟨-, -, m2, i2, -⟩, hη, -, hΓ⟩ := hp
  have hη' := (mem_isomGrp H _).1 hη
  have l1 : fixLat p.1.2 ≤ L₀ := fun y hy => (m1.1 hy).2
  have l2 : fixLat p.2.1.2 ≤ L₀ := fun y hy => (m2.1 hy).2
  change GlobalTheory.Mass.idxN L₀ (fixLat p.1.2) = x at i1
  change GlobalTheory.Mass.idxN L₀ (fixLat p.2.1.2) = x' at i2
  have hA := lattice_of_idx hL.1 l1 (by omega)
  have hD := lattice_of_idx hL.1 l2 (by omega)
  obtain ⟨an, -, -, hint, -⟩ :=
    Formalism.HermitianLatticesTheory.dualBasic (𝓞 K) K V H.B.flip (flip_isSymm H) Formalism.HermitianLatticesTheory.star_algebraMap_ringOfIntegers_mem_range
  have l3 := (hint L₀).1 hL.2
  have l4 := an _ _ l1
  have hg0 : (g : K) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
  have hc := core hK hP hη' (by omega : 0 < g) hA hD (l2.trans (l3.trans l4))
    (fun t ht hD => by
      have h1 : (p.2.2 t, t) ∈ p.1.2 := (hΓ t t).1 hD
      rw [(mem_fixSp _ t).1 ht] at h1
      exact h1)
    (fun y hy => by
      rw [Formalism.HermitianLatticesTheory.dualBasic_mem_dual]
      intro z hz
      have h1 : (p.2.2 y, y) ∈ p.1.2 := (hΓ y y).1 hy
      have h2 : (z, z) ∈ p.1.2 := hz
      obtain ⟨t, ht⟩ := m1.2.2.2.2.2.2 _ h1 _ h2
      refine Submodule.mem_one.2 ⟨-t, ?_⟩
      rw [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, ← neg_sub, ht,
        map_mul, map_natCast, map_neg, smul_eq_mul]
      field_simp)
  rw [← idxN_mul (l2.trans l3) l4, ← idxN_mul l2 l3, i2,
    idxN_dual H.B.flip (flip_isSymm H) (flip_nondeg hP) hA x L₀ hL.1 l1 i1] at hc
  change GlobalTheory.Mass.idxN _ _ = D₀ at hD₀
  rw [hD₀] at hc
  refine hc.trans (le_of_eq ?_)
  push_cast
  ring
end GlobalTheory.DegCnt.FixDisc
