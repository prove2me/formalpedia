-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.br_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:09.994259+00:00
-- url     : https://prove2.me/submissions/a89367e4-d78f-4520-8f9d-a64d26550a37

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
open Module
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution {M : Submodule (𝓞 K) V} (hfgM : M.FG) (la : HeightOneSpectrum (𝓞 K)) {ρ : ℕ}
    (φ : Fin ρ → V →ₗ[K] K) :
    ∃ t : K, t ≠ 0 ∧ ∀ i, ∀ f ∈ M, la.valuation K ((t • φ i) f) ≤ 1 := by
  classical
  obtain ⟨S, hS⟩ := hfgM
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 K))
    (Finset.univ.biUnion fun i : Fin ρ => S.image fun s => φ i s)
  refine ⟨algebraMap (𝓞 K) K b, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero b.2)
  · intro i f hf
    rw [← hS] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy⟩ := hb (φ i x) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hx⟩)
      rw [LinearMap.smul_apply, smul_eq_mul, ← Algebra.smul_def, ← hy]
      exact la.valuation_le_one y
    | zero => rw [map_zero, map_zero]; exact zero_le_one
    | add x y _ _ hx hy => rw [map_add]; exact (Valuation.map_add_le _ hx hy)
    | smul o x _ hx =>
      rw [← IsScalarTower.algebraMap_smul K o x, map_smul, smul_eq_mul, map_mul]
      exact mul_le_one' (la.valuation_le_one o) hx
end Formalism.MainNotions.Gaps.SizeBoundsAlt
