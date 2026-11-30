-- Prove2me | Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
-- name    : GroundTheory_AutomorphicForms_RealIwasawaIntegration
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:35:24.119034+00:00
-- url     : https://prove2.me/theorems/3124f201-fee3-5f58-91bb-c2120ee64632
-- title:
--   Real Iwasawa Integration
-- statement:
--   Definitions and structural lemmas for Real Iwasawa Integration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_48.hex_65.Thm_GroundTheory_Automorphic_continuous_iwasawaDelta_diagPos
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one


set_option autoImplicit false
namespace GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
section Unimodular
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
end Unimodular
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
section Abelian
theorem diagPos_mul_comm (a b : diagPosSubgroup n 𝕜) : a * b = b * a := by
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul]
  rw [eq_diagonal_of_mem_diagPos a.2, eq_diagonal_of_mem_diagPos b.2, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 1
  funext i
  ring
variable [MeasurableSpace (GL n 𝕜)] [BorelSpace (GL n 𝕜)]
instance isMulRightInvariant_diagPos (μ : Measure (diagPosSubgroup n 𝕜)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant :=
  ⟨fun g => by
    have e : (fun x : diagPosSubgroup n 𝕜 => x * g) = (fun x => g * x) :=
      funext fun x => diagPos_mul_comm x g
    rw [e, map_mul_left_eq_self]⟩
instance isFiniteMeasureOnCompacts_withDensity_iwasawaDelta (μ : Measure (diagPosSubgroup n 𝕜))
    [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (μ.withDensity fun a => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)) :=
  ⟨fun K hK => by
    rw [withDensity_apply _ hK.measurableSet]
    exact setLIntegral_lt_top_of_isCompact hK.measure_lt_top.ne hK continuous_iwasawaDelta_diagPos⟩
end Abelian
section Borel
variable [WellFoundedLT n] [LocallyFiniteOrderBot n] [MeasurableSpace (GL n 𝕜)]
  [BorelSpace (GL n 𝕜)]
end Borel
section KAN
instance secondCountableTopology_matrix_rclike : SecondCountableTopology (Matrix n n 𝕜) :=
  inferInstanceAs (SecondCountableTopology (n → n → 𝕜))
instance locallyCompactSpace_matrix_rclike : LocallyCompactSpace (Matrix n n 𝕜) :=
  inferInstanceAs (LocallyCompactSpace (n → n → 𝕜))
instance secondCountableTopology_unitaryGroup : SecondCountableTopology (unitaryGroup n 𝕜) :=
  TopologicalSpace.Subtype.secondCountableTopology _
variable [WellFoundedLT n] [LocallyFiniteOrderBot n] [MeasurableSpace (GL n 𝕜)]
  [BorelSpace (GL n 𝕜)]
end KAN
section Real
variable [WellFoundedLT n] [LocallyFiniteOrderBot n]
end Real
section Complex
variable [WellFoundedLT n] [LocallyFiniteOrderBot n]
end Complex
end GroundTheory.Automorphic


