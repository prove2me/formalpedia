-- Prove2me | solution 1 for Formalism.L2.ll0Conj_of_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:55.771165+00:00
-- url     : https://prove2.me/submissions/4a54a75e-2d1b-42b3-937b-ae85bc10780f

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.TwC Polynomial
open scoped TensorProduct NNReal
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution (D : D7) (h : Normal ℚ D.LL0) : ConjPreservesLL0 D := by
  intro x
  let σ : D.what₂.LL →ₐ[ℚ] D.what₂.LL := (starRingEnd D.what₂.LL).toRatAlgHom
  have hmap : D.LL0.map σ = D.LL0 := (IntermediateField.normal_iff_forall_map_eq.1 h) σ
  have hx : σ (x : D.what₂.LL) ∈ D.LL0 := by
    have h1 : σ (x : D.what₂.LL) ∈ D.LL0.map σ := ⟨x, x.2, rfl⟩
    rwa [hmap] at h1
  exact ⟨⟨σ x, hx⟩, rfl⟩
end Formalism.L2
