-- Prove2me | solution 1 for GlobalTheory.RealMult.Obj.isRapoport_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:34:29.466231+00:00
-- url     : https://prove2.me/submissions/7a59cc58-d176-4d5f-a0bb-0ee6f30028c7

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullback
import Definitions.hex_37.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSquareDiagonalSectionsGeneratedStatement
import Definitions.hex_30.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSquareActionBundleIsoStatement
import Definitions.hex_0d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSquareDiagonalRelAmpleStatement
import Definitions.hex_92.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSquareActionSectionsGeneratedStatement
import Definitions.hex_c1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullByCompStatement
import Definitions.hex_8d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullByFactorThroughStatement
import Definitions.hex_de.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructurePullbackExistsStatement
import Definitions.hex_81.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraFiniteProjectiveRankStatement
import Definitions.hex_9a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraBaseChangeIsoStatement
import Definitions.hex_85.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueBaseChangeVolumeFormStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopExteriorDualInvertibleStatement
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeModuleTensorActionStatement
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleActionOfFieldFibresStatement
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_RealMult_Obj_exists_isPullBy
import Theorems.hex_4c.hex_aa.Thm_GlobalTheory_RealMult_Obj_exists_lieEquiv
import Theorems.hex_33.hex_27.Thm_GlobalTheory_RealMult_Obj_IsPullBy_isRapoport
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_0b.hex_38.Thm_GlobalTheory_T_lie_algebra_finite_projective_rank
import Theorems.hex_8d.hex_27.Thm_GlobalTheory_T_module_action_of_field_fibres
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.Obj
open GlobalTheory.CechPic
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}
variable {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.RealMult.Obj
theorem _root_.solution (X : Obj F 𝔠 (Sp R)) : X.IsRapoport ↔ X.rapLocus = Set.univ := by
  constructor
  · intro hX
    refine Set.eq_univ_of_forall fun s K _ t _ Y φ hY ↦ ?_
    obtain ⟨σ, rfl⟩ : ∃ σ : R →+* K, spMap σ = t := ⟨(Spec.preimage t).hom, Spec.map_preimage t⟩
    exact hY.isRapoport σ hX
  · intro hX
    obtain ⟨hfin, hproj, -⟩ := GlobalTheory.T.lie_algebra_finite_projective_rank X
    refine GlobalTheory.T.module_action_of_field_fibres R (𝓞 F) X.Lie fun K _ _ ↦ ?_
    obtain ⟨Y, φ, hY⟩ := exists_isPullBy X (spMap (algebraMap R K))
    obtain ⟨x⟩ : Nonempty (Sp K) := inferInstance
    have hYr : Y.IsRapoport := (hX ▸ Set.mem_univ (spMap (algebraMap R K) x) : _ ∈ X.rapLocus) K _ ⟨x, rfl⟩ Y φ hY
    obtain ⟨e, -, he⟩ := exists_lieEquiv (R' := K) hY
    exact ⟨Y.Lie, _, _, _, _, e, he, hYr⟩
end GlobalTheory.RealMult.Obj
