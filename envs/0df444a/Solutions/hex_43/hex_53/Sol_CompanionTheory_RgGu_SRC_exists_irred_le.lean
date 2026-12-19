-- Prove2me | solution 1 for CompanionTheory.RgGu.SRC.exists_irred_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:29:45.054124+00:00
-- url     : https://prove2.me/submissions/77c81398-d386-40b3-a2be-ebdc83194823

import Mathlib
import Definitions.hex_cf.hex_75.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegTwo
import Definitions.hex_a1.hex_23.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_HasFiniteLengthJacSub
import Definitions.hex_02.hex_35.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_IrreducibleSegments_IsIrreduciblePiTensorSegTerm
import Definitions.hex_2a.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SocleOfMultiplicityOne
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrrRepInjectiveStatement
import Definitions.hex_68.hex_a8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspStdSubGeneric
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_59.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusReciprocityNonzero
import Definitions.hex_30.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcatApplyEquiv
import Definitions.hex_2d.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetTwoFactorSplit
import Definitions.hex_a4.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcatenatedJacquetMultiplicityFactorization
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_04.hex_a9.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SrEasy
import Theorems.hex_a1.hex_d0.Thm_CompanionTheory_RgGu_SRC_SrEasy_isSmooth_prod
import Theorems.hex_25.hex_82.Thm_CompanionTheory_RgGu_SRC_SrEasy_hasFiniteLength_prod
import Theorems.hex_38.hex_b3.Thm_CompanionTheory_RgGu_SRC_SrEasy_isSmooth_sub
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_77.hex_39.Thm_GlobalTheory_ClassFin_isIrreducible_toRepresentation_of_isAtom
import Theorems.hex_61.hex_06.Thm_GlobalTheory_CompanionTheory_JacExp_isSmooth_sub
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_0b.hex_88.Thm_GlobalTheory_T_exists_injective_irreducible_subrepresentation
import Theorems.hex_46.hex_bd.Thm_GlobalTheory_isIrreducible_toRepresentation_of_isAtom
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_c0.hex_9a.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.SegmentRepModel
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.SRC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open SrEasy
set_option synthInstance.maxHeartbeats 400000
namespace CompanionTheory.RgGu.SRC
theorem _root_.solution {d l : ℕ} (hd : 0 < d) (hl : 0 < l) (σ : IrrRep (GL (Fin d) k))
    (hσ : IsCuspidal σ.ρ) (T : Subrepresentation (multiProd (consecBlocks l d) (segTerm σ.ρ l)))
    (hT : T.toSubmodule ≠ ⊥) :
    ∃ S' : Subrepresentation (multiProd (consecBlocks l d) (segTerm σ.ρ l)),
      S'.toRepresentation.IsIrreducible ∧ S'.toSubmodule ≤ T.toSubmodule := by
  let ι : T.toRepresentation.IntertwiningMap (multiProd (consecBlocks l d) (segTerm σ.ρ l)) :=
    ⟨T.toSubmodule.subtype, fun _ => rfl⟩
  have hnt : Nontrivial T.toSubmodule := Submodule.nontrivial_iff_ne_bot.2 hT
  obtain ⟨S, f, hf⟩ := GlobalTheory.T.exists_injective_irreducible_subrepresentation k _ _ _ T.toRepresentation (multiProd (consecBlocks l d) (segTerm σ.ρ l))
    (isSmooth_sub (isSmooth_prod σ) T) hnt (IsSubquotient.of_injective ι Subtype.val_injective)
    (hasFiniteLength_prod σ)
  let g : S.ρ.IntertwiningMap (multiProd (consecBlocks l d) (segTerm σ.ρ l)) := ι.comp f
  have hg : Function.Injective g := Subtype.val_injective.comp hf
  have hat : IsAtom g.range := isAtom_range S.irr g hg
  refine ⟨g.range, GlobalTheory.ClassFin.isIrreducible_toRepresentation_of_isAtom _ hat, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (f x).2
end CompanionTheory.RgGu.SRC
