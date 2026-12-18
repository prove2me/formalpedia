-- Prove2me | solution 1 for GlobalTheory.StalkDim.trdeg_residueField_eq_trdeg_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T23:21:31.220002+00:00
-- url     : https://prove2.me/submissions/85e49359-a2c1-4e22-bfe2-851dd649c263

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_c4.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_KapTrdegPf
import Definitions.hex_69.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIsOpenImmersionIsStandardSmoothOfRelativeD
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RingKrullDimQuotientAddOneOfMemMinimalPrimesSup
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_3d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegResidueFieldOfIsOpenImmersion
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.StalkDim
namespace GlobalTheory.StalkDim
theorem _root_.solution (K A : Type) [Field K] [CommRing A] [Algebra K A] (p : Ideal A)
    [p.IsPrime] : Algebra.trdeg K p.ResidueField = Algebra.trdeg K (A ⧸ p) := by
  have : FaithfulSMul K (A ⧸ p) := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : FaithfulSMul (A ⧸ p) p.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsFractionRing.injective (A ⧸ p) p.ResidueField)
  have : Algebra.IsAlgebraic (A ⧸ p) p.ResidueField :=
    IsLocalization.isAlgebraic p.ResidueField (nonZeroDivisors (A ⧸ p))
  rw [← trdeg_add_eq K (A ⧸ p) (A := p.ResidueField), trdeg_eq_zero (R := A ⧸ p) (A := p.ResidueField),
    add_zero]
end GlobalTheory.StalkDim
