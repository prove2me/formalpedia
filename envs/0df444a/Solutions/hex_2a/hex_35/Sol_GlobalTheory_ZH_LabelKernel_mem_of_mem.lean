-- Prove2me | solution 1 for GlobalTheory.ZH.LabelKernel.mem_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:31:54.738591+00:00
-- url     : https://prove2.me/submissions/fd863883-6460-4d6d-b48d-97ba2149285b

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FurtherLawsOfLaws
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_3e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointQkStatement
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUOfIntegralTorsionPoint
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_79.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LabelMapKernelEqIntegralTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LabelKernel
open GlobalTheory.TorsionIntegral
variable {V F : Type} [CommRing V] [IsDomain V] [Field F] {f : V →+* F} (hf : Function.Injective f)
  {φ : Sp F ⟶ Sp V} (hφ : φ = spMap f) (z : Sp F)
include hf hφ
omit [IsDomain V]
namespace GlobalTheory.ZH.LabelKernel
theorem _root_.solution (U : (Sp V).Opens) (y : Sp V) (hy : y ∈ U) : φ z ∈ U := by
  subst hφ
  refine Specializes.mem_open ((PrimeSpectrum.le_iff_specializes _ _).1 fun a ha => ?_) U.isOpen hy
  have ha' : f a ∈ z.asIdeal := ha
  rw [Subsingleton.elim (α := PrimeSpectrum F) z ⊥, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot,
    map_eq_zero_iff _ hf] at ha'
  exact ha' ▸ zero_mem _
end GlobalTheory.ZH.LabelKernel
