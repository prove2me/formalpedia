-- Prove2me | solution 1 for GlobalTheory.KeyKa.KoszulGenExact.exact_of_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:09:36.801282+00:00
-- url     : https://prove2.me/submissions/90102d0b-c296-486e-80eb-360a4bdc6080

import Mathlib
import Definitions.hex_eb.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyDataBaseChangeSectionsMatricesStatement
import Definitions.hex_be.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TransversalZerosOfJacobianNeZeroDomainStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZerosStatement
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_54.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosDExactGeneric
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KoszulGenExact
namespace GlobalTheory.KeyKa.KoszulGenExact
theorem _root_.solution {K Ix : Type} [CommRing K] [Fintype Ix] [DecidableEq Ix] (D D' h : Matrix Ix Ix K)
    (σ : Ix → Kˣ) (h1 : D' * h + h * D' = 1) (h2 : ∀ p q, D p q = σ p * D' p q)
    (h3 : ∀ p q, D' p q * ((σ q)⁻¹ : Kˣ) = D' p q) (v : Ix → K) (hv : D.mulVec v = 0) :
    ∃ w, D.mulVec w = v := by
  have key : ∀ (x : Ix → K) (p : Ix), D.mulVec x p = (σ p : K) * D'.mulVec x p := by
    intro x p
    simp only [Matrix.mulVec, dotProduct, h2, Finset.mul_sum, _root_.mul_assoc]
  have hD'v : D'.mulVec v = 0 := by
    funext p
    have hp := congrFun hv p
    rw [key] at hp
    exact (Units.mul_right_eq_zero (σ p)).mp hp
  have hcol : ∀ x : Ix → K, D'.mulVec (fun q => ((σ q)⁻¹ : Kˣ) * x q) = D'.mulVec x := by
    intro x
    funext p
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← _root_.mul_assoc, h3]
  have hu : D'.mulVec (fun q => ((σ q)⁻¹ : Kˣ) * v q) = 0 := by
    rw [hcol]
    exact hD'v
  have hback : D'.mulVec (h.mulVec (fun q => ((σ q)⁻¹ : Kˣ) * v q)) = fun q => ((σ q)⁻¹ : Kˣ) * v q := by
    have e := congrArg (fun M => M.mulVec (fun q => ((σ q)⁻¹ : Kˣ) * v q)) h1
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero, add_zero,
      Matrix.one_mulVec] at e
    exact e
  refine ⟨h.mulVec (fun q => ((σ q)⁻¹ : Kˣ) * v q), ?_⟩
  funext p
  rw [key, hback]
  exact Units.mul_inv_cancel_left (σ p) (v p)
end GlobalTheory.KeyKa.KoszulGenExact
