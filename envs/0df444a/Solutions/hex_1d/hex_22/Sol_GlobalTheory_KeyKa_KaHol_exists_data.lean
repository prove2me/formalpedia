-- Prove2me | solution 1 for GlobalTheory.KeyKa.KaHol.exists_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:43:44.295782+00:00
-- url     : https://prove2.me/submissions/9ae492ed-e3e4-48cf-9bac-558fbd194e44

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_9d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLevBasisReal
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableOnCoordOfLinearIndependent
import Definitions.hex_2b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimpleZerosMoveHolomorphically
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnifValueJacZeros
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KaFormHomogeneous
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_d9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevelStatement
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicThetaOfLevelBasisStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZerosStatement
import Definitions.hex_9d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSquareDeterminantComparisonIsAlgClosedStatement
import Definitions.hex_99.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulInvariantLocallyHolomorphicPeriodMatrix
import Theorems.hex_1e.hex_b1.Thm_GlobalTheory_KeyKa_KaHol_IsLevel_mul
import Theorems.hex_4e.hex_9e.Thm_GlobalTheory_KeyKa_KaHol_sub_step
import Theorems.hex_46.hex_a1.Thm_GlobalTheory_KeyKa_KaHol_LevB_linearIndependent
import Theorems.hex_6c.hex_7a.Thm_GlobalTheory_KeyKa_KaHol_isCx_an
import Theorems.hex_7b.hex_82.Thm_GlobalTheory_KeyKa_KaHol_differentiableOn_kosD
import Theorems.hex_c8.hex_aa.Thm_GlobalTheory_KeyKa_KaHol_holFam_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_0f.Thm_GlobalTheory_KeyKa_LevelBasis_exists_levBasis
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_26.hex_43.Thm_GlobalTheory_T_exists_holomorphic_theta_of_level_basis
import Theorems.hex_28.hex_8d.Thm_GlobalTheory_TorsionUnique_HasDeg_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f4.hex_13.Thm_GlobalTheory_differentiableOn_coord_of_linearIndependent
import Theorems.hex_3b.hex_f0.Thm_GlobalTheory_isOpen_phDom
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KaHol
variable {g : ℕ}
namespace GlobalTheory.KeyKa.KaHol
theorem _root_.solution (laws : Out.Laws) (hT : ThetaUnifAV) {n l d : ℕ} {a b : Fin g → ℂ} (hab : charHalf g a b)
    (hl : g * n < l) (al : ℕ → Matrix (Fin 4) (Fin 4) ℤ)
    (hal : ∀ m, (al m).transpose * al m = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    {F : Fin g → (Fin g → Fin g → ℂ) → (Fin g → ℂ) → ℂ} (hF : ∀ i, HolFam (Key.phDom g) (F i))
    (hL : ∀ i, ∀ p ∈ Key.phDom g, IsLevel (per p) a b n (F i p))
    {W : Set (Fin g → Fin g → ℂ)} (hW : W ⊆ Key.phDom g)
    {z : (Fin g → Fin g → ℂ) → Fin d → Fin g → ℂ} (hz : DifferentiableOn ℂ z W)
    (hz0 : ∀ p ∈ W, ∀ e i, F i p (z p e) = 0) :
    ∃ (Th : ∀ j, Fin ((l - j * n) ^ g) → (Fin g → Fin g → ℂ) → (Fin g → ℂ) → ℂ)
      (m : (Fin g → Fin g → ℂ) → Fin g → ∀ j j', Matrix (Fin ((l - j * n) ^ g)) (Fin ((l - j' * n) ^ g)) ℂ)
      (lam : ℕ → (Fin g → Fin g → ℂ) → ℂ),
      (∀ p ∈ Key.phDom g, ∀ j ≤ g, LevB (per p) a b (l - j * n) (fun k => Th j k p)) ∧
      (∀ p ∈ Key.phDom g, AnMul (N := fun j => (l - j * n) ^ g) (fun i => F i p) (fun j k => Th j k p) (m p)) ∧
      (∀ j ≤ g, DifferentiableOn ℂ (lam j) (Key.phDom g)) ∧
      (∀ p ∈ Key.phDom g, ∀ (x : KeyIn ℂ) (h : x.P.g = g) (u : HolUnif x.P.A x.P.L g), Wit x h u (per p) a b →
        ∀ j ≤ g, ∀ (bs : Fin ((l - j * n) ^ x.P.g) → RR x (l - j * n)) (la : ℂˣ),
          (∀ k, FnPw x u (bs k) (Th j (k.cast (by rw [h])) p)) → IsSquareDeterminantComparison x (l - j * n) (al (l - j * n)) bs la →
          (la : ℂ) = lam j p) ∧
      (∀ r c, DifferentiableOn ℂ (fun p => kosD (N := fun j => (l - j * n) ^ g) (m p)
        (evAn (N := fun j => (l - j * n) ^ g) (fun j k => Th j k p) (z p)) r c) W) ∧
      ∀ p ∈ W, IsCx kdeg (kosD (N := fun j => (l - j * n) ^ g) (m p)
        (evAn (N := fun j => (l - j * n) ^ g) (fun j k => Th j k p) (z p))) := by
  have hpos : ∀ j ≤ g, 1 ≤ l - j * n := fun j hj => by
    have : j * n ≤ g * n := Nat.mul_le_mul_right _ hj
    omega
  have h1 : ∀ j, ∃ Th : Fin ((l - j * n) ^ g) → (Fin g → Fin g → ℂ) → (Fin g → ℂ) → ℂ,
      j ≤ g → LevBasis a b (l - j * n) Th := fun j => by
    by_cases hj : j ≤ g
    · obtain ⟨Th, h⟩ := LevelBasis.exists_levBasis g a b _ hab (hpos j hj)
      exact ⟨Th, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose Th hTh using h1
  have hB : ∀ p ∈ Key.phDom g, ∀ j ≤ g, LevB (per p) a b (l - j * n) (fun k => Th j k p) :=
    fun p hp j hj => (hTh j hj).2 p hp
  have h2 : ∀ p i j (k : Fin ((l - (j + 1) * n) ^ g)), ∃ c : Fin ((l - j * n) ^ g) → ℂ,
      p ∈ Key.phDom g → j < g → ∀ y, F i p y * Th (j + 1) k p y = ∑ k', c k' * Th j k' p y := fun p i j k => by
    by_cases hp : p ∈ Key.phDom g ∧ j < g
    · obtain ⟨c, hc, -⟩ := (hB p hp.1 j hp.2.le).2 _
        (IsLevel.mul (hL i p hp.1) ((hB p hp.1 (j + 1) hp.2).1 k) (sub_step hl hp.2))
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hp⟩
  choose c hc using h2
  have h3 : ∀ j, ∃ lam : (Fin g → Fin g → ℂ) → ℂ, j ≤ g → DifferentiableOn ℂ lam (Key.phDom g) ∧
      ∀ p ∈ Key.phDom g, ∀ (x : KeyIn ℂ) (h : x.P.g = g) (u : HolUnif x.P.A x.P.L g)
        (bs : Fin ((l - j * n) ^ x.P.g) → RR x (l - j * n)) (la : ℂˣ), Wit x h u (per p) a b →
        (∀ k, FnPw x u (bs k) (Th j (k.cast (by rw [h])) p)) → IsSquareDeterminantComparison x (l - j * n) (al (l - j * n)) bs la →
        (la : ℂ) = lam p := fun j => by
    by_cases hj : j ≤ g
    · obtain ⟨lam, h⟩ := GlobalTheory.T.exists_holomorphic_theta_of_level_basis laws hT g _ a b _ (Th j) hab (hpos j hj) (hal _) (hTh j hj)
      exact ⟨lam, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose lam hlam using h3
  let m : (Fin g → Fin g → ℂ) → Fin g → ∀ j j', Matrix (Fin ((l - j * n) ^ g)) (Fin ((l - j' * n) ^ g)) ℂ :=
    fun p i j j' => if h : j' = j + 1 then Matrix.of fun k' k => c p i j (h ▸ k) k' else 0
  have hmc : ∀ p i j k' k, m p i j (j + 1) k' k = c p i j k k' := fun p i j k' k => by
    simp only [m, dif_pos, Matrix.of_apply]
  have hm : ∀ p ∈ Key.phDom g,
      AnMul (N := fun j => (l - j * n) ^ g) (fun i => F i p) (fun j k => Th j k p) (m p) := by
    intro p hp i j hj k y
    simp only [hmc]
    exact hc p i j k hp hj y
  refine ⟨Th, m, lam, hB, hm, fun j hj => (hlam j hj).1,
    fun p hp x h u hx j hj bs la => (hlam j hj).2 p hp x h u bs la hx, ?_,
    fun p hp => isCx_an (N := fun j => (l - j * n) ^ g) (hB p (hW hp)) (hm p (hW hp)) (hz0 p hp)⟩
  refine differentiableOn_kosD (N := fun j => (l - j * n) ^ g) m _ (fun i j hj k' k => ?_) fun e k => ?_
  · simp only [hmc]
    refine (differentiableOn_coord_of_linearIndependent _ _ _ (Key.phDom g) (Th j)
      (fun p y => F i p y * Th (j + 1) k p y) (fun p => c p i j k) (GlobalTheory.isOpen_phDom g)
      (fun k y => holFam_comp ((hTh j hj.le).1 k) subset_rfl (differentiableOn_const y))
      (fun y => (holFam_comp (hF i) subset_rfl (differentiableOn_const y)).mul
        (holFam_comp ((hTh (j + 1) hj).1 k) subset_rfl (differentiableOn_const y)))
      (fun p hp => (hB p hp j hj.le).linearIndependent) (fun p hp => hc p i j k hp hj) k').mono hW
  · exact holFam_comp ((hTh 0 (Nat.zero_le _)).1 k) hW (differentiableOn_pi.1 hz e)
end GlobalTheory.KeyKa.KaHol
