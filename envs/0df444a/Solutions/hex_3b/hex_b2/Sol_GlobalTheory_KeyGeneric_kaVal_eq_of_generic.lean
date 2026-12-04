-- Prove2me | solution 1 for GlobalTheory.KeyGeneric.kaVal_eq_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:59:39.113598+00:00
-- url     : https://prove2.me/submissions/63d8afa8-e8c2-4d88-a2ae-3466fcb01259

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversally
import Definitions.hex_35.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LinearMapCompEqOnSmulOfEq
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Definitions.hex_1e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAlgClosedTransversal
import Definitions.hex_b5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantEqOfIndependentGenericTuples
import Theorems.hex_2d.hex_10.Thm_GlobalTheory_KeyGeneric_degProd_ne_zero
import Theorems.hex_86.hex_d2.Thm_GlobalTheory_KeyGeneric_finZ_of_generic
import Theorems.hex_41.hex_33.Thm_GlobalTheory_KeyGeneric_finZ_line
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_DiscrJacGlobal_main
import Theorems.hex_da.hex_b4.Thm_GlobalTheory_DiscrJacobian_der_tmul
import Theorems.hex_db.hex_2e.Thm_GlobalTheory_DiscrJacobian_mu_tmul
import Theorems.hex_6a.hex_94.Thm_GlobalTheory_DiscrJacobian_pairing_tmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_5a.hex_92.Thm_GlobalTheory_KeyKa_GenericZeros_exists_etZ_of_algebraicIndependent
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_KeyKa_exists_kaVal_of_isAlgClosed
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_37.hex_9d.Thm_GlobalTheory_KeyLine_kaVal_eq_of_line
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_8a.hex_08.Thm_GlobalTheory_KosResidueExact_main
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.DiscrJacobian.der_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.mu_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.pairing_tmul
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
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyGeneric
namespace GlobalTheory.KeyGeneric
theorem _root_.solution : Out.Laws → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [IsAlgClosed K] [Algebra k K] (x : KeyIn k) (x' : KeyIn K) φ w (n l l' : ℕ) (al : ℕ → Matrix (Fin 4) (Fin 4) ℤ) (b : Fin (n ^ x.P.g) → RR x n) (b' : Fin (n ^ x.P.g) → RR x' n) (T T' : Fin x'.P.g × Fin (n ^ x.P.g) → K) (s s' : Fin x'.P.g → RR x' n) (κ κ' : Kˣ), admitted x.P.g n l l' al → KeyVia x' x (algebraMap k K) φ w → IsBasis x b → (∀ j, SecVia x' x φ w (b' j) (b j)) → AlgebraicIndependent k (Sum.elim T T') → (∀ i, Coords x' b' (fun j => T (i, j)) (s i).f) → (∀ i, Coords x' b' (fun j => T' (i, j)) (s' i).f) → KaVal x' n l l' al s κ → KaVal x' n l l' al s' κ' → κ = κ' := by
  intro hL k K _ _ _ _ _ x x' φ w n l l' al b b' T T' s s' κ κ' hA h hb hb' hT hs hs' hκ hκ'
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hg : x'.P.g = x.P.g := h.2.1
  have hA' : admitted x'.P.g n l l' al := by rw [hg]; exact hA
  have hn : 4 ≤ n := hA.1
  let sl : Finset (Fin x'.P.g) → Fin x'.P.g × Fin (n ^ x.P.g) →
      (Fin x'.P.g × Fin (n ^ x.P.g)) ⊕ (Fin x'.P.g × Fin (n ^ x.P.g)) :=
    fun S p => if p.1 ∈ S then Sum.inr p else Sum.inl p
  have hsl : ∀ S p, Sum.elim id id (sl S p) = p := fun S p => by
    by_cases hp : p.1 ∈ S <;> simp [sl, hp]
  have hco : ∀ S i, Coords x' b' (fun j => Sum.elim T T' (sl S (i, j))) (S.piecewise s' s i).f := fun S i => by
    by_cases hp : i ∈ S
    · simpa [sl, hp] using hs' i
    · simpa [sl, hp] using hs i
  have main : ∀ (S : Finset (Fin x'.P.g)) (ρ : Kˣ), KaVal x' n l l' al (S.piecewise s' s) ρ → κ = ρ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro ρ hρ
      rw [Finset.piecewise_empty] at hρ
      refine GlobalTheory.KeyLine.kaVal_eq_of_line hL K x' n l l' al s s κ ρ hA' (fun t σ hσ => ?_) hκ hρ
      refine finZ_of_generic hL rfl hn h hb hb' (T := T) (hT.comp Sum.inl Sum.inl_injective) fun i c => ?_
      refine (hσ i c).trans (Eq.trans ?_ (hs i c))
      rw [← add_mul, ← map_add, sub_add_cancel, map_one, _root_.one_mul]
    | insert i₀ S hi ih =>
      intro ρ hρ
      have hinj : Function.Injective (sl S) := Function.LeftInverse.injective (hsl S)
      obtain ⟨d, z, ch, H⟩ := GlobalTheory.KeyKa.GenericZeros.exists_etZ_of_algebraicIndependent hL k K x x' φ w n b b' (Sum.elim T T' ∘ sl S) _ hn h hb hb'
        (hT.comp _ hinj) (hco S)
      obtain ⟨ν, hν⟩ := GlobalTheory.KeyKa.exists_kaVal_of_isAlgClosed hL K x' n l l' al d _ z ch hA' (Nat.cast_ne_zero.2 (degProd_ne_zero hA')) H
      refine (ih ν hν).trans (GlobalTheory.KeyLine.kaVal_eq_of_line hL K x' n l l' al _ _ ν ρ hA' (fun t σ hσ => ?_) hν hρ)
      have hinj' : Function.Injective (Sum.elim (fun j => Sum.inr (i₀, j)) (sl S)) := by
        refine Function.Injective.sumElim (fun j j' e => by simpa using e) hinj fun j p e => ?_
        have e' : (i₀, j) = p := (congrArg (Sum.elim id id) e).trans (hsl S p)
        subst e'
        simp [sl, hi] at e
      have hT' : AlgebraicIndependent k (Sum.elim (fun j => T' (i₀, j)) (Sum.elim T T' ∘ sl S)) := by
        have := hT.comp _ hinj'
        rwa [Sum.comp_elim] at this
      refine finZ_line hL hn h hb hb' hT' (hco S) (hs' i₀) i₀ t (fun i hi' => funext fun c => (hσ i c).trans ?_)
        fun c => ?_
      · rw [Finset.piecewise_insert_of_ne _ _ _ hi', ← add_mul, ← map_add, sub_add_cancel, map_one, _root_.one_mul]
      · have := hσ i₀ c
        rwa [Finset.piecewise_insert_self] at this
  exact main Finset.univ κ' (by rwa [Finset.piecewise_univ])
end GlobalTheory.KeyGeneric
