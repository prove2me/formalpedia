-- Prove2me | solution 1 for GlobalTheory.Mean4.exists_limit_functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:40:40.263926+00:00
-- url     : https://prove2.me/submissions/5a642c87-9a0b-4e33-bdd2-00d2896348a9

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormOfFunctional
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormPowEqSumMonomial
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfEvalEqZeroOnOpen
import Definitions.hex_42.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyExistsOfCauchy
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c3.hex_68.Thm_GlobalTheory_FlagPoly_coeff_eq_of_polarisation
import Theorems.hex_37.hex_72.Thm_GlobalTheory_FlagPoly_exists_form_of_functional
import Theorems.hex_a8.hex_de.Thm_GlobalTheory_exists_poly_limit_of_tendsto_on_open
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (d : ℕ)
    (G : ℝ → (Pol ι N →ₗ[ℝ] ℝ))
    (hG : ∀ R (P : Pol ι N) (e : ℕ), e ≠ d → P.IsHomogeneous e → G R P = 0)
    (U : Set (ι × Fin N → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ x ∈ U, ∃ L, Tendsto (fun R => G R (linRoot (fun τ i => x (τ, i)) ^ d)) atTop (𝓝 L)) :
    ∃ Φ : Pol ι N →ₗ[ℝ] ℝ, ∀ F, Tendsto (fun R => G R F) atTop (𝓝 (Φ F)) := by
  choose P hP hev using fun R => exists_form_of_functional ι N d (G R)
  obtain ⟨Q, -, hQ, -⟩ := GlobalTheory.exists_poly_limit_of_tendsto_on_open (ι × Fin N) d P U hU hne
    (fun R => (hP R).totalDegree_le) (fun x hx => by
      obtain ⟨L, hL⟩ := hl x hx
      exact ⟨L, hL.congr fun R => (hev R _).symm⟩)
  have hm : ∀ m : (ι × Fin N) →₀ ℕ, ∃ L, Tendsto (fun R => G R (monomial m 1)) atTop (𝓝 L) := by
    intro m
    by_cases hd : m.degree = d
    · have hc : ((-1 : ℝ) ^ d * (Nat.multinomial Finset.univ m : ℝ)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.multinomial_pos _ _).ne')
      refine ⟨_, ((hQ m).div_const ((-1 : ℝ) ^ d * (Nat.multinomial Finset.univ m : ℝ))).congr fun R => ?_⟩
      rw [(coeff_eq_of_polarisation ι N d (G R) (P R) (hev R) m hd).1, mul_div_cancel_left₀ _ hc]
    · exact ⟨0, tendsto_const_nhds.congr fun R => (hG R _ _ hd (isHomogeneous_monomial _ rfl)).symm⟩
  choose L hL using hm
  refine ⟨(basisMonomials (ι × Fin N) ℝ).constr ℝ L, fun F => ?_⟩
  induction F using MvPolynomial.induction_on' with
  | monomial m a =>
    have h1 : (monomial m a : Pol ι N) = a • monomial m 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
    have h2 : (basisMonomials (ι × Fin N) ℝ).constr ℝ L (monomial m 1) = L m := by
      simpa using (basisMonomials (ι × Fin N) ℝ).constr_basis ℝ L m
    simp only [h1, map_smul, smul_eq_mul, h2]
    exact (hL m).const_mul a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
end GlobalTheory.Mean4
