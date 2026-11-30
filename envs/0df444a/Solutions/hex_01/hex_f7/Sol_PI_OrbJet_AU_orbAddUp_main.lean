-- Prove2me | solution 1 for PI.OrbJet.AU.orbAddUp_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:22:59.054704+00:00
-- url     : https://prove2.me/submissions/900e8214-327e-41a4-9431-9329fed0402b

import Definitions.hex_6a.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_UnivEqBiUnion
import Definitions.hex_c7.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ConstantCoeffZeroOfBoundGeneral
import Theorems.hex_0d.hex_ac.Thm_PI_OrbJet_AU_applyAt0_congr
import Theorems.hex_d8.hex_6c.Thm_PI_OrbJet_AU_applyAt0_sum_left
import Theorems.hex_a1.hex_a7.Thm_PI_OrbJet_AU_norm_coeff_monomial_one
import Theorems.hex_de.hex_93.Thm_PI_OrbJet_AU_constantCoeff_zero_of_bound_general
import Theorems.hex_ee.hex_dc.Thm_PI_OrbJet_AU_subst_Pm
import Theorems.hex_ee.hex_57.Thm_PI_OrbJet_AU_isTri_jet
import Theorems.hex_a3.hex_6b.Thm_PI_OrbJet_AU_isTri_log
import Theorems.hex_4f.hex_bb.Thm_PI_OrbJet_AU_kval_prod
import Theorems.hex_32.hex_05.Thm_PI_OrbShared_Tri_IsTri_constantCoeff
import Theorems.hex_cf.hex_45.Thm_PI_OrbShared_Tri_IsTri_hasSubst
import Theorems.hex_01.hex_0a.Thm_PI_OrbShared_Tri_subst_sol
import Theorems.hex_8b.hex_a9.Thm_PI_OrbShared_Tri_vanish_of_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries PI.OrbJet PI.OrbJet.OrbW PI.OrbShared PI.OrbJet.OJ
variable (D : D7) (p : ℕ) [Fact p.Prime]
namespace PI.OrbJet.AU
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (E : PI.OrbJet.Ent D), PI.OrbJet.OrbitsAddLowerBound E := by
  intro D E p _ h u i hi R hR ep sg be hbe β hβ Th hTh
  obtain ⟨hep, _, hB⟩ := hbe
  have hcc : ∀ r ∈ R, constantCoeff (be r) = 0 := fun r hr => constantCoeff_zero_of_bound_general p (nP D p) (be r) (hB r hr).2.2.1
  have hep0 : ep ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hep
    exact zero_ne_one hep
  obtain ⟨U, hU, hEq⟩ := hTh
  have hTG := isTri_log D p (β := Fin (D.R.N i) × Fin (D.R.N (i + 1))) ep
  have hFk : ∀ r ∈ R, ∀ k, KvalGe (D.R.N i) (D.R.N (i + 1)) p (fun s => E.nu u i (orbMap D p r s))
      (Fk D p (D.R.N i) (D.R.N (i + 1)) ep (sg r) (be r) k) (β r) := by
    intro r hr k
    apply hβ r hr
    refine ⟨monomial k 1, fun m => norm_coeff_monomial_one k m, ?_⟩
    · exact Tri.subst_sol hep0 (isTri_jet p (nP D p) ep) _
  have hPk : ∀ m, KvalGe (D.R.N i) (D.R.N (i + 1)) p (E.nu u i) (Pm D p _ _ ep R sg be m) (∑ r ∈ R, β r) :=
    fun m => kval_prod D p hR _ _ β (fun r hr => hFk r hr _)
  intro I mx
  set G := Gxz (D.R.N i) (D.R.N (i + 1)) (E.nu u i) I with hGdef
  set n := G.support.sup (fun μ => (Finsupp.sumFinsuppEquivProdFinsupp μ).2.degree) + 1 with hn
  set S := (Finsupp.finite_of_degree_lt (σ := Pl D × Fin (D.R.N i) × Fin (D.R.N (i + 1))) n).toFinset with hS
  set Th' := ∑ m ∈ S, coeff m U • Pm D p _ _ ep R sg be m with hTh'
  set Eall := subst (logPl D p (β := Fin (D.R.N i) × Fin (D.R.N (i + 1)))) (OJ.expS ℂ_[p] (beAll D p R sg be))
    with hEall
  have hsub : subst (fun v : Pl D × Fin (D.R.N i) × Fin (D.R.N (i + 1)) => C ep * logPl D p v) (Th - Th') =
      (U - ∑ m ∈ S, monomial m (coeff m U)) * Eall := by
    rw [subst_sub hTG.hasSubst, hEq, hTh', ← coe_substAlgHom hTG.hasSubst, map_sum]
    simp_rw [map_smul, coe_substAlgHom, subst_Pm D p ep hep0 hR sg be hcc]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_eq_C_mul, ← mul_assoc, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
  have hagree : ∀ κ : Pl D × Fin (D.R.N i) × Fin (D.R.N (i + 1)) →₀ ℕ, κ.degree < n →
      coeff κ Th = coeff κ Th' := by
    have hv := Tri.vanish_of_subst hep0 hTG (Th - Th') n (by
      intro κ hκ
      rw [hsub, coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      have hdeg : ab.1.degree < n := by
        have : κ.degree = ab.1.degree + ab.2.degree := by rw [← hab, map_add]
        omega
      have hmem : ab.1 ∈ S := by
        rw [hS, Set.Finite.mem_toFinset]
        exact hdeg
      rw [map_sub, map_sum, Finset.sum_eq_single ab.1]
      · rw [coeff_monomial, if_pos rfl, sub_self, zero_mul]
      · intro b _ hb
        rw [coeff_monomial, if_neg (Ne.symm hb)]
      · intro h; exact absurd hmem h)
    intro κ hκ
    have := hv κ hκ
    rwa [map_sub, sub_eq_zero] at this
  have hjet : applyAt0 (D.R.N i) (D.R.N (i + 1)) p Th G = applyAt0 (D.R.N i) (D.R.N (i + 1)) p Th' G := by
    refine applyAt0_congr Th Th' G fun μ hμ => hagree _ ?_
    rw [hn]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun μ => (Finsupp.sumFinsuppEquivProdFinsupp μ).2.degree) hμ)
  rw [hjet, hTh', applyAt0_sum_left, MvPolynomial.coeff_sum]
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.rpow_nonneg hpos.le _) fun m _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  refine (norm_mul_le _ _).trans ?_
  calc ‖coeff m U‖ * ‖MvPolynomial.coeff mx (applyAt0 (D.R.N i) (D.R.N (i + 1)) p (Pm D p _ _ ep R sg be m) G)‖
      ≤ 1 * (p : ℝ) ^ (-∑ r ∈ R, β r) :=
        mul_le_mul (hU m) (hPk m I mx) (norm_nonneg _) zero_le_one
    _ = (p : ℝ) ^ (-∑ r ∈ R, β r) := one_mul _
end PI.OrbJet.AU
