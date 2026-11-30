-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.integral_quotient_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:44:17.928407+00:00
-- url     : https://prove2.me/submissions/1342f92d-ec81-4b62-8c05-4852a0ea2138

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_87.hex_69.Thm_Formalism_CohomologicalDescent_Symmetrization_exists_mvPolynomial_algHom_commuting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : IntegralQuotient := by
  intro O K M I _ _ _ _ _ _ _ n c hc Mt χ hχ Dn hdiv w
  obtain ⟨φ, hφX, hφmem⟩ := exists_mvPolynomial_algHom_commuting c hc
  obtain ⟨AAp, hAAp⟩ : ∃ p : (MvPolynomial (Fin n) O)[X],
    p = X ^ n + ∑ a : Fin n, C (MvPolynomial.X a) * X ^ a.val := ⟨_, rfl⟩
  have hmon : AAp.Monic := by rw [hAAp]; exact monic_X_pow_add (degree_sum_fin_lt _)
  obtain ⟨DnA, hDnA⟩ : ∃ p : (MvPolynomial (Fin n) O)[X],
    p = Dn.map (algebraMap O (MvPolynomial (Fin n) O)) := ⟨_, rfl⟩
  let ψ : I → MvPolynomial (Fin n) O →+* K := fun τ => MvPolynomial.eval₂Hom (algebraMap O K) (χ τ)
  have hact : ∀ τ (p : MvPolynomial (Fin n) O), ∀ m ∈ Mt τ, φ p m = ψ τ p • m := by
    intro τ p
    induction p using MvPolynomial.induction_on with
    | C r =>
      intro m _
      have h1 : φ (MvPolynomial.C r) = algebraMap O (Module.End O M) r := φ.commutes r
      rw [h1, Module.algebraMap_end_apply]
      simp [ψ]
    | add p q hp hq =>
      intro m hm
      rw [map_add, map_add, LinearMap.add_apply, add_smul, hp m hm, hq m hm]
    | mul_X p a hp =>
      intro m hm
      rw [map_mul, map_mul, hφX, Module.End.mul_apply, hχ τ a m hm, hp _ ((Mt τ).smul_mem _ hm), smul_smul]
      simp [ψ]
  have hRem : ∀ τ, (DnA %ₘ AAp).map (ψ τ) = 0 := by
    intro τ
    rw [map_modByMonic _ hmon, modByMonic_eq_zero_iff_dvd (hmon.map _)]
    have e1 : DnA.map (ψ τ) = Dn.map (algebraMap O K) := by
      rw [hDnA, Polynomial.map_map]
      congr 1
      ext r
      simp [ψ, MvPolynomial.algebraMap_eq]
    have e2 : AAp.map (ψ τ) = X ^ n + ∑ a : Fin n, C (χ τ a) * X ^ a.val := by
      simp [hAAp, ψ, Polynomial.map_sum]
    rw [e1, e2]; exact hdiv τ
  obtain ⟨W0, hW0⟩ : ∃ p : MvPolynomial (Fin n) O, p = algebraMap O _ w := ⟨_, rfl⟩
  have hdivid : DnA.eval W0 = (DnA %ₘ AAp).eval W0 + AAp.eval W0 * (DnA /ₘ AAp).eval W0 := by
    conv_lhs => rw [← modByMonic_add_div DnA AAp]
    rw [eval_add, eval_mul]
  have hD : φ (DnA.eval W0) = algebraMap O (Module.End O M) (Dn.eval w) := by
    rw [hDnA, hW0, eval_map, eval₂_at_apply]; exact φ.commutes _
  have hA : φ (AAp.eval W0) = w ^ n • (1 : Module.End O M) + ∑ a : Fin n, w ^ a.val • c a := by
    have hW : φ W0 = algebraMap O (Module.End O M) w := by rw [hW0]; exact φ.commutes w
    simp only [hAAp, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, map_add, map_pow, map_sum,
      map_mul, hφX, hW]
    congr 1
    · rw [← map_pow, Algebra.algebraMap_eq_smul_one]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← map_pow, ← Algebra.commutes, ← Algebra.smul_def]
  refine ⟨φ ((DnA /ₘ AAp).eval W0), hφmem _, ?_⟩
  intro m hm
  refine Submodule.iSup_induction Mt (motive := fun m => Dn.eval w • m =
    (w ^ n • (1 : Module.End O M) + ∑ a : Fin n, w ^ a.val • c a) (φ ((DnA /ₘ AAp).eval W0) m)) hm ?_ ?_ ?_
  · intro τ m hm
    have h0 : φ ((DnA %ₘ AAp).eval W0) m = 0 := by
      rw [hact τ _ m hm, ← eval₂_at_apply, ← eval_map, hRem τ, eval_zero, zero_smul]
    calc Dn.eval w • m = (algebraMap O (Module.End O M) (Dn.eval w)) m := by rw [Module.algebraMap_end_apply]
      _ = φ (DnA.eval W0) m := by rw [hD]
      _ = _ := by rw [hdivid, map_add, map_mul, LinearMap.add_apply, h0, zero_add, Module.End.mul_apply, hA]
  · simp
  · intro x y hx hy
    rw [smul_add, map_add, map_add, hx, hy]
end Formalism.CohomologicalDescent.Symmetrization
