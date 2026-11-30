-- Prove2me | solution 1 for Hadamard.General.hadamard_factorization_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:35.791416+00:00
-- url     : https://prove2.me/submissions/a3f637c3-8dc8-4641-a5e8-a057f156759e

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_ce.hex_f3.Thm_Hadamard_General_summable_mult_div_norm_pow_of_order_le
import Theorems.hex_25.hex_52.Thm_Hadamard_General_exists_quotient_entire
import Theorems.hex_26.hex_84.Thm_Hadamard_General_order_Q_le_lam_of_factorization
import Theorems.hex_40.hex_44.Thm_Hadamard_entire_no_zeros_is_exp_polynomial


set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General
namespace Hadamard.General
theorem _root_.solution
    (f : ℂ → ℂ)
    (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f)
    {lam : ℝ} (hlam : 0 ≤ lam) (hf_order_le : order f ≤ lam)
    (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_mult : ∀ ρ : Z.Zero, analyticOrderNatAt f (Z.z ρ) = Z.mult ρ) :
    ∃ (g : Polynomial ℂ),
      g.natDegree ≤ Nat.floor lam ∧
      ∀ z : ℂ,
        f z = Complex.exp (g.eval z) *
              canonicalProductZeroSetMultiplicityRank Z (Nat.floor lam) z := by
  classical
  -- Step 1: summability at exponent `p + 1 = ⌊λ⌋ + 1`.
  have hsum :
      Summable (fun ρ : Z.Zero =>
        (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (Nat.floor lam + 1)) :=
    summable_mult_div_norm_pow_of_order_le hf_entire hf_finite hlam hf_order_le Z
      h_zeros_only h_inj h_z_ne_zero h_mult
  -- Step 3: entire nowhere-zero quotient Q with factorization identity f = P · Q.
  obtain ⟨Q, hQ_entire, hQ_ne, hfact⟩ :=
    exists_quotient_entire hf_entire Z (p := Nat.floor lam) hsum h_zeros_only
      h_inj h_z_ne_zero h_mult
  -- Step 3': order Q ≤ lam (from order f ≤ lam + canonical product lower bound).
  obtain ⟨hQ_finite, hQ_order_le⟩ :=
    order_Q_le_lam_of_factorization hf_entire hf_finite hlam hf_order_le
      hQ_entire hQ_ne (Z := Z) (p := Nat.floor lam) rfl h_z_ne_zero h_inj hsum h_mult hfact
  -- Steps 4–7 (collapsed): apply the packaged theorem
  -- `entire_no_zeros_is_exp_polynomial`, which handles log/growth/BC/Cauchy
  -- in one go.
  obtain ⟨poly, hpoly_eq, hpoly_deg_le⟩ :=
    entire_no_zeros_is_exp_polynomial Q (order Q) hQ_finite rfl hQ_ne
  -- `natDegree poly ≤ lam` and `lam < ⌊lam⌋ + 1`, so `natDegree poly ≤ ⌊lam⌋`.
  have hpoly_deg : poly.natDegree ≤ Nat.floor lam := by
    have h1 : (poly.natDegree : ℝ) ≤ order Q := hpoly_deg_le
    have h2 : order Q ≤ lam := hQ_order_le
    have h3 : (poly.natDegree : ℝ) ≤ lam := le_trans h1 h2
    exact Nat.le_floor h3
  refine ⟨poly, hpoly_deg, ?_⟩
  intro z
  -- Substitute: `exp(poly.eval z) = Q z`, use `hfact`.
  have hexp : Complex.exp (poly.eval z) = Q z := (hpoly_eq z).symm
  calc f z
      = canonicalProductZeroSetMultiplicityRank Z (Nat.floor lam) z * Q z :=
        hfact z
    _ = canonicalProductZeroSetMultiplicityRank Z (Nat.floor lam) z *
          Complex.exp (poly.eval z) := by
        rw [hexp]
    _ = Complex.exp (poly.eval z) *
          canonicalProductZeroSetMultiplicityRank Z (Nat.floor lam) z := by
        ring
end Hadamard.General
