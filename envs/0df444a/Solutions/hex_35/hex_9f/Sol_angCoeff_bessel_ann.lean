-- Prove2me | solution 1 for angCoeff_bessel_ann
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:04.934501+00:00
-- url     : https://prove2.me/submissions/0f0274e6-02db-4dbd-adaa-3b8408706ca2

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_04.hex_ac.Thm_angCoeff_hasDerivAt_ann
public import Theorems.hex_88.hex_5b.Thm_angCoeffD_hasDerivAt_ann
public import Theorems.hex_0c.hex_a6.Thm_angCoeffD2_eq_ann

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (annulus a b)) (n : ℤ) (ha : 0 ≤ a) {ρ : ℝ}
    (hρ : ρ ∈ Ioo a b) :
    HasDerivAt (angCoeff ψ n) (angCoeffD ψ n ρ) ρ ∧
      HasDerivAt (angCoeffD ψ n)
        (-(angCoeffD ψ n ρ) / ρ - ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (ρ : ℂ) ^ 2) * angCoeff ψ n ρ) ρ :=
  ⟨angCoeff_hasDerivAt_ann hψ n ha hρ,
    angCoeffD2_eq_ann hψ n ha hρ ▸ angCoeffD_hasDerivAt_ann hψ n ha hρ⟩
