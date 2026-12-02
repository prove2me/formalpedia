-- Prove2me | Definitions.hex_f1.hex_be.Def_HodgeComputerFPT_GlobalOneForm_ThetaAPI
-- name    : HodgeComputerFPT_GlobalOneForm_ThetaAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:10:25.651068+00:00
-- url     : https://prove2.me/theorems/f1be1ef7-295a-50b8-8190-2c7c54bd0e6c
-- title:
--   HodgeComputer definitions: GlobalOneForm ThetaAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_ThetaAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_d2.hex_bc.Def_HodgeComputerFPT_GlobalOneForm_Theta
import Theorems.hex_21.hex_13.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_theta_coboundary

set_option autoImplicit false

noncomputable section

universe u

open FptCechOmegaLift

namespace FptGlobalOneForm

theorem ThetaForm_swap01 {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    let σ := Equiv.swap (0 : Fin 5) 1
    ThetaForm (z ∘ σ) (ω ∘ σ) (σ i) (σ j) = -ThetaForm z ω i j :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_theta_coboundary.ThetaForm_swap01 z ω i j

theorem ThetaForm_eq_neg_det3_smul_mu {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (hz0 : z 0 = 1) (hω0 : ω 0 = 0)
    (dtQ dth dtq : A) (dQ dh dq : Fin 5 → A)
    (hdQ4 : dQ 4 = 0) (hdh4 : dh 4 = 0) (hdq4 : dq 4 = 1)
    (hQ_rel : dtQ • dt + dQ 1 • ω 1 + dQ 2 • ω 2 + dQ 3 • ω 3 = 0)
    (hh_rel : dth • dt + dh 1 • ω 1 + dh 2 • ω 2 + dh 3 • ω 3 = 0)
    (hq_rel : ω 4 = -(dtq • dt + dq 1 • ω 1 + dq 2 • ω 2 + dq 3 • ω 3))
    (hQ_eul : dQ 0 = -(z 1 * dQ 1 + z 2 * dQ 2 + z 3 * dQ 3))
    (hh_eul : dh 0 = -(z 1 * dh 1 + z 2 * dh 2 + z 3 * dh 3))
    (hq_eul : dq 0 = -(z 1 * dq 1 + z 2 * dq 2 + z 3 * dq 3 + 2 * z 4))
    (c₂₃ c₃₁ c₁₂ : A)
    (hunit : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₁ * (dQ 3 * dh 1 - dQ 1 * dh 3) +
      c₁₂ * (dQ 1 * dh 2 - dQ 2 * dh 1) = 1)
    (i j : Fin 5) :
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι (ω 1))) - c₃₁ • (ι dt * ι (ω 2)) - c₁₂ • (ι dt * ι (ω 3))
    (ThetaForm z ω i j).1 =
      -((dtQ * (dh i * dq j - dh j * dq i) - dQ i * (dth * dq j - dtq * dh j) +
        dQ j * (dth * dq i - dtq * dh i)) • μ) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_theta_coboundary.ThetaForm_eq_neg_det3_smul_mu dt z ω hz0 hω0 dtQ dth dtq dQ dh dq hdQ4 hdh4 hdq4 hQ_rel hh_rel hq_rel hQ_eul hh_eul hq_eul c₂₃ c₃₁ c₁₂ hunit i j

theorem thetaForm_coboundary_chart0 {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (hz0 : z 0 = 1) (hω0 : ω 0 = 0)
    (dtQ dth dtq : A) (dQ dh dq : Fin 5 → A)
    (hdQ4 : dQ 4 = 0) (hdh4 : dh 4 = 0) (hdq4 : dq 4 = 1)
    (hQ_rel : dtQ • dt + dQ 1 • ω 1 + dQ 2 • ω 2 + dQ 3 • ω 3 = 0)
    (hh_rel : dth • dt + dh 1 • ω 1 + dh 2 • ω 2 + dh 3 • ω 3 = 0)
    (hq_rel : ω 4 = -(dtq • dt + dq 1 • ω 1 + dq 2 • ω 2 + dq 3 • ω 3))
    (hQ_eul : dQ 0 = -(z 1 * dQ 1 + z 2 * dQ 2 + z 3 * dQ 3))
    (hh_eul : dh 0 = -(z 1 * dh 1 + z 2 * dh 2 + z 3 * dh 3))
    (hq_eul : dq 0 = -(z 1 * dq 1 + z 2 * dq 2 + z 3 * dq 3 + 2 * z 4))
    (c₂₃ c₃₁ c₁₂ : A)
    (hunit : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₁ * (dQ 3 * dh 1 - dQ 1 * dh 3) +
      c₁₂ * (dQ 1 * dh 2 - dQ 2 * dh 1) = 1)
    (c1 c2 c3 a2 a3 R0 : A)
    (ha : a2 * c3 + a3 * c1 = 1) (hdtH : c1 * dtQ + c2 * dth + c3 * dtq = 0)
    (i j : Fin 5) (Gi Gj Ginvi Ginvj : A)
    (hGi : Gi = c1 * dQ i + c2 * dh i + c3 * dq i)
    (hGj : Gj = c1 * dQ j + c2 * dh j + c3 * dq j)
    (hinv_i : Ginvi * Gi = 1) (hinv_j : Ginvj * Gj = 1) :
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι (ω 1))) - c₃₁ • (ι dt * ι (ω 2)) - c₁₂ • (ι dt * ι (ω 3))
    let B : Fin 5 → A := fun k =>
      a2 * (dtQ * dh k - dth * dQ k) + a3 * (dth * dq k - dtq * dh k)
    (-(R0 * Ginvi * Ginvj)) • (ThetaForm z ω i j).1 =
      (-(R0 * Ginvj * B j)) • μ - (-(R0 * Ginvi * B i)) • μ :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_theta_coboundary.thetaForm_coboundary_chart0 dt z ω hz0 hω0 dtQ dth dtq dQ dh dq hdQ4 hdh4 hdq4 hQ_rel hh_rel hq_rel hQ_eul hh_eul hq_eul c₂₃ c₃₁ c₁₂ hunit c1 c2 c3 a2 a3 R0 ha hdtH i j Gi Gj Ginvi Ginvj hGi hGj hinv_i hinv_j

theorem thetaForm_coboundary_chart1 {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (hz1 : z 1 = 1) (hω1 : ω 1 = 0)
    (dtQ dth dtq : A) (dQ dh dq : Fin 5 → A)
    (hdQ4 : dQ 4 = 0) (hdh4 : dh 4 = 0) (hdq4 : dq 4 = 1)
    (hQ_rel : dtQ • dt + dQ 0 • ω 0 + dQ 2 • ω 2 + dQ 3 • ω 3 = 0)
    (hh_rel : dth • dt + dh 0 • ω 0 + dh 2 • ω 2 + dh 3 • ω 3 = 0)
    (hq_rel : ω 4 = -(dtq • dt + dq 0 • ω 0 + dq 2 • ω 2 + dq 3 • ω 3))
    (hQ_eul : dQ 1 = -(z 0 * dQ 0 + z 2 * dQ 2 + z 3 * dQ 3))
    (hh_eul : dh 1 = -(z 0 * dh 0 + z 2 * dh 2 + z 3 * dh 3))
    (hq_eul : dq 1 = -(z 0 * dq 0 + z 2 * dq 2 + z 3 * dq 3 + 2 * z 4))
    (c₂₃ c₃₀ c₀₂ : A)
    (hunit : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₀ * (dQ 3 * dh 0 - dQ 0 * dh 3) +
      c₀₂ * (dQ 0 * dh 2 - dQ 2 * dh 0) = 1)
    (c1 c2 c3 a2 a3 R1 : A)
    (ha : a2 * c3 + a3 * c1 = 1) (hdtH : c1 * dtQ + c2 * dth + c3 * dtq = 0)
    (i j : Fin 5) (Gi Gj Ginvi Ginvj : A)
    (hGi : Gi = c1 * dQ i + c2 * dh i + c3 * dq i)
    (hGj : Gj = c1 * dQ j + c2 * dh j + c3 * dq j)
    (hinv_i : Ginvi * Gi = 1) (hinv_j : Ginvj * Gj = 1) :
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ₁ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι (ω 0))) - c₃₀ • (ι dt * ι (ω 2)) - c₀₂ • (ι dt * ι (ω 3))
    let B : Fin 5 → A := fun k =>
      a2 * (dtQ * dh k - dth * dQ k) + a3 * (dth * dq k - dtq * dh k)
    (-(R1 * Ginvi * Ginvj)) • (ThetaForm z ω i j).1 =
      (R1 * Ginvj * B j) • μ₁ - (R1 * Ginvi * B i) • μ₁ :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_theta_coboundary.thetaForm_coboundary_chart1 dt z ω hz1 hω1 dtQ dth dtq dQ dh dq hdQ4 hdh4 hdq4 hQ_rel hh_rel hq_rel hQ_eul hh_eul hq_eul c₂₃ c₃₀ c₀₂ hunit c1 c2 c3 a2 a3 R1 ha hdtH i j Gi Gj Ginvi Ginvj hGi hGj hinv_i hinv_j

theorem mu1_eq_neg_T_smul_mu0 {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (T S u₂ u₃ : A) (hTS : T * S = 1)
    (ω₁ ω₂ ω₃ : KaehlerDifferential K A)
    (dtQ dth : A) (dQ dh : Fin 4 → A)
    (hQ_rel : dtQ • dt + dQ 1 • ω₁ + dQ 2 • ω₂ + dQ 3 • ω₃ = 0)
    (hh_rel : dth • dt + dh 1 • ω₁ + dh 2 • ω₂ + dh 3 • ω₃ = 0)
    (hQ_eul : dQ 0 = -(T * dQ 1 + u₂ * dQ 2 + u₃ * dQ 3))
    (hh_eul : dh 0 = -(T * dh 1 + u₂ * dh 2 + u₃ * dh 3))
    (c₂₃ c₃₁ c₁₂ c'₂₃ c'₃₀ c'₀₂ : A)
    (hunit0 : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₁ * (dQ 3 * dh 1 - dQ 1 * dh 3) +
      c₁₂ * (dQ 1 * dh 2 - dQ 2 * dh 1) = 1)
    (hunit1 : c'₂₃ * ((S * dQ 2) * (S ^ 2 * dh 3) - (S * dQ 3) * (S ^ 2 * dh 2)) +
      c'₃₀ * ((S * dQ 3) * (S ^ 2 * dh 0) - (S * dQ 0) * (S ^ 2 * dh 3)) +
      c'₀₂ * ((S * dQ 0) * (S ^ 2 * dh 2) - (S * dQ 2) * (S ^ 2 * dh 0)) = 1)
    (ω'₀ ω'₂ ω'₃ : KaehlerDifferential K A)
    (hω'0 : ω'₀ = (-(S ^ 2)) • ω₁)
    (hω'2 : ω'₂ = S • ω₂ - (S ^ 2 * u₂) • ω₁)
    (hω'3 : ω'₃ = S • ω₃ - (S ^ 2 * u₃) • ω₁) :
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ₀ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι ω₁)) - c₃₁ • (ι dt * ι ω₂) - c₁₂ • (ι dt * ι ω₃)
    let μ₁ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c'₂₃ • (ι dt * ι ω'₀)) - c'₃₀ • (ι dt * ι ω'₂) - c'₀₂ • (ι dt * ι ω'₃)
    μ₁ = -(T • μ₀) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_theta_coboundary.mu1_eq_neg_T_smul_mu0 dt T S u₂ u₃ hTS ω₁ ω₂ ω₃ dtQ dth dQ dh hQ_rel hh_rel hQ_eul hh_eul c₂₃ c₃₁ c₁₂ c'₂₃ c'₃₀ c'₀₂ hunit0 hunit1 ω'₀ ω'₂ ω'₃ hω'0 hω'2 hω'3

theorem overlap_b0_sub_b1_eq {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    (T S : A) (hTS : T * S = 1)
    (c1 c2 c3 A02 A03 A12 A13 R0 dtQ dth dtq dQi dhi dqi Gi Ginvi : A)
    (h0 : A02 * c3 + A03 * c1 = 1)
    (h1 : A12 * c3 + A13 * c1 = T ^ 37)
    (hdtH : c1 * dtQ + c2 * dth + c3 * dtq = 0)
    (hGi : Gi = c1 * dQi + c2 * dhi + c3 * dqi)
    (hinv : Ginvi * Gi = 1)
    (μ₀ μ₁ : M) (hμ : μ₁ = -(T • μ₀))
    (i : Fin 5) (R1 Ginv1i B1i : A)
    (hR1 : R1 = S ^ 6 * R0)
    (hGinv1 : Ginv1i = T ^ (6 - wt5 i) * Ginvi)
    (hB1 : B1i = S ^ (38 - wt5 i) * (A12 * (dtQ * dhi - dth * dQi) + A13 * (dth * dqi - dtq * dhi))) :
    (-(R0 * Ginvi * (A02 * (dtQ * dhi - dth * dQi) + A03 * (dth * dqi - dtq * dhi)))) • μ₀ -
      (R1 * Ginv1i * B1i) • μ₁ =
    (S ^ 37 * (A02 * A13 - A03 * A12) * R0 * dth) • μ₀ :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_theta_coboundary.overlap_b0_sub_b1_eq T S hTS c1 c2 c3 A02 A03 A12 A13 R0 dtQ dth dtq dQi dhi dqi Gi Ginvi h0 h1 hdtH hGi hinv μ₀ μ₁ hμ i R1 Ginv1i B1i hR1 hGinv1 hB1

end FptGlobalOneForm


