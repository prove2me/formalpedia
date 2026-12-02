-- Prove2me | Definitions.hex_d2.hex_bc.Def_HodgeComputerFPT_GlobalOneForm_Theta
-- name    : HodgeComputerFPT_GlobalOneForm_Theta
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:07:13.165534+00:00
-- url     : https://prove2.me/theorems/d2bc5bb1-daac-5598-85aa-c91d769fd7c7
-- title:
--   HodgeComputer definitions: GlobalOneForm Theta
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_Theta` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_2d.hex_f0.Def_HodgeComputerFPT_GlobalOneForm_AlgAPI
import Definitions.hex_df.hex_c5.Def_HodgeComputerFPT_CechOmegaLift_Ext5API

set_option autoImplicit false

noncomputable section

open FptCechOmegaLift

namespace FptGlobalOneForm

/-- Bundled Part 3H pure-ring `ThetaForm` coboundary & chart-overlap identities. -/
structure ThetaCoboundaryBundle.{u} : Prop where
  ThetaForm_swap01 : ∀ {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5),
    let σ := Equiv.swap (0 : Fin 5) 1
    ThetaForm (z ∘ σ) (ω ∘ σ) (σ i) (σ j) = -ThetaForm z ω i j
  ThetaForm_eq_neg_det3_smul_mu : ∀ {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (_hz0 : z 0 = 1) (_hω0 : ω 0 = 0)
    (dtQ dth dtq : A) (dQ dh dq : Fin 5 → A)
    (_hdQ4 : dQ 4 = 0) (_hdh4 : dh 4 = 0) (_hdq4 : dq 4 = 1)
    (_hQ_rel : dtQ • dt + dQ 1 • ω 1 + dQ 2 • ω 2 + dQ 3 • ω 3 = 0)
    (_hh_rel : dth • dt + dh 1 • ω 1 + dh 2 • ω 2 + dh 3 • ω 3 = 0)
    (_hq_rel : ω 4 = -(dtq • dt + dq 1 • ω 1 + dq 2 • ω 2 + dq 3 • ω 3))
    (_hQ_eul : dQ 0 = -(z 1 * dQ 1 + z 2 * dQ 2 + z 3 * dQ 3))
    (_hh_eul : dh 0 = -(z 1 * dh 1 + z 2 * dh 2 + z 3 * dh 3))
    (_hq_eul : dq 0 = -(z 1 * dq 1 + z 2 * dq 2 + z 3 * dq 3 + 2 * z 4))
    (c₂₃ c₃₁ c₁₂ : A)
    (_hunit : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₁ * (dQ 3 * dh 1 - dQ 1 * dh 3) +
      c₁₂ * (dQ 1 * dh 2 - dQ 2 * dh 1) = 1)
    (i j : Fin 5),
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι (ω 1))) - c₃₁ • (ι dt * ι (ω 2)) - c₁₂ • (ι dt * ι (ω 3))
    (ThetaForm z ω i j).1 =
      -((dtQ * (dh i * dq j - dh j * dq i) - dQ i * (dth * dq j - dtq * dh j) +
        dQ j * (dth * dq i - dtq * dh i)) • μ)
  thetaForm_coboundary_chart0 : ∀ {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (_hz0 : z 0 = 1) (_hω0 : ω 0 = 0)
    (dtQ dth dtq : A) (dQ dh dq : Fin 5 → A)
    (_hdQ4 : dQ 4 = 0) (_hdh4 : dh 4 = 0) (_hdq4 : dq 4 = 1)
    (_hQ_rel : dtQ • dt + dQ 1 • ω 1 + dQ 2 • ω 2 + dQ 3 • ω 3 = 0)
    (_hh_rel : dth • dt + dh 1 • ω 1 + dh 2 • ω 2 + dh 3 • ω 3 = 0)
    (_hq_rel : ω 4 = -(dtq • dt + dq 1 • ω 1 + dq 2 • ω 2 + dq 3 • ω 3))
    (_hQ_eul : dQ 0 = -(z 1 * dQ 1 + z 2 * dQ 2 + z 3 * dQ 3))
    (_hh_eul : dh 0 = -(z 1 * dh 1 + z 2 * dh 2 + z 3 * dh 3))
    (_hq_eul : dq 0 = -(z 1 * dq 1 + z 2 * dq 2 + z 3 * dq 3 + 2 * z 4))
    (c₂₃ c₃₁ c₁₂ : A)
    (_hunit : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₁ * (dQ 3 * dh 1 - dQ 1 * dh 3) +
      c₁₂ * (dQ 1 * dh 2 - dQ 2 * dh 1) = 1)
    (c1 c2 c3 a2 a3 R0 : A)
    (_ha : a2 * c3 + a3 * c1 = 1) (_hdtH : c1 * dtQ + c2 * dth + c3 * dtq = 0)
    (i j : Fin 5) (Gi Gj Ginvi Ginvj : A)
    (_hGi : Gi = c1 * dQ i + c2 * dh i + c3 * dq i)
    (_hGj : Gj = c1 * dQ j + c2 * dh j + c3 * dq j)
    (_hinv_i : Ginvi * Gi = 1) (_hinv_j : Ginvj * Gj = 1),
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι (ω 1))) - c₃₁ • (ι dt * ι (ω 2)) - c₁₂ • (ι dt * ι (ω 3))
    let B : Fin 5 → A := fun k =>
      a2 * (dtQ * dh k - dth * dQ k) + a3 * (dth * dq k - dtq * dh k)
    (-(R0 * Ginvi * Ginvj)) • (ThetaForm z ω i j).1 =
      (-(R0 * Ginvj * B j)) • μ - (-(R0 * Ginvi * B i)) • μ
  thetaForm_coboundary_chart1 : ∀ {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (_hz1 : z 1 = 1) (_hω1 : ω 1 = 0)
    (dtQ dth dtq : A) (dQ dh dq : Fin 5 → A)
    (_hdQ4 : dQ 4 = 0) (_hdh4 : dh 4 = 0) (_hdq4 : dq 4 = 1)
    (_hQ_rel : dtQ • dt + dQ 0 • ω 0 + dQ 2 • ω 2 + dQ 3 • ω 3 = 0)
    (_hh_rel : dth • dt + dh 0 • ω 0 + dh 2 • ω 2 + dh 3 • ω 3 = 0)
    (_hq_rel : ω 4 = -(dtq • dt + dq 0 • ω 0 + dq 2 • ω 2 + dq 3 • ω 3))
    (_hQ_eul : dQ 1 = -(z 0 * dQ 0 + z 2 * dQ 2 + z 3 * dQ 3))
    (_hh_eul : dh 1 = -(z 0 * dh 0 + z 2 * dh 2 + z 3 * dh 3))
    (_hq_eul : dq 1 = -(z 0 * dq 0 + z 2 * dq 2 + z 3 * dq 3 + 2 * z 4))
    (c₂₃ c₃₀ c₀₂ : A)
    (_hunit : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₀ * (dQ 3 * dh 0 - dQ 0 * dh 3) +
      c₀₂ * (dQ 0 * dh 2 - dQ 2 * dh 0) = 1)
    (c1 c2 c3 a2 a3 R1 : A)
    (_ha : a2 * c3 + a3 * c1 = 1) (_hdtH : c1 * dtQ + c2 * dth + c3 * dtq = 0)
    (i j : Fin 5) (Gi Gj Ginvi Ginvj : A)
    (_hGi : Gi = c1 * dQ i + c2 * dh i + c3 * dq i)
    (_hGj : Gj = c1 * dQ j + c2 * dh j + c3 * dq j)
    (_hinv_i : Ginvi * Gi = 1) (_hinv_j : Ginvj * Gj = 1),
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ₁ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι (ω 0))) - c₃₀ • (ι dt * ι (ω 2)) - c₀₂ • (ι dt * ι (ω 3))
    let B : Fin 5 → A := fun k =>
      a2 * (dtQ * dh k - dth * dQ k) + a3 * (dth * dq k - dtq * dh k)
    (-(R1 * Ginvi * Ginvj)) • (ThetaForm z ω i j).1 =
      (R1 * Ginvj * B j) • μ₁ - (R1 * Ginvi * B i) • μ₁
  mu1_eq_neg_T_smul_mu0 : ∀ {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (T S u₂ u₃ : A) (_hTS : T * S = 1)
    (ω₁ ω₂ ω₃ : KaehlerDifferential K A)
    (dtQ dth : A) (dQ dh : Fin 4 → A)
    (_hQ_rel : dtQ • dt + dQ 1 • ω₁ + dQ 2 • ω₂ + dQ 3 • ω₃ = 0)
    (_hh_rel : dth • dt + dh 1 • ω₁ + dh 2 • ω₂ + dh 3 • ω₃ = 0)
    (_hQ_eul : dQ 0 = -(T * dQ 1 + u₂ * dQ 2 + u₃ * dQ 3))
    (_hh_eul : dh 0 = -(T * dh 1 + u₂ * dh 2 + u₃ * dh 3))
    (c₂₃ c₃₁ c₁₂ c'₂₃ c'₃₀ c'₀₂ : A)
    (_hunit0 : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₁ * (dQ 3 * dh 1 - dQ 1 * dh 3) +
      c₁₂ * (dQ 1 * dh 2 - dQ 2 * dh 1) = 1)
    (_hunit1 : c'₂₃ * ((S * dQ 2) * (S ^ 2 * dh 3) - (S * dQ 3) * (S ^ 2 * dh 2)) +
      c'₃₀ * ((S * dQ 3) * (S ^ 2 * dh 0) - (S * dQ 0) * (S ^ 2 * dh 3)) +
      c'₀₂ * ((S * dQ 0) * (S ^ 2 * dh 2) - (S * dQ 2) * (S ^ 2 * dh 0)) = 1)
    (ω'₀ ω'₂ ω'₃ : KaehlerDifferential K A)
    (_hω'0 : ω'₀ = (-(S ^ 2)) • ω₁)
    (_hω'2 : ω'₂ = S • ω₂ - (S ^ 2 * u₂) • ω₁)
    (_hω'3 : ω'₃ = S • ω₃ - (S ^ 2 * u₃) • ω₁),
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ₀ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι ω₁)) - c₃₁ • (ι dt * ι ω₂) - c₁₂ • (ι dt * ι ω₃)
    let μ₁ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c'₂₃ • (ι dt * ι ω'₀)) - c'₃₀ • (ι dt * ι ω'₂) - c'₀₂ • (ι dt * ι ω'₃)
    μ₁ = -(T • μ₀)
  overlap_b0_sub_b1_eq : ∀ {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    (T S : A) (_hTS : T * S = 1)
    (c1 c2 c3 A02 A03 A12 A13 R0 dtQ dth dtq dQi dhi dqi Gi Ginvi : A)
    (_h0 : A02 * c3 + A03 * c1 = 1)
    (_h1 : A12 * c3 + A13 * c1 = T ^ 37)
    (_hdtH : c1 * dtQ + c2 * dth + c3 * dtq = 0)
    (_hGi : Gi = c1 * dQi + c2 * dhi + c3 * dqi)
    (_hinv : Ginvi * Gi = 1)
    (μ₀ μ₁ : M) (_hμ : μ₁ = -(T • μ₀))
    (i : Fin 5) (R1 Ginv1i B1i : A)
    (_hR1 : R1 = S ^ 6 * R0)
    (_hGinv1 : Ginv1i = T ^ (6 - wt5 i) * Ginvi)
    (_hB1 : B1i = S ^ (38 - wt5 i) * (A12 * (dtQ * dhi - dth * dQi) + A13 * (dth * dqi - dtq * dhi))),
    (-(R0 * Ginvi * (A02 * (dtQ * dhi - dth * dQi) + A03 * (dth * dqi - dtq * dhi)))) • μ₀ -
      (R1 * Ginv1i * B1i) • μ₁ =
    (S ^ 37 * (A02 * A13 - A03 * A12) * R0 * dth) • μ₀

end FptGlobalOneForm


