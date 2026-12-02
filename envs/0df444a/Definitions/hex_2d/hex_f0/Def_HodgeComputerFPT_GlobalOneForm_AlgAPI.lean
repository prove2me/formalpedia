-- Prove2me | Definitions.hex_2d.hex_f0.Def_HodgeComputerFPT_GlobalOneForm_AlgAPI
-- name    : HodgeComputerFPT_GlobalOneForm_AlgAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:06:46.452474+00:00
-- url     : https://prove2.me/theorems/2df0608a-a9b5-5d3d-a9df-21fc4b75407c
-- title:
--   HodgeComputer definitions: GlobalOneForm AlgAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_AlgAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_df.hex_3d.Def_HodgeComputerFPT_GlobalOneForm_AlgDefs
import Theorems.hex_c5.hex_4a.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_jac23_crt
import Theorems.hex_ac.hex_40.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_line_avoidance
import Theorems.hex_21.hex_fb.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_upperTriangular_trace
import Theorems.hex_d2.hex_58.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_pureRing_wedge2

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

universe u

theorem isUnit_jac23_in_affine_quot {L F : Type u} [Field L] [CharZero L]
    [Field F] [Algebra L F] [Algebra (Polynomial L) F] [IsScalarTower L (Polynomial L) F]
    [IsFractionRing (Polynomial L) F]
    {d₁ d₂ : ℕ} {Q₂ h : MvPolynomial (Fin 4) L}
    (hQ₂ : Q₂.IsHomogeneous d₁) (hh : h.IsHomogeneous d₂)
    (hSmooth : ∃ N : ℕ, (MvPolynomial.X 0 : MvPolynomial (Fin 4) L) ^ N ∈
      Ideal.span ({Q₂, h} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
        MvPolynomial.pderiv ab.1 Q₂ * MvPolynomial.pderiv ab.2 h -
        MvPolynomial.pderiv ab.2 Q₂ * MvPolynomial.pderiv ab.1 h))
    (hFin :
      let z : F := algebraMap (Polynomial L) F Polynomial.X
      let dehom : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
          ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
      FiniteDimensional F (MvPolynomial (Fin 2) F ⧸
        Ideal.span (Set.range ![dehom Q₂, dehom h]))) :
    let z : F := algebraMap (Polynomial L) F Polynomial.X
    let dehom : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
        ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
    let f : Fin 2 → MvPolynomial (Fin 2) F := ![dehom Q₂, dehom h]
    IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (f i)).det) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_jac23_crt.isUnit_jac23_in_affine_quot hQ₂ hh hSmooth hFin

theorem isReduced_and_crt_of_unit_jac23 {F : Type u} [Field F]
    {f : Fin 2 → MvPolynomial (Fin 2) F}
    {p : Fin 2 → Polynomial F} (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) F))
    (hU : ∀ i : Fin 2, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin 2, U i j * f j)
    (hJunit : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det)) :
    let A := MvPolynomial (Fin 2) F ⧸ Ideal.span (Set.range f)
    IsReduced A ∧ IsArtinianRing A ∧ Finite (MaximalSpectrum A) ∧
      (∀ (x : A) [Fintype (MaximalSpectrum A)],
        Algebra.trace F A x =
          ∑ 𝔪 : MaximalSpectrum A, Algebra.trace F (A ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal x)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_jac23_crt.isReduced_and_crt_of_unit_jac23 hp hpos U hU hJunit

theorem homog_monic_H2_H3_of_relPrime_deg23
    {K D L : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra K D]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    {F G : MvPolynomial (Fin 4) L}
    (hF : F.IsHomogeneous 2) (hG : G.IsHomogeneous 3) (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hrel : IsRelPrime F G) :
    ∃ (M : Matrix (Fin 4) (Fin 4) K), IsUnit M.det ∧
      let F' := linChangeHom (M.map (algebraMap K L)) F
      let G' := linChangeHom (M.map (algebraMap K L)) G
      let I'_L := Ideal.span ({F', G'} : Set (MvPolynomial (Fin 4) L))
      let J'_D := I'_L.comap (MvPolynomial.map (algebraMap D L))
      ∃ (m : ℕ), 3 ≤ m ∧
        (∃ H₂ : MvPolynomial (Fin 4) D, H₂ ∈ J'_D ∧ H₂.IsHomogeneous m ∧
          (∀ e ∈ H₂.support, e 3 = 0) ∧ H₂.coeff (Finsupp.single 2 m) = 1) ∧
        (∃ H₃ : MvPolynomial (Fin 4) D, H₃ ∈ J'_D ∧ H₃.IsHomogeneous m ∧
          (∀ e ∈ H₃.support, e 2 = 0) ∧ H₃.coeff (Finsupp.single 3 m) = 1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_line_avoidance hF hG hF0 hG0 hrel

theorem upperTriangular_mvMu_eq_algRes
    {L F : Type u} [Field L] [Field F] [Algebra L F] [Algebra (Polynomial L) F]
    [IsScalarTower L (Polynomial L) F] [IsFractionRing (Polynomial L) F]
    {f : Fin 4 → MvPolynomial (Fin 4) L}
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) L))
    (hA_hom : ∀ i j : Fin 4, (A i j).IsHomogeneous (37 - (![2, 3, 4, 4] : Fin 4 → ℕ) j))
    (hA_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) L) ^ 37 = ∑ j : Fin 4, A i j * f j)
    {m : ℕ} (hm : 3 ≤ m)
    {H₂ H₃ B₂₀ B₂₁ B₃₀ B₃₁ : MvPolynomial (Fin 4) L}
    (hH₂_hom : H₂.IsHomogeneous m) (hH₂_no3 : ∀ e ∈ H₂.support, e 3 = 0)
    (hH₂_monic : H₂.coeff (Finsupp.single 2 m) = 1)
    (hB₂₀_hom : B₂₀.IsHomogeneous (m - 2)) (hB₂₁_hom : B₂₁.IsHomogeneous (m - 3))
    (hH₂_eq : H₂ = B₂₀ * f 0 + B₂₁ * f 1)
    (hH₃_hom : H₃.IsHomogeneous m) (hH₃_no2 : ∀ e ∈ H₃.support, e 2 = 0)
    (hH₃_monic : H₃.coeff (Finsupp.single 3 m) = 1)
    (hB₃₀_hom : B₃₀.IsHomogeneous (m - 2)) (hB₃₁_hom : B₃₁.IsHomogeneous (m - 3))
    (hH₃_eq : H₃ = B₃₀ * f 0 + B₃₁ * f 1)
    {testNum : MvPolynomial (Fin 4) L} (htest_hom : testNum.IsHomogeneous 9) :
    let z : F := algebraMap (Polynomial L) F Polynomial.X
    let dehomF : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
        ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
    let p₂F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, Polynomial.X, 0] H₂
    let p₃F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, 0, Polynomial.X] H₃
    let Φ : MvPolynomial (Fin 4) L :=
      (B₂₀ * B₃₁ - B₂₁ * B₃₀) * (A 0 2 * A 1 3 - A 0 3 * A 1 2) * testNum
    ∃ resPoly : Polynomial L,
      algebraMap (Polynomial L) F resPoly = mvMu ![p₂F, p₃F] (dehomF Φ) ∧
      resPoly.coeff 36 = algRes 37 A testNum :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_upperTriangular_trace A hA_hom hA_eq hm hH₂_hom hH₂_no3 hH₂_monic hB₂₀_hom hB₂₁_hom hH₂_eq hH₃_hom hH₃_no2 hH₃_monic hB₃₀_hom hB₃₁_hom hH₃_eq htest_hom

theorem wedge2_eq_mu_of_unit_jac {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt ω₁ ω₂ ω₃ : KaehlerDifferential K A)
    (dtQ dQ₁ dQ₂ dQ₃ dth dh₁ dh₂ dh₃ c₂₃ c₃₁ c₁₂ : A)
    (hQ : dtQ • dt + dQ₁ • ω₁ + dQ₂ • ω₂ + dQ₃ • ω₃ = 0)
    (hh : dth • dt + dh₁ • ω₁ + dh₂ • ω₂ + dh₃ • ω₃ = 0)
    (hunit : c₂₃ * (dQ₂ * dh₃ - dQ₃ * dh₂) + c₃₁ * (dQ₃ * dh₁ - dQ₁ * dh₃) +
      c₁₂ * (dQ₁ * dh₂ - dQ₂ * dh₁) = 1) :
    let J₂₃ := dQ₂ * dh₃ - dQ₃ * dh₂
    let J₃₁ := dQ₃ * dh₁ - dQ₁ * dh₃
    let J₁₂ := dQ₁ * dh₂ - dQ₂ * dh₁
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι ω₁)) - c₃₁ • (ι dt * ι ω₂) - c₁₂ • (ι dt * ι ω₃)
    ι dt * ι ω₁ = -(J₂₃ • μ) ∧
    ι dt * ι ω₂ = -(J₃₁ • μ) ∧
    ι dt * ι ω₃ = -(J₁₂ • μ) ∧
    ι ω₂ * ι ω₃ = -((dtQ * dh₁ - dth * dQ₁) • μ) ∧
    ι ω₃ * ι ω₁ = -((dtQ * dh₂ - dth * dQ₂) • μ) ∧
    ι ω₁ * ι ω₂ = -((dtQ * dh₃ - dth * dQ₃) • μ) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_pureRing_wedge2.wedge2_eq_mu_of_unit_jac dt ω₁ ω₂ ω₃ dtQ dQ₁ dQ₂ dQ₃ dth dh₁ dh₂ dh₃ c₂₃ c₃₁ c₁₂ hQ hh hunit

theorem exists_unit_jac23_combo_of_smooth_curve {L A : Type u} [CommRing L] [CommRing A] [Algebra L A]
    {Q₂ h : MvPolynomial (Fin 4) L} (hQ₂ : Q₂.IsHomogeneous 2) (hh : h.IsHomogeneous 3)
    (k : Fin 4) (z : Fin 4 → A) (hzk : z k = 1)
    (hQ₂z : MvPolynomial.aeval z Q₂ = 0) (hhz : MvPolynomial.aeval z h = 0)
    (hSmooth : ∃ N : ℕ, (MvPolynomial.X k : MvPolynomial (Fin 4) L) ^ N ∈
      Ideal.span ({Q₂, h} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
        MvPolynomial.pderiv ab.1 Q₂ * MvPolynomial.pderiv ab.2 h -
        MvPolynomial.pderiv ab.2 Q₂ * MvPolynomial.pderiv ab.1 h)) :
    let dQ : Fin 4 → A := fun j => MvPolynomial.aeval z (MvPolynomial.pderiv j Q₂)
    let dh : Fin 4 → A := fun j => MvPolynomial.aeval z (MvPolynomial.pderiv j h)
    let i₁ := k.succAbove 0
    let i₂ := k.succAbove 1
    let i₃ := k.succAbove 2
    ∃ c₂₃ c₃₁ c₁₂ : A,
      c₂₃ * (dQ i₂ * dh i₃ - dQ i₃ * dh i₂) +
      c₃₁ * (dQ i₃ * dh i₁ - dQ i₁ * dh i₃) +
      c₁₂ * (dQ i₁ * dh i₂ - dQ i₂ * dh i₁) = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_pureRing_wedge2.exists_unit_jac23_combo_of_smooth_curve hQ₂ hh k z hzk hQ₂z hhz hSmooth

end FptGlobalOneForm


