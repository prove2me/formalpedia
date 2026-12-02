-- Prove2me | Definitions.hex_df.hex_3d.Def_HodgeComputerFPT_GlobalOneForm_AlgDefs
-- name    : HodgeComputerFPT_GlobalOneForm_AlgDefs
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:58:35.207226+00:00
-- url     : https://prove2.me/theorems/df3d9a9e-bab4-531c-8910-3468cdddce5f
-- title:
--   HodgeComputer definitions: GlobalOneForm AlgDefs
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_AlgDefs` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_02.hex_52.Def_HodgeComputerFPT_GlobalOneForm_BezoutianAPI
import Definitions.hex_58.hex_46.Def_HodgeComputerFormal_ExteriorAlgebraCompat
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

universe u

private lemma finsupp_degree_add {σ : Type*} (u v : σ →₀ ℕ) :
    (u + v).degree = u.degree + v.degree := by
  simp only [Finsupp.degree_eq_weight_one, map_add]

lemma homogeneousComponent_eq_self_of_isHomogeneous {R : Type*} [CommSemiring R]
    {n : ℕ} {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous n) :
    MvPolynomial.homogeneousComponent n p = p := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · by_contra hc
    have hne : p.coeff m ≠ 0 := fun h0 => hc h0.symm
    have hw := hp hne
    have hdeg : Finsupp.degree m = n := by
      change ∑ i ∈ m.support, m i = n
      rw [Finsupp.weight_apply] at hw
      simpa only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using hw
    exact h hdeg

def pairSetLt (d₀ : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range d₀) ×ˢ (Finset.range d₀)).filter (fun p => p.1 + p.2 < d₀)

lemma mem_pairSetLt_iff {d₀ : ℕ} {p : ℕ × ℕ} :
    p ∈ pairSetLt d₀ ↔ p.1 + p.2 < d₀ := by
  simp only [pairSetLt, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
lemma vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
lemma vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
lemma vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-- `MvPolynomial.map` commutes with `linChangeHom`. -/
lemma map_linChangeHom {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (linChangeHom M P) =
      linChangeHom (M.map φ) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | mul_X u i hu =>
    simp only [map_mul, MvPolynomial.map_X, hu, linChangeHom_X, map_sum, MvPolynomial.map_C,
      Matrix.map_apply]

/-- `linChangeHom` preserves homogeneity of any degree `d`. -/
lemma isHomogeneous_linChangeHom {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) {d : ℕ} {P : MvPolynomial (Fin n) R}
    (hP : P.IsHomogeneous d) : (linChangeHom M P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hm_deg := hP (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, linChangeHom_C, Finsupp.prod, map_prod]
  have hC : (MvPolynomial.C (P.coeff m) : MvPolynomial (Fin n) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hlin : ∀ i : Fin n, (linChangeHom M (MvPolynomial.X i)).IsHomogeneous 1 := fun i => by
    rw [linChangeHom_X]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ (M i j)).mul (MvPolynomial.isHomogeneous_X R j)
  have hprod : (∏ i ∈ m.support, linChangeHom M (MvPolynomial.X i ^ m i)).IsHomogeneous
      (∑ i ∈ m.support, m i) := by
    have h := MvPolynomial.IsHomogeneous.prod m.support
      (fun i => linChangeHom M (MvPolynomial.X i ^ m i)) (fun i => m i)
      (fun i _ => by rw [map_pow]; simpa using (hlin i).pow (m i))
    exact h
  have hsum_eq : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hm_deg
  rw [hsum_eq] at hprod
  simpa [zero_add] using hC.mul hprod

theorem exists_homog_comb_of_mem_span_deg23 {L : Type*} [CommRing L]
    {F G H : MvPolynomial (Fin 4) L} {m : ℕ}
    (hF : F.IsHomogeneous 2) (hG : G.IsHomogeneous 3) (hH : H.IsHomogeneous m) (hm : 3 ≤ m)
    (hmem : H ∈ Ideal.span ({F, G} : Set (MvPolynomial (Fin 4) L))) :
    ∃ B₀ B₁ : MvPolynomial (Fin 4) L,
      B₀.IsHomogeneous (m - 2) ∧ B₁.IsHomogeneous (m - 3) ∧ H = B₀ * F + B₁ * G := by
  rw [Ideal.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  refine ⟨MvPolynomial.homogeneousComponent (m - 2) a, MvPolynomial.homogeneousComponent (m - 3) b,
    MvPolynomial.homogeneousComponent_isHomogeneous _ _,
    MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hHc : MvPolynomial.homogeneousComponent m H = H :=
    homogeneousComponent_eq_self_of_isHomogeneous hH
  rw [← hHc, ← hab, map_add]
  ext e
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_homogeneousComponent,
    MvPolynomial.coeff_homogeneousComponent]
  congr 1
  · split_ifs with hme
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hF0 : F.coeff uv.2 = 0
      · simp [hF0]
      · have hdeg2 : uv.2.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hF hF0
        have htot : uv.1.degree + uv.2.degree = m := by rw [← finsupp_degree_add, huv]; exact hme
        rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by omega)]
    · symm; rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hF0 : F.coeff uv.2 = 0
      · simp [hF0]
      · rw [MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hw
        · exfalso; apply hme
          have hdeg2 : uv.2.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hF hF0
          have htot : uv.1.degree + uv.2.degree = e.degree := by rw [← finsupp_degree_add, huv]
          omega
        · simp
  · split_ifs with hme
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hG0 : G.coeff uv.2 = 0
      · simp [hG0]
      · have hdeg3 : uv.2.degree = 3 := by rw [Finsupp.degree_eq_weight_one]; exact hG hG0
        have htot : uv.1.degree + uv.2.degree = m := by rw [← finsupp_degree_add, huv]; exact hme
        rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by omega)]
    · symm; rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hG0 : G.coeff uv.2 = 0
      · simp [hG0]
      · rw [MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hw
        · exfalso; apply hme
          have hdeg3 : uv.2.degree = 3 := by rw [Finsupp.degree_eq_weight_one]; exact hG hG0
          have htot : uv.1.degree + uv.2.degree = e.degree := by rw [← finsupp_degree_add, huv]
          omega
        · simp

/-- Bundled curve-projection elimination helpers (Part 3B Blocks 1–3) used by Part 3D. -/
structure ElimHelperBundle : Prop where
  isHomogeneous_of_mul_eq_homogeneous : ∀ {R : Type u} [CommRing R] [IsDomain R]
    {d n : ℕ} {F q : MvPolynomial (Fin 4) R}, F ≠ 0 → F.IsHomogeneous d →
    (q * F).IsHomogeneous n → d ≤ n → q.IsHomogeneous (n - d)
  isHomogeneous_of_dvd_homogeneous : ∀ {κ : Type u} [Field κ] {d : ℕ} {F P : MvPolynomial (Fin 4) κ},
    F ≠ 0 → F.IsHomogeneous d → ¬ IsUnit P → P ∣ F →
    ∃ dP : ℕ, 1 ≤ dP ∧ dP ≤ d ∧ P.IsHomogeneous dP
  special_fiber_no_surface_factor_of_relPrime_deg23 :
    ∀ {D L : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
      [Field L] [Algebra D L] [IsFractionRing D L]
      {F G : MvPolynomial (Fin 4) L},
      F.IsHomogeneous 2 → G.IsHomogeneous 3 → F ≠ 0 → G ≠ 0 → IsRelPrime F G →
      ∀ {F₀ : MvPolynomial (Fin 4) (IsLocalRing.ResidueField D)},
      F₀.IsHomogeneous 2 → F₀ ≠ 0 →
      ∀ (P : MvPolynomial (Fin 4) (IsLocalRing.ResidueField D)),
      Prime P → P ∣ F₀ →
      let I_L := Ideal.span ({F, G} : Set (MvPolynomial (Fin 4) L))
      let J_D := I_L.comap (MvPolynomial.map (algebraMap D L))
      let I_0 := Ideal.map (MvPolynomial.map (IsLocalRing.residue D)) J_D
      ¬ (I_0 ≤ Ideal.span ({P} : Set _))
  nakayama_deg_4N_lift :
    ∀ {D : Type u} [CommRing D] [IsLocalRing D]
      (J_D : Ideal (MvPolynomial (Fin 4) D)),
      (∀ g ∈ J_D, ∀ d : ℕ, MvPolynomial.homogeneousComponent d g ∈ J_D) →
      (∀ j : Fin 4, ∃ N : ℕ,
        (MvPolynomial.X j : MvPolynomial (Fin 4) (IsLocalRing.ResidueField D)) ^ N ∈
          Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set _) ⊔
            Ideal.map (MvPolynomial.map (IsLocalRing.residue D)) J_D) →
      ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ f : MvPolynomial (Fin 4) D, f.IsHomogeneous d₀ →
        ∃ p q : MvPolynomial (Fin 4) D,
          p.IsHomogeneous (d₀ - 1) ∧ q.IsHomogeneous (d₀ - 1) ∧
          f - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ J_D
  homog_monic_H2_H3_of_nakayama :
    ∀ {D : Type u} [CommRing D]
      (J_D : Ideal (MvPolynomial (Fin 4) D)) {d₀ : ℕ}, 1 ≤ d₀ →
      (∀ f : MvPolynomial (Fin 4) D, f.IsHomogeneous d₀ →
        ∃ p q : MvPolynomial (Fin 4) D,
          p.IsHomogeneous (d₀ - 1) ∧ q.IsHomogeneous (d₀ - 1) ∧
          f - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ J_D) →
      let m := (pairSetLt d₀).card
      1 ≤ m ∧
      (∃ H₂ : MvPolynomial (Fin 4) D, H₂ ∈ J_D ∧ H₂.IsHomogeneous m ∧
        (∀ e ∈ H₂.support, e 3 = 0) ∧ H₂.coeff (Finsupp.single 2 m) = 1) ∧
      (∃ H₃ : MvPolynomial (Fin 4) D, H₃ ∈ J_D ∧ H₃.IsHomogeneous m ∧
        (∀ e ∈ H₃.support, e 2 = 0) ∧ H₃.coeff (Finsupp.single 3 m) = 1)

/-- Bundled unit Jacobian and reduced Artinian CRT trace decomposition (Part 3B Block 4). -/
structure Jac23CrtBundle : Prop where
  isUnit_jac23_in_affine_quot :
    ∀ {L F : Type u} [Field L] [CharZero L]
      [Field F] [Algebra L F] [Algebra (Polynomial L) F] [IsScalarTower L (Polynomial L) F]
      [IsFractionRing (Polynomial L) F]
      {d₁ d₂ : ℕ} {Q₂ h : MvPolynomial (Fin 4) L},
      Q₂.IsHomogeneous d₁ → h.IsHomogeneous d₂ →
      (∃ N : ℕ, (MvPolynomial.X 0 : MvPolynomial (Fin 4) L) ^ N ∈
        Ideal.span ({Q₂, h} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
          MvPolynomial.pderiv ab.1 Q₂ * MvPolynomial.pderiv ab.2 h -
          MvPolynomial.pderiv ab.2 Q₂ * MvPolynomial.pderiv ab.1 h)) →
      (let z : F := algebraMap (Polynomial L) F Polynomial.X
       let dehom : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
         MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
           ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
       FiniteDimensional F (MvPolynomial (Fin 2) F ⧸
         Ideal.span (Set.range ![dehom Q₂, dehom h]))) →
      let z : F := algebraMap (Polynomial L) F Polynomial.X
      let dehom : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
          ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
      let f : Fin 2 → MvPolynomial (Fin 2) F := ![dehom Q₂, dehom h]
      IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f))
        (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (f i)).det)
  isReduced_and_crt_of_unit_jac23 :
    ∀ {F : Type u} [Field F]
      {f : Fin 2 → MvPolynomial (Fin 2) F}
      {p : Fin 2 → Polynomial F}, (∀ i, (p i).Monic) → (∀ i, 0 < (p i).natDegree) →
      ∀ (U : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) F)),
      (∀ i : Fin 2, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin 2, U i j * f j) →
      IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f))
        (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det) →
      let A := MvPolynomial (Fin 2) F ⧸ Ideal.span (Set.range f)
      IsReduced A ∧ IsArtinianRing A ∧ Finite (MaximalSpectrum A) ∧
        (∀ (x : A) [Fintype (MaximalSpectrum A)],
          Algebra.trace F A x =
            ∑ 𝔪 : MaximalSpectrum A, Algebra.trace F (A ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal x))

/-- Bundled pure-ring 2-form wedge identities on smooth complete intersections (Part 3F). -/
structure PureRingWedgeBundle : Prop where
  wedge2_eq_mu_of_unit_jac :
    ∀ {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
      (dt ω₁ ω₂ ω₃ : KaehlerDifferential K A)
      (dtQ dQ₁ dQ₂ dQ₃ dth dh₁ dh₂ dh₃ c₂₃ c₃₁ c₁₂ : A),
      dtQ • dt + dQ₁ • ω₁ + dQ₂ • ω₂ + dQ₃ • ω₃ = 0 →
      dth • dt + dh₁ • ω₁ + dh₂ • ω₂ + dh₃ • ω₃ = 0 →
      c₂₃ * (dQ₂ * dh₃ - dQ₃ * dh₂) + c₃₁ * (dQ₃ * dh₁ - dQ₁ * dh₃) +
        c₁₂ * (dQ₁ * dh₂ - dQ₂ * dh₁) = 1 →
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
      ι ω₁ * ι ω₂ = -((dtQ * dh₃ - dth * dQ₃) • μ)
  exists_unit_jac23_combo_of_smooth_curve :
    ∀ {L A : Type u} [CommRing L] [CommRing A] [Algebra L A]
      {Q₂ h : MvPolynomial (Fin 4) L}, Q₂.IsHomogeneous 2 → h.IsHomogeneous 3 →
      ∀ (k : Fin 4) (z : Fin 4 → A), z k = 1 →
      MvPolynomial.aeval z Q₂ = 0 → MvPolynomial.aeval z h = 0 →
      (∃ N : ℕ, (MvPolynomial.X k : MvPolynomial (Fin 4) L) ^ N ∈
        Ideal.span ({Q₂, h} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
          MvPolynomial.pderiv ab.1 Q₂ * MvPolynomial.pderiv ab.2 h -
          MvPolynomial.pderiv ab.2 Q₂ * MvPolynomial.pderiv ab.1 h)) →
      let dQ : Fin 4 → A := fun j => MvPolynomial.aeval z (MvPolynomial.pderiv j Q₂)
      let dh : Fin 4 → A := fun j => MvPolynomial.aeval z (MvPolynomial.pderiv j h)
      let i₁ := k.succAbove 0
      let i₂ := k.succAbove 1
      let i₃ := k.succAbove 2
      ∃ c₂₃ c₃₁ c₁₂ : A,
        c₂₃ * (dQ i₂ * dh i₃ - dQ i₃ * dh i₂) +
        c₃₁ * (dQ i₃ * dh i₁ - dQ i₁ * dh i₃) +
        c₁₂ * (dQ i₁ * dh i₂ - dQ i₂ * dh i₁) = 1

end FptGlobalOneForm


