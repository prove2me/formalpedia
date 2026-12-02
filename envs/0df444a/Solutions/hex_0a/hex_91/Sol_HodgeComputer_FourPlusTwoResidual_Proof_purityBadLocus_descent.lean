-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityBadLocus_descent
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:23:19.754002+00:00
-- url     : https://prove2.me/submissions/213b24b5-6415-42ea-8fda-fcf90b33c7e6

import Definitions.hex_16.hex_d7.Def_HodgeComputerFPT_PurityBadLocus_Core

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed FptNormContactMap

namespace FptPurityBadLocus

section HomogToolkit

/-- Total degree of an exponent vector `e : Fin 4 →₀ ℕ`. -/
private def exp4Deg (e : Fin 4 →₀ ℕ) : ℕ := e 0 + e 1 + e 2 + e 3

private lemma finsupp_degree_eq_exp4Deg (e : Fin 4 →₀ ℕ) : e.degree = exp4Deg e := by
  change ∑ i ∈ e.support, e i = e 0 + e 1 + e 2 + e 3
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_four]

private lemma weight_one_eq_exp4Deg (e : Fin 4 →₀ ℕ) : Finsupp.weight 1 e = exp4Deg e := by
  change (Finsupp.weight (fun _ => 1)) e = exp4Deg e
  rw [← Finsupp.degree_eq_weight_one, finsupp_degree_eq_exp4Deg]

private lemma isHomogeneous_iff_exp4Deg {R : Type*} [CommSemiring R] {p : MvPolynomial (Fin 4) R}
    {d : ℕ} : p.IsHomogeneous d ↔ ∀ e : Fin 4 →₀ ℕ, p.coeff e ≠ 0 → exp4Deg e = d := by
  constructor
  · intro hp e he
    have h : Finsupp.weight 1 e = d := hp he
    rwa [← weight_one_eq_exp4Deg]
  · intro h e he
    change Finsupp.weight 1 e = d
    rw [weight_one_eq_exp4Deg]
    exact h e he

/-- Build an exponent vector `Fin 4 →₀ ℕ` from a 4-tuple `(a, b, c, d)`. -/
private def mkExp4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

@[simp] private lemma mkExp4_apply_0 (a b c d : ℕ) : mkExp4 a b c d 0 = a := by
  simp [mkExp4]
@[simp] private lemma mkExp4_apply_1 (a b c d : ℕ) : mkExp4 a b c d 1 = b := by
  simp [mkExp4]
@[simp] private lemma mkExp4_apply_2 (a b c d : ℕ) : mkExp4 a b c d 2 = c := by
  simp [mkExp4]
@[simp] private lemma mkExp4_apply_3 (a b c d : ℕ) : mkExp4 a b c d 3 = d := by
  simp [mkExp4]

private lemma mkExp4_eta (e : Fin 4 →₀ ℕ) : mkExp4 (e 0) (e 1) (e 2) (e 3) = e := by
  ext i; fin_cases i <;> simp

private lemma exp4Deg_mkExp4 (a b c d : ℕ) : exp4Deg (mkExp4 a b c d) = a + b + c + d := by
  simp [exp4Deg]

/-- Explicit `Finset` of degree-`D` exponents in 2 variables `(a, b)` with `a + b = D`. -/
private def exp2Finset (D : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (D + 1)).image (fun a => (a, D - a))

private lemma card_exp2Finset (D : ℕ) : (exp2Finset D).card = D + 1 := by
  rw [exp2Finset, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_range]

private lemma mem_exp2Finset {D : ℕ} {p : ℕ × ℕ} :
    p ∈ exp2Finset D ↔ p.1 + p.2 = D := by
  simp only [exp2Finset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; dsimp; omega
  · intro h; exact ⟨p.1, by omega, Prod.ext rfl (by omega)⟩

/-- Explicit `Finset` of degree-`D` exponents in 3 variables `(a, b, c)` with `a + b + c = D`. -/
private def exp3Finset (D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (D + 1)).biUnion fun a =>
    (exp2Finset (D - a)).image (fun bc => (a, bc.1, bc.2))

private lemma mem_exp3Finset {D : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ exp3Finset D ↔ t.1 + t.2.1 + t.2.2 = D := by
  simp only [exp3Finset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_exp2Finset]
  constructor
  · rintro ⟨a, ha, ⟨b, c⟩, hbc, rfl⟩; dsimp at hbc ⊢; omega
  · intro h
    exact ⟨t.1, by omega, (t.2.1, t.2.2), by dsimp; omega, by rcases t with ⟨a, b, c⟩; rfl⟩

private lemma card_exp3Finset (D : ℕ) : (exp3Finset D).card = Nat.choose (D + 2) 2 := by
  induction D with
  | zero =>
    have h : exp3Finset 0 = {(0, 0, 0)} := by
      ext ⟨a, b, c⟩; simp only [mem_exp3Finset, Finset.mem_singleton, Prod.mk.injEq]; omega
    rw [h]; simp
  | succ D ih =>
    let f0 : ℕ × ℕ → ℕ × ℕ × ℕ := fun bc => (0, bc.1, bc.2)
    let fS : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.1 + 1, t.2.1, t.2.2)
    have hf0_inj : Function.Injective f0 := fun p₁ p₂ h =>
      Prod.ext (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2) h)
    have hfS_inj : Function.Injective fS := fun t₁ t₂ h => by
      rcases t₁ with ⟨a₁, b₁, c₁⟩; rcases t₂ with ⟨a₂, b₂, c₂⟩
      have h1 : a₁ + 1 = a₂ + 1 := congrArg Prod.fst h
      have h2 : b₁ = b₂ := congrArg (fun t => t.2.1) h
      have h3 : c₁ = c₂ := congrArg (fun t => t.2.2) h
      exact Prod.ext (by omega) (Prod.ext h2 h3)
    have hsplit : exp3Finset (D + 1) = (exp2Finset (D + 1)).image f0 ∪ (exp3Finset D).image fS := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_union, Finset.mem_image, mem_exp3Finset, mem_exp2Finset, f0, fS,
        Prod.mk.injEq]
      constructor
      · intro h
        by_cases ha : a = 0
        · left; exact ⟨(b, c), by dsimp; omega, ha.symm, rfl, rfl⟩
        · right; exact ⟨(a - 1, b, c), by dsimp; omega, by omega, rfl, rfl⟩
      · rintro (⟨⟨b', c'⟩, hbc, ha, hb, hc⟩ | ⟨⟨a', b', c'⟩, habc, ha, hb, hc⟩)
        · subst ha hb hc; dsimp at hbc ⊢; omega
        · subst hb hc; dsimp at habc ⊢; omega
    have hdisj : Disjoint ((exp2Finset (D + 1)).image f0) ((exp3Finset D).image fS) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_image, f0, fS] at ht1 ht2
      rcases ht1 with ⟨_, _, rfl⟩
      rcases ht2 with ⟨⟨a', _, _⟩, _, h⟩
      exact Nat.succ_ne_zero a' (congrArg Prod.fst h)
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hf0_inj, Finset.card_image_of_injective _ hfS_inj,
      card_exp2Finset, ih, show D + 1 + 2 = (D + 2) + 1 by omega]
    rw [Nat.choose_succ_succ (D + 2) 1, Nat.choose_one_right]

/-- Explicit `Finset` of degree-`D` exponents `Fin 4 →₀ ℕ`. -/
private def exp4Finset (D : ℕ) : Finset (Fin 4 →₀ ℕ) :=
  (Finset.range (D + 1)).biUnion fun a =>
    (exp3Finset (D - a)).image (fun t => mkExp4 a t.1 t.2.1 t.2.2)

private lemma mem_exp4Finset {D : ℕ} {e : Fin 4 →₀ ℕ} :
    e ∈ exp4Finset D ↔ exp4Deg e = D := by
  simp only [exp4Finset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_exp3Finset]
  constructor
  · rintro ⟨a, ha, ⟨b, c, d⟩, hbcd, rfl⟩
    dsimp only at hbcd ⊢
    rw [exp4Deg_mkExp4]; omega
  · intro h
    refine ⟨e 0, by unfold exp4Deg at h; omega, (e 1, e 2, e 3), ?_, mkExp4_eta e⟩
    dsimp only; unfold exp4Deg at h; omega

private lemma card_exp4Finset (D : ℕ) : (exp4Finset D).card = Nat.choose (D + 3) 3 := by
  induction D with
  | zero =>
    have h : exp4Finset 0 = {0} := by
      ext e
      simp only [mem_exp4Finset, Finset.mem_singleton, exp4Deg]
      constructor
      · intro he; ext i; fin_cases i <;> simp <;> omega
      · rintro rfl; simp
    rw [h]; simp
  | succ D ih =>
    let f0 : ℕ × ℕ × ℕ → (Fin 4 →₀ ℕ) := fun t => mkExp4 0 t.1 t.2.1 t.2.2
    let fS : (Fin 4 →₀ ℕ) → (Fin 4 →₀ ℕ) := fun e => e + Finsupp.single 0 1
    have hf0_inj : Function.Injective f0 := fun t₁ t₂ h => by
      have h1 := congrArg (fun e : Fin 4 →₀ ℕ => e 1) h
      have h2 := congrArg (fun e : Fin 4 →₀ ℕ => e 2) h
      have h3 := congrArg (fun e : Fin 4 →₀ ℕ => e 3) h
      simp only [f0, mkExp4_apply_1, mkExp4_apply_2, mkExp4_apply_3] at h1 h2 h3
      exact Prod.ext h1 (Prod.ext h2 h3)
    have hfS_inj : Function.Injective fS := fun _ _ h => add_right_cancel h
    have hsplit : exp4Finset (D + 1) = (exp3Finset (D + 1)).image f0 ∪ (exp4Finset D).image fS := by
      ext e
      simp only [Finset.mem_union, Finset.mem_image, mem_exp4Finset, mem_exp3Finset, f0, fS]
      constructor
      · intro h
        by_cases h0 : e 0 = 0
        · left
          refine ⟨(e 1, e 2, e 3), ?_, ?_⟩
          · dsimp only; unfold exp4Deg at h; omega
          · rw [← h0]; exact mkExp4_eta e
        · right
          let e' := mkExp4 (e 0 - 1) (e 1) (e 2) (e 3)
          refine ⟨e', ?_, ?_⟩
          · rw [exp4Deg_mkExp4]; unfold exp4Deg at h; omega
          · ext i
            fin_cases i
            · simp [e']; omega
            · simp [e']
            · simp [e']
            · simp [e']
      · rintro (⟨⟨b, c, d⟩, hbcd, rfl⟩ | ⟨e', he', rfl⟩)
        · dsimp only at hbcd ⊢; rw [exp4Deg_mkExp4]; omega
        · unfold exp4Deg at he' ⊢
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          have h1 : (Finsupp.single (0 : Fin 4) 1) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
          have h2 : (Finsupp.single (0 : Fin 4) 1) 2 = 0 := Finsupp.single_eq_of_ne (by decide)
          have h3 : (Finsupp.single (0 : Fin 4) 1) 3 = 0 := Finsupp.single_eq_of_ne (by decide)
          omega
    have hdisj : Disjoint ((exp3Finset (D + 1)).image f0) ((exp4Finset D).image fS) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_image, f0, fS] at he1 he2
      rcases he1 with ⟨_, _, rfl⟩
      rcases he2 with ⟨e', _, h⟩
      have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, mkExp4_apply_0] at h0
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hf0_inj, Finset.card_image_of_injective _ hfS_inj,
      card_exp3Finset, ih, show D + 1 + 3 = (D + 3) + 1 by omega,
      show D + 1 + 2 = D + 3 by omega]
    rw [Nat.choose_succ_succ (D + 3) 2]

/-- Monomial basis of `MvPolynomial.homogeneousSubmodule (Fin 4) R D` indexed by `exp4Finset D`. -/
private def homogBasis (R : Type*) [CommRing R] (D : ℕ) :
    Module.Basis (exp4Finset D) R (MvPolynomial.homogeneousSubmodule (Fin 4) R D) :=
  Module.Basis.ofEquivFun
    { toFun := fun P e => P.1.coeff e.1
      map_add' := fun P Q => by ext e; simp
      map_smul' := fun r P => by ext e; simp
      invFun := fun f =>
        ⟨∑ e : exp4Finset D, MvPolynomial.monomial e.1 (f e), by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          apply MvPolynomial.IsHomogeneous.sum
          intro e _
          rw [isHomogeneous_iff_exp4Deg]
          intro m hm
          rw [MvPolynomial.coeff_monomial] at hm
          split_ifs at hm with hme
          · subst hme; exact mem_exp4Finset.mp e.2
          · exact absurd rfl hm⟩
      left_inv := fun P => by
        apply Subtype.ext
        ext m
        change (∑ e : exp4Finset D, MvPolynomial.monomial e.1 (P.1.coeff e.1)).coeff m = P.1.coeff m
        rw [MvPolynomial.coeff_sum]
        by_cases hm : m ∈ exp4Finset D
        · rw [Finset.sum_eq_single (⟨m, hm⟩ : exp4Finset D)]
          · simp
          · intro e _ hne
            have hne' : e.1 ≠ m := fun h => hne (Subtype.ext h)
            simp [MvPolynomial.coeff_monomial, hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [Finset.sum_eq_zero]
          · symm; by_contra hne
            exact hm (mem_exp4Finset.mpr ((isHomogeneous_iff_exp4Deg.mp
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mp P.2)) m hne))
          · intro e _
            have hne' : e.1 ≠ m := fun h => hm (h ▸ e.2)
            simp [MvPolynomial.coeff_monomial, hne']
      right_inv := fun f => by
        ext e
        change (∑ e' : exp4Finset D, MvPolynomial.monomial e'.1 (f e')).coeff e.1 = f e
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
        · simp
        · intro e' _ hne
          have hne' : e'.1 ≠ e.1 := fun h => hne (Subtype.ext h)
          simp [MvPolynomial.coeff_monomial, hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot }

private lemma finrank_homogeneousSubmodule (k : Type*) [Field k] (D : ℕ) :
    Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 4) k D) = Nat.choose (D + 3) 3 := by
  rw [Module.finrank_eq_card_basis (homogBasis k D), Fintype.card_coe, card_exp4Finset]

private lemma six_mul_choose_three (n : ℕ) :
    6 * Nat.choose (n + 3) 3 = (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h2 : ∀ m : ℕ, 2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 1) := by
      intro m; induction m with
      | zero => decide
      | succ m ihm =>
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
        linarith
    have h2n := h2 (n + 1)
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.choose_succ_succ]
    linarith

/-- Homogeneous component of a product with a homogeneous factor `Q` of degree `d`. -/
private lemma homogeneousComponent_mul_of_homog {R : Type*} [CommRing R]
    {A Q : MvPolynomial (Fin 4) R} {D d : ℕ} (hQ : Q.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent D (A * Q) =
      if d ≤ D then MvPolynomial.homogeneousComponent (D - d) A * Q else 0 := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hdeg hd hd
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hQ0 : Q.coeff uv.2 = 0
    · simp [hQ0]
    · have h2 : exp4Deg uv.2 = d := isHomogeneous_iff_exp4Deg.mp hQ uv.2 hQ0
      have he : exp4Deg e = D := by rw [← finsupp_degree_eq_exp4Deg]; exact hdeg
      have h1 : uv.1.degree = D - d := by
        rw [finsupp_degree_eq_exp4Deg]
        have hsum : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
          simp only [exp4Deg, Finsupp.add_apply]; omega
        rw [huv] at hsum; omega
      simp only [MvPolynomial.coeff_homogeneousComponent, h1, ↓reduceIte]
  · simp only [MvPolynomial.coeff_zero]
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hQ0 : Q.coeff uv.2 = 0
    · simp [hQ0]
    · exfalso
      have h2 : exp4Deg uv.2 = d := isHomogeneous_iff_exp4Deg.mp hQ uv.2 hQ0
      have he : exp4Deg e = D := by rw [← finsupp_degree_eq_exp4Deg]; exact hdeg
      have hsum : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
        simp only [exp4Deg, Finsupp.add_apply]; omega
      rw [huv] at hsum; omega
  · symm
    have hhom : (MvPolynomial.homogeneousComponent (D - d) A * Q).IsHomogeneous D := by
      have h1 := (MvPolynomial.homogeneousComponent_isHomogeneous (D - d) A).mul hQ
      rwa [Nat.sub_add_cancel hd] at h1
    by_contra hne
    have he : exp4Deg e = D := isHomogeneous_iff_exp4Deg.mp hhom e hne
    exact hdeg (by rw [finsupp_degree_eq_exp4Deg]; exact he)
  · simp

private lemma homog_mem_span_pair_iff {R : Type*} [CommRing R]
    {P Q h : MvPolynomial (Fin 4) R} {D : ℕ}
    (hP : P.IsHomogeneous D) (hQ : Q.IsHomogeneous 2) (hh : h.IsHomogeneous 3) :
    P ∈ Ideal.span ({Q, h} : Set (MvPolynomial (Fin 4) R)) ↔
      ∃ A B : MvPolynomial (Fin 4) R,
        A.IsHomogeneous (D - 2) ∧ B.IsHomogeneous (D - 3) ∧ P = A * Q + B * h := by
  constructor
  · intro hmem
    rw [Ideal.mem_span_pair] at hmem
    obtain ⟨A₀, B₀, hAB⟩ := hmem
    have hcomp : P = MvPolynomial.homogeneousComponent D (A₀ * Q) +
        MvPolynomial.homogeneousComponent D (B₀ * h) := by
      have h1 := congrArg (MvPolynomial.homogeneousComponent D) hAB.symm
      rwa [MvPolynomial.homogeneousComponent_eq_self hP, map_add] at h1
    rw [homogeneousComponent_mul_of_homog hQ, homogeneousComponent_mul_of_homog hh] at hcomp
    split_ifs at hcomp with h2 h3 h3
    · exact ⟨MvPolynomial.homogeneousComponent (D - 2) A₀,
        MvPolynomial.homogeneousComponent (D - 3) B₀,
        MvPolynomial.homogeneousComponent_isHomogeneous _ _,
        MvPolynomial.homogeneousComponent_isHomogeneous _ _, hcomp⟩
    · refine ⟨MvPolynomial.homogeneousComponent (D - 2) A₀, 0,
        MvPolynomial.homogeneousComponent_isHomogeneous _ _,
        MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
      simpa using hcomp
    · omega
    · refine ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _,
        MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
      simpa using hcomp
  · rintro ⟨A, B, _, _, rfl⟩
    rw [Ideal.mem_span_pair]
    exact ⟨A, B, rfl⟩

/-- Any divisor of a nonzero homogeneous polynomial over an integral domain is homogeneous. -/
private lemma isHomogeneous_of_dvd_homog {R : Type*} [CommRing R] [IsDomain R]
    {p g : MvPolynomial (Fin 4) R} {m : ℕ}
    (hg : g.IsHomogeneous m) (hg0 : g ≠ 0) (hdvd : p ∣ g) :
    ∃ e : ℕ, p.IsHomogeneous e := by
  classical
  obtain ⟨r, rfl⟩ := hdvd
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hg0
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hg0
  let Dp : Finset ℕ := p.support.image exp4Deg
  let Dr : Finset ℕ := r.support.image exp4Deg
  have hDp : Dp.Nonempty := (MvPolynomial.support_nonempty.mpr hp0).image exp4Deg
  have hDr : Dr.Nonempty := (MvPolynomial.support_nonempty.mpr hr0).image exp4Deg
  let pMin := Dp.min' hDp
  let pMax := Dp.max' hDp
  let rMin := Dr.min' hDr
  let rMax := Dr.max' hDr
  have hcomp_ne : ∀ {f : MvPolynomial (Fin 4) R} {d : ℕ},
      d ∈ f.support.image exp4Deg → MvPolynomial.homogeneousComponent d f ≠ 0 := by
    intro f d hd
    rcases Finset.mem_image.mp hd with ⟨e, he, rfl⟩
    intro h0
    have hc := congrArg (fun q : MvPolynomial (Fin 4) R => q.coeff e) h0
    simp only [MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_exp4Deg, ↓reduceIte,
      MvPolynomial.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp he hc
  have hmin_le : ∀ {f : MvPolynomial (Fin 4) R} (hf : (f.support.image exp4Deg).Nonempty)
      {e : Fin 4 →₀ ℕ}, f.coeff e ≠ 0 → (f.support.image exp4Deg).min' hf ≤ exp4Deg e :=
    fun hf _ he => Finset.min'_le _ _ (Finset.mem_image_of_mem exp4Deg (MvPolynomial.mem_support_iff.mpr he))
  have hle_max : ∀ {f : MvPolynomial (Fin 4) R} (hf : (f.support.image exp4Deg).Nonempty)
      {e : Fin 4 →₀ ℕ}, f.coeff e ≠ 0 → exp4Deg e ≤ (f.support.image exp4Deg).max' hf :=
    fun hf _ he => Finset.le_max' _ _ (Finset.mem_image_of_mem exp4Deg (MvPolynomial.mem_support_iff.mpr he))
  have hmin_eq : MvPolynomial.homogeneousComponent (pMin + rMin) (p * r) =
      MvPolynomial.homogeneousComponent pMin p * MvPolynomial.homogeneousComponent rMin r := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    split_ifs with hdeg
    · refine Finset.sum_congr rfl fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hp1 : p.coeff uv.1 = 0
      · simp [hp1, MvPolynomial.coeff_homogeneousComponent]
      · by_cases hr1 : r.coeff uv.2 = 0
        · simp [hr1, MvPolynomial.coeff_homogeneousComponent]
        · have h1 : pMin ≤ exp4Deg uv.1 := hmin_le hDp hp1
          have h2 : rMin ≤ exp4Deg uv.2 := hmin_le hDr hr1
          have hsum : exp4Deg uv.1 + exp4Deg uv.2 = pMin + rMin := by
            have ha : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
              simp only [exp4Deg, Finsupp.add_apply]; omega
            rw [huv, ← finsupp_degree_eq_exp4Deg] at ha; omega
          have hu1 : uv.1.degree = pMin := by rw [finsupp_degree_eq_exp4Deg]; omega
          have hu2 : uv.2.degree = rMin := by rw [finsupp_degree_eq_exp4Deg]; omega
          simp only [MvPolynomial.coeff_homogeneousComponent, hu1, hu2, ↓reduceIte]
    · symm
      refine Finset.sum_eq_zero fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      simp only [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hu1 hu2
      · exfalso; apply hdeg
        rw [finsupp_degree_eq_exp4Deg] at hu1 hu2 ⊢
        have ha : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
          simp only [exp4Deg, Finsupp.add_apply]; omega
        rw [huv] at ha; omega
      · simp
      · simp
      · simp
  have hmax_eq : MvPolynomial.homogeneousComponent (pMax + rMax) (p * r) =
      MvPolynomial.homogeneousComponent pMax p * MvPolynomial.homogeneousComponent rMax r := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    split_ifs with hdeg
    · refine Finset.sum_congr rfl fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hp1 : p.coeff uv.1 = 0
      · simp [hp1, MvPolynomial.coeff_homogeneousComponent]
      · by_cases hr1 : r.coeff uv.2 = 0
        · simp [hr1, MvPolynomial.coeff_homogeneousComponent]
        · have h1 : exp4Deg uv.1 ≤ pMax := hle_max hDp hp1
          have h2 : exp4Deg uv.2 ≤ rMax := hle_max hDr hr1
          have hsum : exp4Deg uv.1 + exp4Deg uv.2 = pMax + rMax := by
            have ha : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
              simp only [exp4Deg, Finsupp.add_apply]; omega
            rw [huv, ← finsupp_degree_eq_exp4Deg] at ha; omega
          have hu1 : uv.1.degree = pMax := by rw [finsupp_degree_eq_exp4Deg]; omega
          have hu2 : uv.2.degree = rMax := by rw [finsupp_degree_eq_exp4Deg]; omega
          simp only [MvPolynomial.coeff_homogeneousComponent, hu1, hu2, ↓reduceIte]
    · symm
      refine Finset.sum_eq_zero fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      simp only [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hu1 hu2
      · exfalso; apply hdeg
        rw [finsupp_degree_eq_exp4Deg] at hu1 hu2 ⊢
        have ha : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
          simp only [exp4Deg, Finsupp.add_apply]; omega
        rw [huv] at ha; omega
      · simp
      · simp
      · simp
  have hmin_ne : MvPolynomial.homogeneousComponent (pMin + rMin) (p * r) ≠ 0 := by
    rw [hmin_eq]
    exact mul_ne_zero (hcomp_ne (Finset.min'_mem Dp hDp)) (hcomp_ne (Finset.min'_mem Dr hDr))
  have hmax_ne : MvPolynomial.homogeneousComponent (pMax + rMax) (p * r) ≠ 0 := by
    rw [hmax_eq]
    exact mul_ne_zero (hcomp_ne (Finset.max'_mem Dp hDp)) (hcomp_ne (Finset.max'_mem Dr hDr))
  have hmin_m : pMin + rMin = m := by
    by_contra hne
    have h0 := MvPolynomial.homogeneousComponent_of_mem (m := pMin + rMin) (n := m)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hg)
    simp only [hne, ↓reduceIte] at h0
    exact hmin_ne h0
  have hmax_m : pMax + rMax = m := by
    by_contra hne
    have h0 := MvPolynomial.homogeneousComponent_of_mem (m := pMax + rMax) (n := m)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hg)
    simp only [hne, ↓reduceIte] at h0
    exact hmax_ne h0
  have hp_le : pMin ≤ pMax := Finset.min'_le Dp pMax (Finset.max'_mem Dp hDp)
  have hr_le : rMin ≤ rMax := Finset.min'_le Dr rMax (Finset.max'_mem Dr hDr)
  have hp_eq : pMin = pMax := by omega
  refine ⟨pMin, isHomogeneous_iff_exp4Deg.mpr fun e he => ?_⟩
  have h1 : pMin ≤ exp4Deg e := hmin_le hDp he
  have h2 : exp4Deg e ≤ pMax := hle_max hDp he
  omega

/-- A nonzero homogeneous polynomial of degree 0 over a field is a unit. -/
private lemma isUnit_of_homog_zero_ne_zero {k : Type*} [Field k]
    {q : MvPolynomial (Fin 4) k} (hq : q.IsHomogeneous 0) (hq0 : q ≠ 0) : IsUnit q := by
  have hqC : q = MvPolynomial.C (q.coeff 0) := by
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · by_contra hne
      have hd : exp4Deg m = 0 := isHomogeneous_iff_exp4Deg.mp hq m hne
      apply hm
      ext i; unfold exp4Deg at hd; fin_cases i <;> simp <;> omega
  have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq0 (by rw [hqC, h0, map_zero])
  rw [hqC]
  exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

/-- An irreducible homogeneous polynomial over a field has degree at least 1. -/
private lemma deg_pos_of_irreducible_homog {k : Type*} [Field k]
    {q : MvPolynomial (Fin 4) k} {e : ℕ}
    (hq : q.IsHomogeneous e) (hirr : Irreducible q) : 1 ≤ e := by
  by_contra hlt
  have he0 : e = 0 := by omega
  subst he0
  exact hirr.not_isUnit (isUnit_of_homog_zero_ne_zero hq hirr.ne_zero)

/-- A homogeneous polynomial of positive degree is never a unit in a nontrivial ring. -/
private lemma not_isUnit_of_homog_pos {R : Type*} [CommRing R] [Nontrivial R]
    {q : MvPolynomial (Fin 4) R} {d : ℕ} (hq : q.IsHomogeneous d) (hd : 1 ≤ d) :
    ¬ IsUnit q := by
  intro hu
  obtain ⟨u, hu'⟩ := hu
  have hmul : q * u⁻¹.1 = 1 := by rw [← hu']; exact u.mul_inv
  have hc := congrArg (fun p : MvPolynomial (Fin 4) R => p.coeff 0) hmul
  simp only [MvPolynomial.coeff_one, ↓reduceIte, MvPolynomial.coeff_mul] at hc
  have h0 : q.coeff 0 = 0 := by
    by_contra hne
    have hdeg := isHomogeneous_iff_exp4Deg.mp hq 0 hne
    simp [exp4Deg] at hdeg; omega
  have hsum : ∑ uv ∈ Finset.antidiagonal (0 : Fin 4 →₀ ℕ), q.coeff uv.1 * u⁻¹.1.coeff uv.2 = 0 := by
    refine Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.mem_antidiagonal, add_eq_zero] at huv
    rw [huv.1, h0, zero_mul]
  rw [hsum] at hc
  exact zero_ne_one hc

/-- `X 0` is irreducible in `k[x₀,x₁,x₂,x₃]` over any field `k`. -/
private lemma irreducible_X0 (k : Type*) [Field k] :
    Irreducible (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) k) := by
  have hX_hom : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) k).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X k (0 : Fin 4)
  have hX_ne : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) k) ≠ 0 :=
    MvPolynomial.X_ne_zero (0 : Fin 4)
  refine ⟨not_isUnit_of_homog_pos hX_hom le_rfl, fun a b hab => ?_⟩
  have ha_ne : a ≠ 0 := fun h0 => hX_ne (by rw [hab, h0, zero_mul])
  have hb_ne : b ≠ 0 := fun h0 => hX_ne (by rw [hab, h0, mul_zero])
  obtain ⟨da, hda⟩ := isHomogeneous_of_dvd_homog hX_hom hX_ne ⟨b, hab⟩
  obtain ⟨db, hdb⟩ := isHomogeneous_of_dvd_homog hX_hom hX_ne ⟨a, hab.trans (mul_comm a b)⟩
  have hab_hom : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) k).IsHomogeneous (da + db) := by
    rw [hab]; exact hda.mul hdb
  have hdeg : da + db = 1 := by
    have hne : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) k).coeff (Finsupp.single 0 1) ≠ 0 := by
      simp
    have h1 := isHomogeneous_iff_exp4Deg.mp hX_hom _ hne
    have h2 := isHomogeneous_iff_exp4Deg.mp hab_hom _ hne
    omega
  by_cases ha0 : da = 0
  · left; exact isUnit_of_homog_zero_ne_zero (ha0 ▸ hda) ha_ne
  · right; have hb0 : db = 0 := by omega
    exact isUnit_of_homog_zero_ne_zero (hb0 ▸ hdb) hb_ne

end HomogToolkit

section BezoutAndR1DescentProof

/-- **Elementary Bézout Coprimality:** Over any field `k`, if `f : Fin 4 → k[x₀,x₁,x₂,x₃]` are
homogeneous of positive degrees `d j ≥ 1` and `(X i)^N ∈ Ideal.span (Set.range f)` for all
`i : Fin 4`, then `IsRelPrime (f 0) (f 1)`. -/
theorem isRelPrime_of_homog_powers {k : Type*} [Field k]
    (f : Fin 4 → MvPolynomial (Fin 4) k) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hhom : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ)
    (hpow : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) k) ^ N ∈
      Ideal.span (Set.range f)) :
    IsRelPrime (f 0) (f 1) := by
  classical
  -- Step 1: Extract an irreducible homogeneous common factor `q` of degree `e ≥ 1` if not coprime.
  intro r hr0 hr1
  by_contra hr_nu
  have hex_q : ∃ (q : MvPolynomial (Fin 4) k) (e : ℕ),
      1 ≤ e ∧ Irreducible q ∧ q.IsHomogeneous e ∧ q ∣ f 0 ∧ q ∣ f 1 := by
    by_cases h01 : f 0 = 0 ∧ f 1 = 0
    · refine ⟨MvPolynomial.X 0, 1, le_rfl, irreducible_X0 k,
        MvPolynomial.isHomogeneous_X k (0 : Fin 4),
        by rw [h01.1]; exact dvd_zero _, by rw [h01.2]; exact dvd_zero _⟩
    · have hr0' : r ≠ 0 := by
        rintro rfl
        exact h01 ⟨zero_dvd_iff.mp hr0, zero_dvd_iff.mp hr1⟩
      obtain ⟨q, hq_irr, hq_dvd_r⟩ := WfDvdMonoid.exists_irreducible_factor hr_nu hr0'
      have hq0 : q ∣ f 0 := hq_dvd_r.trans hr0
      have hq1 : q ∣ f 1 := hq_dvd_r.trans hr1
      have hq_hom : ∃ e, q.IsHomogeneous e := by
        by_cases hf0 : f 0 = 0
        · have hf1 : f 1 ≠ 0 := fun h => h01 ⟨hf0, h⟩
          exact isHomogeneous_of_dvd_homog (hhom 1) hf1 hq1
        · exact isHomogeneous_of_dvd_homog (hhom 0) hf0 hq0
      obtain ⟨e, he⟩ := hq_hom
      exact ⟨q, e, deg_pos_of_irreducible_homog he hq_irr, hq_irr, he, hq0, hq1⟩
  obtain ⟨q, e, he1, hq_irr, hq_hom, hq0, hq1⟩ := hex_q
  -- Step 2: Work in the integral domain `A = k[x] / (q)` and its graded pieces `A_m`.
  let S := MvPolynomial (Fin 4) k
  let J : Ideal S := Ideal.span {q}
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have : J.IsPrime := (Ideal.span_singleton_prime hq_irr.ne_zero).mpr hq_prime
  let A := S ⧸ J
  let mkA : S →ₐ[k] A := Ideal.Quotient.mkₐ k J
  let Sm : ℕ → Submodule k S := MvPolynomial.homogeneousSubmodule (Fin 4) k
  let Am : ℕ → Submodule k A := fun m => Submodule.map mkA.toLinearMap (Sm m)
  have hfinS : ∀ m : ℕ, FiniteDimensional k (Sm m) := fun m =>
    Module.Finite.of_basis (homogBasis k m)
  have hdim_A : ∀ m : ℕ, e ≤ m →
      Module.finrank k (Am m) + Nat.choose (m - e + 3) 3 = Nat.choose (m + 3) 3 := by
    intro m hm
    have : FiniteDimensional k (Sm m) := hfinS m
    let π : Sm m →ₗ[k] A := mkA.toLinearMap.comp (Sm m).subtype
    have hrange : LinearMap.range π = Am m := by
      ext x; simp [π, Am]
    have hker : Module.finrank k (LinearMap.ker π) = Nat.choose (m - e + 3) 3 := by
      let μ : Sm (m - e) →ₗ[k] LinearMap.ker π :=
        { toFun := fun g =>
            ⟨⟨g.1 * q, by
              rw [MvPolynomial.mem_homogeneousSubmodule]
              have h1 := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp g.2).mul hq_hom
              rwa [Nat.sub_add_cancel hm] at h1⟩, by
              change Ideal.Quotient.mk J (g.1 * q) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mul_mem_left J g.1 (Ideal.subset_span rfl)⟩
          map_add' := fun a b => by apply Subtype.ext; apply Subtype.ext; simp [add_mul]
          map_smul' := fun c a => by apply Subtype.ext; apply Subtype.ext; simp }
      have hμ_bij : Function.Bijective μ := by
        constructor
        · intro a b hab
          have h1 : a.1 * q = b.1 * q := congrArg (fun x => x.1.1) hab
          exact Subtype.ext (mul_right_cancel₀ hq_irr.ne_zero h1)
        · rintro ⟨⟨g, hg⟩, hker_g⟩
          have hgJ : g ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hker_g
          rw [Ideal.mem_span_singleton] at hgJ
          obtain ⟨u, rfl⟩ := hgJ
          let u' := MvPolynomial.homogeneousComponent (m - e) u
          have hg_hom : (q * u).IsHomogeneous m :=
            (MvPolynomial.mem_homogeneousSubmodule _ _).mp hg
          have hcomp : q * u = u' * q := by
            have h1 := congrArg (MvPolynomial.homogeneousComponent m) (mul_comm q u)
            rw [MvPolynomial.homogeneousComponent_eq_self hg_hom,
              homogeneousComponent_mul_of_homog hq_hom] at h1
            simp only [hm, ↓reduceIte] at h1
            exact h1
          refine ⟨⟨u', (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.homogeneousComponent_isHomogeneous _ _)⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext; exact hcomp.symm
      rw [← (LinearEquiv.ofBijective μ hμ_bij).finrank_eq, finrank_homogeneousSubmodule]
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [hrange, hker, finrank_homogeneousSubmodule] at hrn
    exact hrn
  -- Step 3: Pick `D = max (4 * N) (e + d 2 + d 3)`. Every degree-`D` polynomial lies in `(f)`.
  let D : ℕ := max (4 * N) (e + d 2 + d 3)
  have hD_N : 4 * N ≤ D := le_max_left _ _
  have hD_e : e + d 2 + d 3 ≤ D := le_max_right _ _
  have hd2 : 1 ≤ d 2 := hd 2
  have hd3 : 1 ≤ d 3 := hd 3
  have hSD_mem : ∀ P : S, P.IsHomogeneous D → P ∈ Ideal.span (Set.range f) := by
    intro P hP
    rw [P.as_sum]
    apply Ideal.sum_mem
    intro m hm
    have hdeg : exp4Deg m = D := isHomogeneous_iff_exp4Deg.mp hP m (MvPolynomial.mem_support_iff.mp hm)
    have hex : ∃ i : Fin 4, N ≤ m i := by
      unfold exp4Deg at hdeg
      by_contra hall
      push Not at hall
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
      omega
    obtain ⟨i, hi⟩ := hex
    have hmon : MvPolynomial.monomial m (P.coeff m) =
        MvPolynomial.monomial (m - Finsupp.single i N) (P.coeff m) * (MvPolynomial.X i) ^ N := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
      refine congrArg (fun a => MvPolynomial.monomial a (P.coeff m)) ?_
      ext j
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hij
      · subst hij; omega
      · omega
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (hpow i)
  -- Step 4: Surjection `(a, b) ↦ mkA (f 2) * a + mkA (f 3) * b` from `A_{D-d2} × A_{D-d3}` onto `A_D`.
  have hmk0 : mkA (f 0) = 0 := by
    change Ideal.Quotient.mk J (f 0) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hq0
  have hmk1 : mkA (f 1) = 0 := by
    change Ideal.Quotient.mk J (f 1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hq1
  have hmul_mem : ∀ (j : Fin 4) (m : ℕ) (a : A), a ∈ Am m → mkA (f j) * a ∈ Am (m + d j) := by
    rintro j m _ ⟨P, hP, rfl⟩
    refine ⟨f j * P, ?_, map_mul mkA (f j) P⟩
    have hP' : P.IsHomogeneous m := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hP
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (by
      have h1 := (hhom j).mul hP'
      rwa [add_comm] at h1)
  let Φ : Am (D - d 2) × Am (D - d 3) →ₗ[k] Am D :=
    { toFun := fun ab =>
        ⟨mkA (f 2) * ab.1.1 + mkA (f 3) * ab.2.1, by
          have h1 := hmul_mem 2 (D - d 2) ab.1.1 ab.1.2
          have h2 := hmul_mem 3 (D - d 3) ab.2.1 ab.2.2
          rw [Nat.sub_add_cancel (by omega : d 2 ≤ D)] at h1
          rw [Nat.sub_add_cancel (by omega : d 3 ≤ D)] at h2
          exact (Am D).add_mem h1 h2⟩
      map_add' := fun x y => by apply Subtype.ext; dsimp; ring
      map_smul' := fun c x => by apply Subtype.ext; dsimp; simp [mul_smul_comm] }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨_, P, hP, rfl⟩
    have hP_hom : P.IsHomogeneous D := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hP
    have hmem := hSD_mem P hP_hom
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hcomp : P = ∑ j : Fin 4,
        if d j ≤ D then MvPolynomial.homogeneousComponent (D - d j) (c j) * f j else 0 := by
      have h1 := congrArg (MvPolynomial.homogeneousComponent D) hc.symm
      rw [MvPolynomial.homogeneousComponent_eq_self hP_hom, map_sum] at h1
      refine h1.trans (Finset.sum_congr rfl fun j _ => homogeneousComponent_mul_of_homog (hhom j))
    let a : Am (D - d 2) :=
      ⟨mkA (MvPolynomial.homogeneousComponent (D - d 2) (c 2)),
        ⟨MvPolynomial.homogeneousComponent (D - d 2) (c 2),
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.homogeneousComponent_isHomogeneous _ _), rfl⟩⟩
    let b : Am (D - d 3) :=
      ⟨mkA (MvPolynomial.homogeneousComponent (D - d 3) (c 3)),
        ⟨MvPolynomial.homogeneousComponent (D - d 3) (c 3),
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.homogeneousComponent_isHomogeneous _ _), rfl⟩⟩
    refine ⟨(a, b), Subtype.ext ?_⟩
    change mkA (f 2) * mkA (MvPolynomial.homogeneousComponent (D - d 2) (c 2)) +
        mkA (f 3) * mkA (MvPolynomial.homogeneousComponent (D - d 3) (c 3)) = mkA P
    rw [hcomp, map_sum, Fin.sum_univ_four]
    have ht0 : mkA (if d 0 ≤ D then MvPolynomial.homogeneousComponent (D - d 0) (c 0) * f 0 else 0) = 0 := by
      split_ifs <;> simp [hmk0]
    have ht1 : mkA (if d 1 ≤ D then MvPolynomial.homogeneousComponent (D - d 1) (c 1) * f 1 else 0) = 0 := by
      split_ifs <;> simp [hmk1]
    have hd2_le : d 2 ≤ D := by omega
    have hd3_le : d 3 ≤ D := by omega
    simp only [ht0, ht1, hd2_le, hd3_le, ↓reduceIte, zero_add, map_mul,
      mul_comm (mkA (f 2)), mul_comm (mkA (f 3))]
  -- Step 5: Dimension contradiction via exact cubic polynomial arithmetic.
  have hfinA : ∀ m : ℕ, FiniteDimensional k (Am m) := fun m => by
    have : FiniteDimensional k (Sm m) := hfinS m
    exact (Module.Finite.range (mkA.toLinearMap.comp (Sm m).subtype)).equiv
      (LinearEquiv.ofEq _ _ (by ext x; simp [Am]))
  have : FiniteDimensional k (Am D) := hfinA D
  have : FiniteDimensional k (Am (D - d 2)) := hfinA (D - d 2)
  have : FiniteDimensional k (Am (D - d 3)) := hfinA (D - d 3)
  have : FiniteDimensional k (Am (D - d 2 - d 3)) := hfinA (D - d 2 - d 3)
  have h6A : ∀ m : ℕ, e ≤ m →
      (6 : ℤ) * (Module.finrank k (Am m) : ℤ) =
        ((m : ℤ) + 3) * ((m : ℤ) + 2) * ((m : ℤ) + 1) -
        (((m : ℤ) - (e : ℤ)) + 3) * (((m : ℤ) - (e : ℤ)) + 2) * (((m : ℤ) - (e : ℤ)) + 1) := by
    intro m hm
    have h1 := hdim_A m hm
    have h2 : 6 * Module.finrank k (Am m) + 6 * Nat.choose (m - e + 3) 3 =
        6 * Nat.choose (m + 3) 3 := by omega
    rw [six_mul_choose_three (m - e), six_mul_choose_three m] at h2
    have h3 : (6 : ℤ) * (Module.finrank k (Am m) : ℤ) +
        (((m - e : ℕ) : ℤ) + 3) * (((m - e : ℕ) : ℤ) + 2) * (((m - e : ℕ) : ℤ) + 1) =
        ((m : ℤ) + 3) * ((m : ℤ) + 2) * ((m : ℤ) + 1) := by exact_mod_cast h2
    rw [Nat.cast_sub hm] at h3
    linarith
  by_cases hf2 : mkA (f 2) = 0
  · -- Case A: `q ∣ f 2`, so `Am (D - d 3)` surjects onto `Am D`, contradicting `dim A_{D-d3} < dim A_D`.
    let Φ3 : Am (D - d 3) →ₗ[k] Am D := Φ.comp (LinearMap.inr k (Am (D - d 2)) (Am (D - d 3)))
    have hΦ3_surj : Function.Surjective Φ3 := by
      intro y
      obtain ⟨⟨a, b⟩, hab⟩ := hΦ_surj y
      refine ⟨b, Subtype.ext ?_⟩
      have h1 := congrArg Subtype.val hab
      simpa [Φ3, Φ, hf2] using h1
    have hle : Module.finrank k (Am D) ≤ Module.finrank k (Am (D - d 3)) :=
      LinearMap.finrank_le_finrank_of_surjective hΦ3_surj
    have h6D := h6A D (by omega)
    have h6D3 := h6A (D - d 3) (by omega)
    rw [Nat.cast_sub (by omega : d 3 ≤ D)] at h6D3
    have hleZ : (6 : ℤ) * (Module.finrank k (Am D) : ℤ) ≤
        (6 : ℤ) * (Module.finrank k (Am (D - d 3)) : ℤ) := by
      exact_mod_cast (Nat.mul_le_mul_left 6 hle)
    have heZ : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he1
    have hd2Z : (1 : ℤ) ≤ (d 2 : ℤ) := by exact_mod_cast hd2
    have hd3Z : (1 : ℤ) ≤ (d 3 : ℤ) := by exact_mod_cast hd3
    have hDZ : (e : ℤ) + (d 2 : ℤ) + (d 3 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_e
    have hdiff : (6 : ℤ) * (Module.finrank k (Am D) : ℤ) -
        (6 : ℤ) * (Module.finrank k (Am (D - d 3)) : ℤ) =
        3 * (e : ℤ) * (d 3 : ℤ) * (2 * (D : ℤ) - (d 3 : ℤ) - (e : ℤ) + 4) := by
      rw [h6D, h6D3]; ring
    have hlin : (0 : ℤ) < 2 * (D : ℤ) - (d 3 : ℤ) - (e : ℤ) + 4 := by linarith
    have hpos : (0 : ℤ) < 3 * (e : ℤ) * (d 3 : ℤ) * (2 * (D : ℤ) - (d 3 : ℤ) - (e : ℤ) + 4) := by
      positivity
    linarith
  · -- Case B: `mkA (f 2) ≠ 0`, so `a ↦ (f 3 * a, -f 2 * a)` injects `A_{D-d2-d3}` into `ker Φ`.
    let Ψ : Am (D - d 2 - d 3) →ₗ[k] LinearMap.ker Φ :=
      { toFun := fun a =>
          ⟨(⟨mkA (f 3) * a.1, by
              have h1 := hmul_mem 3 (D - d 2 - d 3) a.1 a.2
              rwa [Nat.sub_add_cancel (by omega : d 3 ≤ D - d 2)] at h1⟩,
            ⟨-(mkA (f 2) * a.1), by
              have h1 := hmul_mem 2 (D - d 2 - d 3) a.1 a.2
              rw [show D - d 2 - d 3 + d 2 = D - d 3 by omega] at h1
              exact (Am (D - d 3)).neg_mem h1⟩), by
            change Φ _ = 0
            apply Subtype.ext; change mkA (f 2) * (mkA (f 3) * a.1) + mkA (f 3) * -(mkA (f 2) * a.1) = 0
            ring⟩
        map_add' := fun x y => by
          apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
        map_smul' := fun c x => by
          apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> dsimp <;>
            simp [mul_smul_comm] }
    have hΨ_inj : Function.Injective Ψ := by
      intro x y hxy
      have h2 : -(mkA (f 2) * x.1) = -(mkA (f 2) * y.1) :=
        congrArg (fun z => z.1.2.1) hxy
      have h3 : mkA (f 2) * x.1 = mkA (f 2) * y.1 := neg_inj.mp h2
      exact Subtype.ext (mul_left_cancel₀ hf2 h3)
    have hker_ge : Module.finrank k (Am (D - d 2 - d 3)) ≤ Module.finrank k (LinearMap.ker Φ) :=
      LinearMap.finrank_le_finrank_of_injective hΨ_inj
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_prod] at hrn
    have hle : Module.finrank k (Am D) + Module.finrank k (Am (D - d 2 - d 3)) ≤
        Module.finrank k (Am (D - d 2)) + Module.finrank k (Am (D - d 3)) := by omega
    have h6D := h6A D (by omega)
    have h6D2 := h6A (D - d 2) (by omega)
    have h6D3 := h6A (D - d 3) (by omega)
    have h6D23 := h6A (D - d 2 - d 3) (by omega)
    rw [Nat.cast_sub (by omega : d 2 ≤ D)] at h6D2
    rw [Nat.cast_sub (by omega : d 3 ≤ D)] at h6D3
    rw [Nat.cast_sub (by omega : d 3 ≤ D - d 2), Nat.cast_sub (by omega : d 2 ≤ D)] at h6D23
    have hleZ : (6 : ℤ) * (Module.finrank k (Am D) : ℤ) +
        (6 : ℤ) * (Module.finrank k (Am (D - d 2 - d 3)) : ℤ) ≤
        (6 : ℤ) * (Module.finrank k (Am (D - d 2)) : ℤ) +
        (6 : ℤ) * (Module.finrank k (Am (D - d 3)) : ℤ) := by
      have : 6 * (Module.finrank k (Am D) + Module.finrank k (Am (D - d 2 - d 3))) ≤
          6 * (Module.finrank k (Am (D - d 2)) + Module.finrank k (Am (D - d 3))) :=
        Nat.mul_le_mul_left 6 hle
      have hcast : (6 : ℤ) * ((Module.finrank k (Am D) : ℤ) +
          (Module.finrank k (Am (D - d 2 - d 3)) : ℤ)) ≤
          (6 : ℤ) * ((Module.finrank k (Am (D - d 2)) : ℤ) +
          (Module.finrank k (Am (D - d 3)) : ℤ)) := by exact_mod_cast this
      linarith
    have hid : (6 : ℤ) * (Module.finrank k (Am D) : ℤ) +
        (6 : ℤ) * (Module.finrank k (Am (D - d 2 - d 3)) : ℤ) -
        (6 : ℤ) * (Module.finrank k (Am (D - d 2)) : ℤ) -
        (6 : ℤ) * (Module.finrank k (Am (D - d 3)) : ℤ) =
        6 * (e : ℤ) * (d 2 : ℤ) * (d 3 : ℤ) := by
      rw [h6D, h6D2, h6D3, h6D23]; ring
    have heZ : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he1
    have hd2Z : (1 : ℤ) ≤ (d 2 : ℤ) := by exact_mod_cast hd2
    have hd3Z : (1 : ℤ) ≤ (d 3 : ℤ) := by exact_mod_cast hd3
    have hpos : (0 : ℤ) < 6 * (e : ℤ) * (d 2 : ℤ) * (d 3 : ℤ) := by positivity
    linarith

private lemma gensArtZPoly_isHomogeneous (j : Fin 4) :
    (gensArtZPoly j).IsHomogeneous (degs_Art j) := by
  fin_cases j
  · exact polyQ2_isHomogeneous zVars
  · exact polyCurveH_isHomogeneous zVars
  · change ((3 : ZPoly) • (polyQ1 zVars) ^ 2).IsHomogeneous 4
    rw [smul_eq_C_mul]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (3 : ZPoly)).mul
      (by simpa using (polyQ1_isHomogeneous zVars).pow 2)
  · exact polyG2_isHomogeneous zVars

private lemma map_r1ToLGamma_Q2_R1 :
    MvPolynomial.map r1ToLGamma Q2_R1 = Q2_L := by
  rw [Q2_R1, map_polyQ2, Q2_L]
  congr 1; funext j; exact r1ToLGamma_zVarsR1 j

private lemma map_r1ToLGamma_h_R1 :
    MvPolynomial.map r1ToLGamma h_R1 = h_L := by
  rw [h_R1, map_polyCurveH, h_L]
  congr 1; funext j; exact r1ToLGamma_zVarsR1 j

private lemma map_zPolyToR1_gensArt_0 :
    MvPolynomial.map zPolyToR1 (gensArtZPoly 0) = Q2_R1 := by
  change MvPolynomial.map zPolyToR1 (polyQ2 zVars) = polyQ2 zVarsR1
  rw [map_polyQ2]; congr 1; funext j; simp [zVars, zPolyToR1]

private lemma map_zPolyToR1_gensArt_1 :
    MvPolynomial.map zPolyToR1 (gensArtZPoly 1) = h_R1 := by
  change MvPolynomial.map zPolyToR1 (polyCurveH zVars) = polyCurveH zVarsR1
  rw [map_polyCurveH]; congr 1; funext j; simp [zVars, zPolyToR1]

/-- Over any field `k : Type` receiving `R1 →+* k`, the images of `Q2_R1` and `h_R1` are coprime. -/
private lemma isRelPrime_map_Q2_h_R1 {k : Type} [Field k] (φ : R1 →+* k) :
    IsRelPrime (MvPolynomial.map φ Q2_R1) (MvPolynomial.map φ h_R1) := by
  let θ : ZPoly →+* k := φ.comp zPolyToR1
  have hu : IsUnit (θ deltaArt) := isUnit_zPolyToR1_deltaArt.map φ
  have hcop := isRelPrime_of_homog_powers
    (fun j : Fin 4 => MvPolynomial.map θ (gensArtZPoly j))
    degs_Art
    (fun j => by fin_cases j <;> decide)
    (fun j => (gensArtZPoly_isHomogeneous j).map θ)
    37
    (fun i => by
      have he : (Finsupp.single i 37 : Exp) 0 + (Finsupp.single i 37 : Exp) 1 +
          (Finsupp.single i 37 : Exp) 2 + (Finsupp.single i 37 : Exp) 3 = 37 := by
        fin_cases i <;> simp
      obtain ⟨q, _, hq⟩ := deg37_Art_of_unit θ hu (Finsupp.single i 37) he
      rw [MvPolynomial.X_pow_eq_monomial, hq]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
  have h0 : MvPolynomial.map θ (gensArtZPoly 0) = MvPolynomial.map φ Q2_R1 := by
    rw [← MvPolynomial.map_map, map_zPolyToR1_gensArt_0]
  have h1 : MvPolynomial.map θ (gensArtZPoly 1) = MvPolynomial.map φ h_R1 := by
    rw [← MvPolynomial.map_map, map_zPolyToR1_gensArt_1]
  rwa [h0, h1] at hcop

/-- `Q2_L` and `h_L` are coprime in `LGamma[x₀,x₁,x₂,x₃]`. -/
lemma isRelPrime_Q2_L_h_L : IsRelPrime Q2_L h_L := by
  have h := isRelPrime_map_Q2_h_R1 r1ToLGamma
  rwa [map_r1ToLGamma_Q2_R1, map_r1ToLGamma_h_R1] at h

/-- Clear denominators of an `LGamma`-ideal membership `(Q2_L, h_L)` down to a nonzero `r : R1`. -/
private lemma exists_r_mem_ideal_R1_of_mem_ideal_L (P : MvPolynomial (Fin 4) R1)
    (hmem : MvPolynomial.map r1ToLGamma P ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma))) :
    ∃ (r : R1) (A B : MvPolynomial (Fin 4) R1),
      r ≠ 0 ∧ MvPolynomial.C r * P = A * Q2_R1 + B * h_R1 := by
  classical
  rw [Ideal.mem_span_pair] at hmem
  obtain ⟨AL, BL, hAB⟩ := hmem
  have hfrac : ∀ x : LGamma, ∃ (n d : O0Ring), d ≠ 0 ∧
      algebraMap O0Ring LGamma d * x = algebraMap O0Ring LGamma n := by
    intro x
    obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors O0Ring) x
    exact ⟨n, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, IsLocalization.mk'_spec' LGamma n d⟩
  let S := AL.support ∪ BL.support
  choose nA dA hdA hEqA using fun m : S => hfrac (AL.coeff m.1)
  choose nB dB hdB hEqB using fun m : S => hfrac (BL.coeff m.1)
  let dAll : O0Ring := (∏ m : S, dA m) * (∏ m : S, dB m)
  have hdAll_ne : dAll ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ => hdA m)
      (Finset.prod_ne_zero_iff.mpr fun m _ => hdB m)
  let r : R1 := algebraMap O0Ring R1 dAll
  have hr_ne : r ≠ 0 := fun h0 => hdAll_ne (by
    have hL : algebraMap O0Ring LGamma dAll = 0 := by
      rw [← r1ToLGamma_algebraMap dAll, show algebraMap O0Ring R1 dAll = 0 from h0, map_zero]
    exact o0_algebraMap_injective (hL.trans (map_zero _).symm))
  let AR1 : MvPolynomial (Fin 4) R1 :=
    ∑ m : S, MvPolynomial.monomial m.1
      (algebraMap O0Ring R1 ((∏ j ∈ Finset.univ.erase m, dA j) * (∏ j : S, dB j) * nA m))
  let BR1 : MvPolynomial (Fin 4) R1 :=
    ∑ m : S, MvPolynomial.monomial m.1
      (algebraMap O0Ring R1 ((∏ j : S, dA j) * (∏ j ∈ Finset.univ.erase m, dB j) * nB m))
  refine ⟨r, AR1, BR1, hr_ne, ?_⟩
  apply MvPolynomial.map_injective r1ToLGamma r1ToLGamma_injective
  have hA_eq : MvPolynomial.map r1ToLGamma AR1 = MvPolynomial.C (algebraMap O0Ring LGamma dAll) * AL := by
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_C_mul]
    by_cases he : e ∈ S
    · let e' : S := ⟨e, he⟩
      rw [Finset.sum_eq_single e']
      · simp only [MvPolynomial.coeff_monomial, show e'.1 = e from rfl, ↓reduceIte, r1ToLGamma_algebraMap]
        have hsplit : ∏ j : S, dA j = dA e' * ∏ j ∈ Finset.univ.erase e', dA j :=
          (Finset.mul_prod_erase Finset.univ dA (Finset.mem_univ e')).symm
        simp only [dAll, hsplit, map_mul]
        calc algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dA j) *
              algebraMap O0Ring LGamma (∏ j : S, dB j) *
              algebraMap O0Ring LGamma (nA e')
            = algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dA j) *
              algebraMap O0Ring LGamma (∏ j : S, dB j) *
              (algebraMap O0Ring LGamma (dA e') * AL.coeff e) := by rw [← hEqA e']
          _ = algebraMap O0Ring LGamma (dA e') *
              algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dA j) *
              algebraMap O0Ring LGamma (∏ j : S, dB j) * AL.coeff e := by ring
      · intro j _ hne
        have hne' : j.1 ≠ e := fun h => hne (Subtype.ext h)
        simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · have h0 : AL.coeff e = 0 := by
          by_contra hne
          exact he (Finset.mem_union_left _ (MvPolynomial.mem_support_iff.mpr hne))
        rw [h0, mul_zero]
      · intro j _
        have hne' : j.1 ≠ e := fun h => he (h ▸ j.2)
        simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
  have hB_eq : MvPolynomial.map r1ToLGamma BR1 = MvPolynomial.C (algebraMap O0Ring LGamma dAll) * BL := by
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_C_mul]
    by_cases he : e ∈ S
    · let e' : S := ⟨e, he⟩
      rw [Finset.sum_eq_single e']
      · simp only [MvPolynomial.coeff_monomial, show e'.1 = e from rfl, ↓reduceIte, r1ToLGamma_algebraMap]
        have hsplit : ∏ j : S, dB j = dB e' * ∏ j ∈ Finset.univ.erase e', dB j :=
          (Finset.mul_prod_erase Finset.univ dB (Finset.mem_univ e')).symm
        simp only [dAll, hsplit, map_mul]
        calc algebraMap O0Ring LGamma (∏ j : S, dA j) *
              algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dB j) *
              algebraMap O0Ring LGamma (nB e')
            = algebraMap O0Ring LGamma (∏ j : S, dA j) *
              algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dB j) *
              (algebraMap O0Ring LGamma (dB e') * BL.coeff e) := by rw [← hEqB e']
          _ = algebraMap O0Ring LGamma (∏ j : S, dA j) *
              (algebraMap O0Ring LGamma (dB e') *
              algebraMap O0Ring LGamma (∏ j ∈ Finset.univ.erase e', dB j)) * BL.coeff e := by ring
      · intro j _ hne
        have hne' : j.1 ≠ e := fun h => hne (Subtype.ext h)
        simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · have h0 : BL.coeff e = 0 := by
          by_contra hne
          exact he (Finset.mem_union_right _ (MvPolynomial.mem_support_iff.mpr hne))
        rw [h0, mul_zero]
      · intro j _
        have hne' : j.1 ≠ e := fun h => he (h ▸ j.2)
        simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
  have hrL : r1ToLGamma r = algebraMap O0Ring LGamma dAll := r1ToLGamma_algebraMap dAll
  rw [map_mul, map_add, map_mul, map_mul, MvPolynomial.map_C, hrL,
    hA_eq, hB_eq, map_r1ToLGamma_Q2_R1, map_r1ToLGamma_h_R1, ← hAB]
  ring

/-- DVR saturation descent: if `ϖ^k * P ∈ (Q, h)` over a DVR with uniformizer `ϖ` and
`bar Q, bar h` coprime mod `ϖ` (with `bar h` homogeneous of degree 3), then `P ∈ (Q, h)`. -/
private lemma dvr_saturation_descent {D : Type*} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] {ϖ : D} (hϖ : Irreducible ϖ)
    {Q h P : MvPolynomial (Fin 4) D} (hh : h.IsHomogeneous 3)
    (hcop : IsRelPrime (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {ϖ})) Q)
      (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {ϖ})) h)) :
    ∀ k : ℕ, MvPolynomial.C (ϖ ^ k) * P ∈ Ideal.span ({Q, h} : Set (MvPolynomial (Fin 4) D)) →
      P ∈ Ideal.span ({Q, h} : Set (MvPolynomial (Fin 4) D)) := by
  let Jϖ : Ideal D := Ideal.span {ϖ}
  have : Jϖ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let : Field (D ⧸ Jϖ) := Ideal.Quotient.field Jϖ
  let mk : D →+* (D ⧸ Jϖ) := Ideal.Quotient.mk Jϖ
  have hbar_h_nu : ¬ IsUnit (MvPolynomial.map mk h) :=
    not_isUnit_of_homog_pos (hh.map mk) (by omega)
  have hbar_Q_ne : MvPolynomial.map mk Q ≠ 0 := by
    intro h0
    have hd1 : MvPolynomial.map mk h ∣ MvPolynomial.map mk Q := by rw [h0]; exact dvd_zero _
    exact hbar_h_nu (hcop hd1 dvd_rfl)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hmem
    rw [Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have hmod : MvPolynomial.map mk a * MvPolynomial.map mk Q +
        MvPolynomial.map mk b * MvPolynomial.map mk h = 0 := by
      have h1 := congrArg (MvPolynomial.map mk) hab
      rw [map_add, map_mul, map_mul, map_mul, MvPolynomial.map_C, map_pow] at h1
      have hϖ0 : mk ϖ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hϖ0, zero_pow (Nat.succ_ne_zero k), map_zero, zero_mul] at h1
      exact h1
    have hdvd_bh : MvPolynomial.map mk Q ∣ MvPolynomial.map mk b * MvPolynomial.map mk h := by
      refine ⟨-(MvPolynomial.map mk a), ?_⟩
      have : MvPolynomial.map mk b * MvPolynomial.map mk h =
          -(MvPolynomial.map mk a * MvPolynomial.map mk Q) := eq_neg_of_add_eq_zero_right hmod
      rw [this]; ring
    have hdvd_b : MvPolynomial.map mk Q ∣ MvPolynomial.map mk b :=
      hcop.dvd_of_dvd_mul_right hdvd_bh
    obtain ⟨cbar, hcbar⟩ := hdvd_b
    have hbar_a : MvPolynomial.map mk a = -(cbar * MvPolynomial.map mk h) := by
      have hmul : (MvPolynomial.map mk a + cbar * MvPolynomial.map mk h) * MvPolynomial.map mk Q = 0 := by
        calc (MvPolynomial.map mk a + cbar * MvPolynomial.map mk h) * MvPolynomial.map mk Q
            = MvPolynomial.map mk a * MvPolynomial.map mk Q +
              (MvPolynomial.map mk Q * cbar) * MvPolynomial.map mk h := by ring
          _ = MvPolynomial.map mk a * MvPolynomial.map mk Q +
              MvPolynomial.map mk b * MvPolynomial.map mk h := by rw [← hcbar]
          _ = 0 := hmod
      have hzero := (mul_eq_zero.mp hmul).resolve_right hbar_Q_ne
      exact eq_neg_of_add_eq_zero_left hzero
    obtain ⟨c, hc⟩ := MvPolynomial.map_surjective mk Ideal.Quotient.mk_surjective cbar
    let a' : MvPolynomial (Fin 4) D := a + c * h
    let b' : MvPolynomial (Fin 4) D := b - c * Q
    have ha'_mod : MvPolynomial.map mk a' = 0 := by
      simp only [a', map_add, map_mul, hc, hbar_a]; ring
    have hb'_mod : MvPolynomial.map mk b' = 0 := by
      simp only [b', map_sub, map_mul, hc, hcbar]; ring
    have hdvd_Cϖ : ∀ f : MvPolynomial (Fin 4) D, MvPolynomial.map mk f = 0 →
        ∃ f₁ : MvPolynomial (Fin 4) D, f = MvPolynomial.C ϖ * f₁ := by
      intro f hf
      have hcoeff : ∀ e, ∃ r : D, f.coeff e = ϖ * r := by
        intro e
        have h0 : mk (f.coeff e) = 0 := by
          have := congrArg (fun p : MvPolynomial (Fin 4) (D ⧸ Jϖ) => p.coeff e) hf
          simpa [MvPolynomial.coeff_map] using this
        have hmemJ : f.coeff e ∈ Jϖ := Ideal.Quotient.eq_zero_iff_mem.mp h0
        exact Ideal.mem_span_singleton.mp hmemJ
      choose r hr using hcoeff
      refine ⟨∑ e ∈ f.support, MvPolynomial.monomial e (r e), ?_⟩
      ext e
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      by_cases he : e ∈ f.support
      · rw [Finset.sum_eq_single e]
        · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, hr e]
        · intro e' _ hne; simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]
        · intro hnot; exact absurd he hnot
      · rw [Finset.sum_eq_zero]
        · rw [mul_zero]; exact MvPolynomial.notMem_support_iff.mp he
        · intro e' he'
          have hne : e' ≠ e := fun h => he (h ▸ he')
          simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]
    obtain ⟨a₁, ha₁⟩ := hdvd_Cϖ a' ha'_mod
    obtain ⟨b₁, hb₁⟩ := hdvd_Cϖ b' hb'_mod
    have hmul_eq : MvPolynomial.C ϖ * (a₁ * Q + b₁ * h) =
        MvPolynomial.C ϖ * (MvPolynomial.C (ϖ ^ k) * P) := by
      calc MvPolynomial.C ϖ * (a₁ * Q + b₁ * h)
          = (MvPolynomial.C ϖ * a₁) * Q + (MvPolynomial.C ϖ * b₁) * h := by ring
        _ = a' * Q + b' * h := by rw [← ha₁, ← hb₁]
        _ = a * Q + b * h := by simp only [a', b']; ring
        _ = MvPolynomial.C (ϖ ^ (k + 1)) * P := hab
        _ = MvPolynomial.C ϖ * (MvPolynomial.C (ϖ ^ k) * P) := by
            rw [pow_succ', map_mul, mul_assoc]
    have hCϖ_ne : (MvPolynomial.C ϖ : MvPolynomial (Fin 4) D) ≠ 0 := by
      intro h0
      exact hϖ.ne_zero (MvPolynomial.C_injective (Fin 4) D (h0.trans (map_zero _).symm))
    have hstep : a₁ * Q + b₁ * h = MvPolynomial.C (ϖ ^ k) * P :=
      mul_left_cancel₀ hCϖ_ne hmul_eq
    apply ih
    rw [Ideal.mem_span_pair]
    exact ⟨a₁, b₁, hstep⟩

/-- **DVR Saturation Descent on `R1`:** Every homogeneous polynomial `P ∈ R1[x₀,x₁,x₂,x₃]` of
degree `D` whose image in `LGamma[x]` lies in `(Q2_L, h_L)` already lies in `(Q2_R1, h_R1)` with
homogeneous multipliers of degrees `D - 2` and `D - 3`. -/
theorem mem_ideal_Q2_h_R1_of_mem_ideal_L {D : ℕ} (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous D)
    (hmem : MvPolynomial.map r1ToLGamma P ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma))) :
    ∃ A B : MvPolynomial (Fin 4) R1,
      A.IsHomogeneous (D - 2) ∧ B.IsHomogeneous (D - 3) ∧ P = A * Q2_R1 + B * h_R1 := by
  classical
  obtain ⟨r, A₀, B₀, hr_ne, hr_eq⟩ := exists_r_mem_ideal_R1_of_mem_ideal_L P hmem
  let I : Ideal (MvPolynomial (Fin 4) R1) := Ideal.span ({Q2_R1, h_R1} : Set (MvPolynomial (Fin 4) R1))
  let J : Ideal R1 :=
    { carrier := {s : R1 | MvPolynomial.C s * P ∈ I}
      add_mem' := fun {x y} hx hy => by
        show MvPolynomial.C (x + y) * P ∈ I
        rw [map_add, add_mul]; exact I.add_mem hx hy
      zero_mem' := by show MvPolynomial.C 0 * P ∈ I; simp
      smul_mem' := fun c {x} hx => by
        show MvPolynomial.C (c * x) * P ∈ I
        rw [map_mul, mul_assoc]; exact I.mul_mem_left _ hx }
  have hJ_top : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hJm⟩ := Ideal.exists_le_maximal J hne
    have : m.IsPrime := hm_max.isPrime
    by_cases hm_bot : m = ⊥
    · -- If `m = ⊥` is maximal, `R1` is a field, so `r ≠ 0` is a unit and `1 ∈ J`.
      have hr_unit : IsUnit r := by
        have htop : Ideal.span {r} = ⊤ := by
          by_contra hntop
          have hbot : m = Ideal.span {r} := hm_max.eq_of_le hntop (by rw [hm_bot]; exact bot_le)
          have : r ∈ (⊥ : Ideal R1) := by rw [← hm_bot, hbot]; exact Ideal.subset_span rfl
          exact hr_ne (Ideal.mem_bot.mp this)
        exact Ideal.span_singleton_eq_top.mp htop
      obtain ⟨u, hu⟩ := hr_unit
      have h1J : (1 : R1) ∈ J := by
        show MvPolynomial.C (1 : R1) * P ∈ I
        have h1 : MvPolynomial.C (1 : R1) * P = MvPolynomial.C u⁻¹.1 * (MvPolynomial.C r * P) := by
          rw [← mul_assoc, ← map_mul, ← hu, u.inv_mul]
        rw [h1]
        exact I.mul_mem_left _ (by rw [hr_eq, Ideal.mem_span_pair]; exact ⟨A₀, B₀, rfl⟩)
      exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m (hJm h1J) isUnit_one)
    · -- For nonzero maximal ideal `m`, localize to the DVR `R1m = Localization.AtPrime m`.
      let R1m := Localization.AtPrime m
      have : IsDiscreteValuationRing R1m :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R1 hm_bot R1m
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R1m
      let Jϖ : Ideal R1m := Ideal.span {ϖ}
      have : Jϖ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
      let : Field (R1m ⧸ Jϖ) := Ideal.Quotient.field Jϖ
      have hcop := isRelPrime_map_Q2_h_R1 ((Ideal.Quotient.mk Jϖ).comp (algebraMap R1 R1m))
      rw [← MvPolynomial.map_map, ← MvPolynomial.map_map] at hcop
      have hrm_ne : algebraMap R1 R1m r ≠ 0 := by
        intro h0
        have hinj : Function.Injective (algebraMap R1 R1m) :=
          IsLocalization.injective R1m m.primeCompl_le_nonZeroDivisors
        exact hr_ne (hinj (h0.trans (map_zero _).symm))
      obtain ⟨k, u, hru⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hrm_ne hϖ
      have hpow_mem : MvPolynomial.C (ϖ ^ k) * MvPolynomial.map (algebraMap R1 R1m) P ∈
          Ideal.span ({MvPolynomial.map (algebraMap R1 R1m) Q2_R1,
            MvPolynomial.map (algebraMap R1 R1m) h_R1} : Set (MvPolynomial (Fin 4) R1m)) := by
        have hmap := congrArg (MvPolynomial.map (algebraMap R1 R1m)) hr_eq
        rw [map_mul, MvPolynomial.map_C, hru, map_mul, map_add, map_mul, map_mul] at hmap
        rw [Ideal.mem_span_pair]
        refine ⟨MvPolynomial.C u⁻¹.1 * MvPolynomial.map (algebraMap R1 R1m) A₀,
          MvPolynomial.C u⁻¹.1 * MvPolynomial.map (algebraMap R1 R1m) B₀, ?_⟩
        calc MvPolynomial.C u⁻¹.1 * MvPolynomial.map (algebraMap R1 R1m) A₀ *
              MvPolynomial.map (algebraMap R1 R1m) Q2_R1 +
              MvPolynomial.C u⁻¹.1 * MvPolynomial.map (algebraMap R1 R1m) B₀ *
              MvPolynomial.map (algebraMap R1 R1m) h_R1
            = MvPolynomial.C u⁻¹.1 * (MvPolynomial.map (algebraMap R1 R1m) A₀ *
                MvPolynomial.map (algebraMap R1 R1m) Q2_R1 +
                MvPolynomial.map (algebraMap R1 R1m) B₀ *
                MvPolynomial.map (algebraMap R1 R1m) h_R1) := by ring
          _ = MvPolynomial.C u⁻¹.1 * (MvPolynomial.C (u : R1m) * MvPolynomial.C (ϖ ^ k) *
                MvPolynomial.map (algebraMap R1 R1m) P) := by rw [← hmap]
          _ = MvPolynomial.C (ϖ ^ k) * MvPolynomial.map (algebraMap R1 R1m) P := by
              rw [← mul_assoc, ← mul_assoc, ← map_mul, u.inv_mul, map_one, one_mul]
      have hloc_mem := dvr_saturation_descent hϖ
        ((show h_R1.IsHomogeneous 3 from polyCurveH_isHomogeneous zVarsR1).map (algebraMap R1 R1m))
        hcop k hpow_mem
      rw [Ideal.mem_span_pair] at hloc_mem
      obtain ⟨Am, Bm, hAmBm⟩ := hloc_mem
      -- Clear the finitely many denominators in `m.primeCompl` to obtain `s ∈ J \ m`:
      let S := Am.support ∪ Bm.support
      have hmk : ∀ x : R1m, ∃ (n : R1) (d : m.primeCompl),
          algebraMap R1 R1m d.1 * x = algebraMap R1 R1m n := by
        intro x
        obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl x
        exact ⟨n, d, IsLocalization.mk'_spec' R1m n d⟩
      choose nA dA hEqA using fun e : S => hmk (Am.coeff e.1)
      choose nB dB hEqB using fun e : S => hmk (Bm.coeff e.1)
      let sSub : m.primeCompl := (∏ e : S, dA e) * (∏ e : S, dB e)
      let AR : MvPolynomial (Fin 4) R1 :=
        ∑ e : S, MvPolynomial.monomial e.1
          ((∏ j ∈ Finset.univ.erase e, (dA j).1) * (∏ j : S, (dB j).1) * nA e)
      let BR : MvPolynomial (Fin 4) R1 :=
        ∑ e : S, MvPolynomial.monomial e.1
          ((∏ j : S, (dA j).1) * (∏ j ∈ Finset.univ.erase e, (dB j).1) * nB e)
      have hsJ : sSub.1 ∈ J := by
        show MvPolynomial.C sSub.1 * P ∈ I
        rw [Ideal.mem_span_pair]
        refine ⟨AR, BR, ?_⟩
        apply MvPolynomial.map_injective (algebraMap R1 R1m)
          (IsLocalization.injective R1m m.primeCompl_le_nonZeroDivisors)
        have hA_eq : MvPolynomial.map (algebraMap R1 R1m) AR =
            MvPolynomial.C (algebraMap R1 R1m sSub.1) * Am := by
          ext e
          rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_C_mul]
          by_cases he : e ∈ S
          · let e' : S := ⟨e, he⟩
            rw [Finset.sum_eq_single e']
            · simp only [MvPolynomial.coeff_monomial, show e'.1 = e from rfl, ↓reduceIte]
              have hs1 : sSub.1 = (∏ j : S, (dA j).1) * (∏ j : S, (dB j).1) := by
                simp [sSub]
              have hsplit : ∏ j : S, (dA j).1 = (dA e').1 * ∏ j ∈ Finset.univ.erase e', (dA j).1 :=
                (Finset.mul_prod_erase Finset.univ (fun j => (dA j).1) (Finset.mem_univ e')).symm
              rw [hs1, hsplit]
              simp only [map_mul]
              calc algebraMap R1 R1m (∏ j ∈ Finset.univ.erase e', (dA j).1) *
                    algebraMap R1 R1m (∏ j : S, (dB j).1) * algebraMap R1 R1m (nA e')
                  = algebraMap R1 R1m (∏ j ∈ Finset.univ.erase e', (dA j).1) *
                    algebraMap R1 R1m (∏ j : S, (dB j).1) *
                    (algebraMap R1 R1m (dA e').1 * Am.coeff e) := by rw [← hEqA e']
                _ = algebraMap R1 R1m (dA e').1 *
                    algebraMap R1 R1m (∏ j ∈ Finset.univ.erase e', (dA j).1) *
                    algebraMap R1 R1m (∏ j : S, (dB j).1) * Am.coeff e := by ring
            · intro j _ hne
              have hne' : j.1 ≠ e := fun h => hne (Subtype.ext h)
              simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [Finset.sum_eq_zero]
            · have h0 : Am.coeff e = 0 := by
                by_contra hne
                exact he (Finset.mem_union_left _ (MvPolynomial.mem_support_iff.mpr hne))
              rw [h0, mul_zero]
            · intro j _
              have hne' : j.1 ≠ e := fun h => he (h ▸ j.2)
              simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
        have hB_eq : MvPolynomial.map (algebraMap R1 R1m) BR =
            MvPolynomial.C (algebraMap R1 R1m sSub.1) * Bm := by
          ext e
          rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_C_mul]
          by_cases he : e ∈ S
          · let e' : S := ⟨e, he⟩
            rw [Finset.sum_eq_single e']
            · simp only [MvPolynomial.coeff_monomial, show e'.1 = e from rfl, ↓reduceIte]
              have hs1 : sSub.1 = (∏ j : S, (dA j).1) * (∏ j : S, (dB j).1) := by
                simp [sSub]
              have hsplit : ∏ j : S, (dB j).1 = (dB e').1 * ∏ j ∈ Finset.univ.erase e', (dB j).1 :=
                (Finset.mul_prod_erase Finset.univ (fun j => (dB j).1) (Finset.mem_univ e')).symm
              rw [hs1, hsplit]
              simp only [map_mul]
              calc algebraMap R1 R1m (∏ j : S, (dA j).1) *
                    algebraMap R1 R1m (∏ j ∈ Finset.univ.erase e', (dB j).1) *
                    algebraMap R1 R1m (nB e')
                  = algebraMap R1 R1m (∏ j : S, (dA j).1) *
                    algebraMap R1 R1m (∏ j ∈ Finset.univ.erase e', (dB j).1) *
                    (algebraMap R1 R1m (dB e').1 * Bm.coeff e) := by rw [← hEqB e']
                _ = algebraMap R1 R1m (∏ j : S, (dA j).1) *
                    (algebraMap R1 R1m (dB e').1 *
                    algebraMap R1 R1m (∏ j ∈ Finset.univ.erase e', (dB j).1)) * Bm.coeff e := by ring
            · intro j _ hne
              have hne' : j.1 ≠ e := fun h => hne (Subtype.ext h)
              simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [Finset.sum_eq_zero]
            · have h0 : Bm.coeff e = 0 := by
                by_contra hne
                exact he (Finset.mem_union_right _ (MvPolynomial.mem_support_iff.mpr hne))
              rw [h0, mul_zero]
            · intro j _
              have hne' : j.1 ≠ e := fun h => he (h ▸ j.2)
              simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
        rw [map_add, map_mul, map_mul, hA_eq, hB_eq, map_mul, MvPolynomial.map_C, ← hAmBm]
        ring
      exact sSub.2 (hJm hsJ)
  have h1J : (1 : R1) ∈ J := by rw [hJ_top]; trivial
  have hPI : P ∈ I := by
    have : MvPolynomial.C (1 : R1) * P ∈ I := h1J
    simpa using this
  exact (homog_mem_span_pair_iff hP (polyQ2_isHomogeneous zVarsR1)
    (polyCurveH_isHomogeneous zVarsR1)).mp hPI

/-- **Exact global membership of `F_Z` in `(Q2_R1, h_R1)` over `R1` (eliminating `rFZ`).** -/
theorem F_Z_mem_ideal_R1 :
    ∃ A B : MvPolynomial (Fin 4) R1,
      A.IsHomogeneous (F_Z_deg - 2) ∧ B.IsHomogeneous (F_Z_deg - 3) ∧
      MvPolynomial.map (algebraMap K R1) F_Z = A * Q2_R1 + B * h_R1 := by
  refine mem_ideal_Q2_h_R1_of_mem_ideal_L (MvPolynomial.map (algebraMap K R1) F_Z)
    (F_Z_isHomogeneous.map (algebraMap K R1)) ?_
  rw [MvPolynomial.map_map]
  have hcomp : r1ToLGamma.comp (algebraMap K R1) = kToLGamma := by
    ext c; exact r1ToLGamma_algebraMap_K c
  rw [hcomp]
  exact F_Z_mem_ideal_L

end BezoutAndR1DescentProof

end FptPurityBadLocus

end

theorem solution : FptPurityBadLocus.DescentBundle where
  isRelPrime_Q2_L_h_L := FptPurityBadLocus.isRelPrime_Q2_L_h_L
  mem_ideal_Q2_h_R1_of_mem_ideal_L := fun {_} P hP hmem =>
    FptPurityBadLocus.mem_ideal_Q2_h_R1_of_mem_ideal_L P hP hmem
  F_Z_mem_ideal_R1 := FptPurityBadLocus.F_Z_mem_ideal_R1
