-- Prove2me | solution 1 for LineVsPoint.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:24:05.726993+00:00
-- url     : https://prove2.me/submissions/fbcb1a9b-1beb-40a9-8a67-364111a353b2

import Mathlib

set_option autoImplicit false

universe u

namespace P2M_42c95c9c

open MvPolynomial

/-- First-order Taylor expansion of a polynomial in one distinguished variable. -/
theorem taylor1 {F A : Type*} [Field F] [CommRing A] [Algebra F A] {τ : Type*} [DecidableEq τ]
    (B : MvPolynomial τ F) (v : τ → A) (z : τ) (d : A) :
    ∃ E : A, aeval (Function.update v z (v z + d)) B =
      aeval v B + aeval v (pderiv z B) * d + E * d ^ 2 := by
  induction B using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨E1, h1⟩ := hp
    obtain ⟨E2, h2⟩ := hq
    exact ⟨E1 + E2, by simp only [map_add, h1, h2]; ring⟩
  | mul_X p i hp =>
    obtain ⟨E, h⟩ := hp
    by_cases hi : i = z
    · subst hi
      refine ⟨aeval v (pderiv i p) + E * v i + E * d, ?_⟩
      simp only [map_mul, aeval_X, Function.update_self, Derivation.leibniz, pderiv_X_self,
        smul_eq_mul, map_add, h, mul_one]
      ring
    · refine ⟨E * v i, ?_⟩
      simp only [map_mul, aeval_X, Function.update_of_ne hi, Derivation.leibniz,
        pderiv_X_of_ne hi, smul_eq_mul, map_add, h, mul_zero, map_zero]
      ring

theorem abstract_hensel {F A : Type*} [Field F] [CommRing A] [Algebra F A] {τ : Type*}
    [DecidableEq τ]
    (I : Ideal A) (ε : A →ₐ[F] F)
    (hI : ∀ a : A, a - algebraMap F A (ε a) ∈ I) (hIε : ∀ a ∈ I, ε a = 0)
    (D : ℕ → Submodule F A) (hDmono : ∀ k, D k ≤ D (k + 1))
    (hD0 : ∀ c : F, algebraMap F A c ∈ D 0)
    (hE : ∀ k : ℕ, ∀ R ∈ I ^ (k + 1), ∃ h ∈ D (k + 1), h ∈ I ^ (k + 1) ∧ R - h ∈ I ^ (k + 2))
    (hU : ∀ k : ℕ, ∀ δ ∈ D k, δ ∈ I ^ (k + 1) → δ = 0)
    (B : MvPolynomial τ F) (v : τ → A) (z : τ) (α : F)
    (hB : eval (Function.update (ε ∘ v) z α) B = 0)
    (hB' : eval (Function.update (ε ∘ v) z α) (pderiv z B) ≠ 0) (k : ℕ) :
    ∃! Φ : A, Φ ∈ D k ∧ ε Φ = α ∧ aeval (Function.update v z Φ) B ∈ I ^ (k + 1) := by
  set e := Function.update (ε ∘ v) z α with he
  set c := eval e (pderiv z B) with hc
  -- evaluation of substituted polynomials
  have hev : ∀ Φ : A, ε Φ = α → ∀ P : MvPolynomial τ F,
      ε (aeval (Function.update v z Φ) P) = eval e P := by
    intro Φ hΦ P
    rw [comp_aeval_apply, aeval_eq_eval]
    have : (fun i => ε (Function.update v z Φ i)) = e := by
      rw [he, ← hΦ]; exact Function.comp_update ε v z Φ
    rw [this]
  have hmemI : ∀ a : A, ε a = 0 → a ∈ I := by
    intro a ha
    have := hI a
    rwa [ha, map_zero, sub_zero] at this
  -- the derivative term is c modulo I
  have hT : ∀ Φ : A, ε Φ = α →
      aeval (Function.update v z Φ) (pderiv z B) - algebraMap F A c ∈ I := by
    intro Φ hΦ
    have := hI (aeval (Function.update v z Φ) (pderiv z B))
    rwa [hev Φ hΦ] at this
  have hupd : ∀ Φ d : A, Function.update v z (Φ + d) =
      Function.update (Function.update v z Φ) z (Function.update v z Φ z + d) := by
    intro Φ d
    rw [Function.update_self, Function.update_idem]
  have hpow_le : ∀ {a b : ℕ}, a ≤ b → I ^ b ≤ I ^ a := fun h => Ideal.pow_le_pow_right h
  have hsq : ∀ (j : ℕ) (d : A), d ∈ I ^ (j + 1) → d ^ 2 ∈ I ^ (j + 2) := by
    intro j d hd
    have h1 : d ^ 2 ∈ (I ^ (j + 1)) ^ 2 := Ideal.pow_mem_pow hd 2
    rw [← pow_mul] at h1
    exact hpow_le (by omega) h1
  have hmul : ∀ (j : ℕ) (u d : A), u ∈ I → d ∈ I ^ (j + 1) → u * d ∈ I ^ (j + 2) := by
    intro j u d hu hd
    have : u * d ∈ I * I ^ (j + 1) := Ideal.mul_mem_mul hu hd
    rwa [← pow_succ'] at this
  -- existence
  have hex : ∀ k : ℕ, ∃ Φ : A, Φ ∈ D k ∧ ε Φ = α ∧
      aeval (Function.update v z Φ) B ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨algebraMap F A α, hD0 α, AlgHom.commutes ε α, ?_⟩
      rw [zero_add, pow_one]
      apply hmemI
      rw [hev _ (AlgHom.commutes ε α)]
      exact hB
    | succ k ih =>
      obtain ⟨Φ, hΦD, hΦε, hΦS⟩ := ih
      obtain ⟨h, hhD, hhI, hRh⟩ := hE k _ hΦS
      set d : A := -(c⁻¹ • h) with hd
      have hdI : d ∈ I ^ (k + 1) := by
        rw [hd]
        exact Submodule.neg_mem _ (Submodule.smul_of_tower_mem _ c⁻¹ hhI)
      have hhε : ε h = 0 := hIε h (Ideal.pow_le_self (by omega) hhI)
      refine ⟨Φ + d, ?_, ?_, ?_⟩
      · exact Submodule.add_mem _ (hDmono k hΦD)
          (Submodule.neg_mem _ (Submodule.smul_mem _ _ hhD))
      · rw [map_add, hd, map_neg, map_smul, hhε, smul_zero, neg_zero, add_zero, hΦε]
      · obtain ⟨E, hEq⟩ := taylor1 B (Function.update v z Φ) z d
        rw [hupd, hEq]
        have hcd : algebraMap F A c * d = -h := by
          rw [hd, Algebra.smul_def, mul_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hB',
            map_one, one_mul]
        have key : aeval (Function.update v z Φ) B +
            aeval (Function.update v z Φ) (pderiv z B) * d + E * d ^ 2 =
            (aeval (Function.update v z Φ) B - h) +
            (aeval (Function.update v z Φ) (pderiv z B) - algebraMap F A c) * d +
            E * d ^ 2 := by
          rw [sub_mul, hcd]; ring
        rw [key]
        refine Ideal.add_mem _ (Ideal.add_mem _ hRh ?_) ?_
        · exact hmul k _ _ (hT Φ hΦε) hdI
        · exact Ideal.mul_mem_left _ _ (hsq k d hdI)
  obtain ⟨Φ, hΦD, hΦε, hΦS⟩ := hex k
  refine ⟨Φ, ⟨hΦD, hΦε, hΦS⟩, ?_⟩
  rintro Ψ ⟨hΨD, hΨε, hΨS⟩
  set δ := Ψ - Φ with hδ
  have hδD : δ ∈ D k := Submodule.sub_mem _ hΨD hΦD
  have hδ_all : ∀ j, j ≤ k → δ ∈ I ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [zero_add, pow_one]
      apply hmemI
      rw [hδ, map_sub, hΨε, hΦε, sub_self]
    | succ j ih =>
      intro hj
      have hδj := ih (by omega)
      obtain ⟨E, hEq⟩ := taylor1 B (Function.update v z Φ) z δ
      have hΨ : Ψ = Φ + δ := by rw [hδ]; ring
      have hS : aeval (Function.update v z (Φ + δ)) B ∈ I ^ (k + 1) := by rw [← hΨ]; exact hΨS
      rw [hupd, hEq] at hS
      have hcδ : algebraMap F A c * δ =
          (aeval (Function.update v z Φ) B +
            aeval (Function.update v z Φ) (pderiv z B) * δ + E * δ ^ 2) -
          aeval (Function.update v z Φ) B -
          (aeval (Function.update v z Φ) (pderiv z B) - algebraMap F A c) * δ -
          E * δ ^ 2 := by ring
      have hmem : algebraMap F A c * δ ∈ I ^ (j + 1 + 1) := by
        rw [hcδ]
        refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ ?_ ?_) ?_) ?_
        · exact hpow_le (by omega) hS
        · exact hpow_le (by omega) hΦS
        · exact hmul j _ _ (hT Φ hΦε) hδj
        · exact Ideal.mul_mem_left _ _ (hsq j δ hδj)
      have : δ = algebraMap F A c⁻¹ * (algebraMap F A c * δ) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hB', map_one, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ hmem
  have h0 := hU k δ hδD (hδ_all k le_rfl)
  rw [hδ, sub_eq_zero] at h0
  exact h0

end P2M_42c95c9c

open MvPolynomial in
theorem solution :
    ∀ (F : Type u) [Field F] [Fintype F],
      (∀ (B : MvPolynomial (Fin 3) F) (α : F), eval ![0, 0, α] B = 0 →
        eval ![0, 0, α] (pderiv 2 B) ≠ 0 →
        ∀ k : ℕ, ∃! Φ : MvPolynomial (Fin 2) F, Φ.totalDegree ≤ k ∧ eval 0 Φ = α ∧
          bind₁ ![X 0, X 1, Φ] B ∈ (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) F)) ^ (k + 1)) ∧
      (∀ (B : MvPolynomial (Fin 2) F) (α : F), eval ![0, α] B = 0 →
        eval ![0, α] (pderiv 1 B) ≠ 0 →
        ∀ k : ℕ, ∃! φ : Polynomial F, φ.natDegree ≤ k ∧ φ.eval 0 = α ∧
          Polynomial.X ^ (k + 1) ∣ aeval ![Polynomial.X, φ] B) := by
  intro F _ _
  constructor
  · intro B α hB hB' k
    have hspan : (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) F)) =
        idealOfVars (Fin 2) F := by
      unfold idealOfVars
      congr 1
      ext p
      simp [Fin.exists_fin_two, eq_comm]
    rw [hspan]
    set I := idealOfVars (Fin 2) F with hIdef
    have hmem : ∀ (n : ℕ) (p : MvPolynomial (Fin 2) F),
        p ∈ I ^ n ↔ ∀ x : Fin 2 →₀ ℕ, x.degree < n → p.coeff x = 0 :=
      fun n p => mem_pow_idealOfVars_iff' n p
    have hI1 : ∀ p : MvPolynomial (Fin 2) F, p ∈ I ↔ p.coeff 0 = 0 := by
      intro p
      rw [← pow_one I, hmem]
      constructor
      · intro h; exact h 0 (by simp)
      · intro h x hx
        have hx0 : x = 0 := by
          have : x.degree = 0 := by omega
          exact (Finsupp.degree_eq_zero_iff x).mp this
        rw [hx0]; exact h
    have hε : ∀ p : MvPolynomial (Fin 2) F, aeval (0 : Fin 2 → F) p = p.coeff 0 := by
      intro p
      rw [aeval_eq_eval, eval_zero, constantCoeff_eq]
    have hI : ∀ a : MvPolynomial (Fin 2) F,
        a - algebraMap F _ (aeval (0 : Fin 2 → F) a) ∈ I := by
      intro a
      rw [hI1, hε, MvPolynomial.algebraMap_eq, coeff_sub, coeff_C, if_pos rfl, sub_self]
    have hIε : ∀ a ∈ I, aeval (0 : Fin 2 → F) a = 0 := by
      intro a ha
      rw [hε]; exact (hI1 a).mp ha
    have hmono : ∀ k, restrictTotalDegree (Fin 2) F k ≤ restrictTotalDegree (Fin 2) F (k + 1) := by
      intro k p hp
      rw [mem_restrictTotalDegree] at hp ⊢
      omega
    have hD0 : ∀ c : F, algebraMap F _ c ∈ restrictTotalDegree (Fin 2) F 0 := by
      intro c
      rw [mem_restrictTotalDegree, MvPolynomial.algebraMap_eq, totalDegree_C]
    have hE : ∀ k : ℕ, ∀ R ∈ I ^ (k + 1), ∃ h ∈ restrictTotalDegree (Fin 2) F (k + 1),
        h ∈ I ^ (k + 1) ∧ R - h ∈ I ^ (k + 2) := by
      intro k R hR
      refine ⟨homogeneousComponent (k + 1) R, ?_, ?_, ?_⟩
      · rw [mem_restrictTotalDegree]
        exact (homogeneousComponent_isHomogeneous (k + 1) R).totalDegree_le
      · rw [hmem]
        intro x hx
        rw [coeff_homogeneousComponent, if_neg (by omega)]
      · rw [hmem]
        intro x hx
        rw [coeff_sub, coeff_homogeneousComponent]
        by_cases hxk : x.degree = k + 1
        · rw [if_pos hxk, sub_self]
        · rw [if_neg hxk, sub_zero]
          exact (hmem _ _).mp hR x (by omega)
    have hU : ∀ k : ℕ, ∀ δ ∈ restrictTotalDegree (Fin 2) F k, δ ∈ I ^ (k + 1) → δ = 0 := by
      intro k δ hδD hδI
      rw [mem_restrictTotalDegree] at hδD
      ext x
      rw [coeff_zero]
      by_cases hx : x.degree < k + 1
      · exact (hmem _ _).mp hδI x hx
      · apply coeff_eq_zero_of_totalDegree_lt
        have : x.degree = ∑ i ∈ x.support, x i := rfl
        omega
    have hpt : Function.update (⇑(aeval (0 : Fin 2 → F)) ∘
        (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) F)) 2 α = ![0, 0, α] := by
      funext i
      fin_cases i <;> simp
    have hv : ∀ Φ : MvPolynomial (Fin 2) F,
        Function.update (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) F) 2 Φ =
          ![X 0, X 1, Φ] := by
      intro Φ
      funext i
      fin_cases i <;> rfl
    have key := P2M_42c95c9c.abstract_hensel I (aeval (0 : Fin 2 → F)) hI hIε
      (fun k => restrictTotalDegree (Fin 2) F k) hmono hD0 hE hU B
      (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) F) 2 α
      (by rw [hpt]; exact hB) (by rw [hpt]; exact hB') k
    refine (existsUnique_congr fun Φ => ?_).mp key
    rw [mem_restrictTotalDegree, hv Φ]
    exact Iff.rfl
  · intro B α hB hB' k
    set I : Ideal (Polynomial F) := Ideal.span {Polynomial.X} with hIdef
    have hmem : ∀ (n : ℕ) (p : Polynomial F), p ∈ I ^ n ↔ Polynomial.X ^ n ∣ p := by
      intro n p
      rw [hIdef, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hε : ∀ p : Polynomial F, Polynomial.aeval (0 : F) p = p.coeff 0 := by
      intro p
      rw [Polynomial.coe_aeval_eq_eval, Polynomial.coeff_zero_eq_eval_zero]
    have hI : ∀ a : Polynomial F, a - algebraMap F _ (Polynomial.aeval (0 : F) a) ∈ I := by
      intro a
      rw [← pow_one I, hmem, pow_one, hε, Polynomial.algebraMap_eq]
      exact Polynomial.X_dvd_sub_C
    have hIε : ∀ a ∈ I, Polynomial.aeval (0 : F) a = 0 := by
      intro a ha
      rw [← pow_one I, hmem, pow_one, Polynomial.X_dvd_iff] at ha
      rw [hε]; exact ha
    have hmono : ∀ k : ℕ, Polynomial.degreeLE F (k : WithBot ℕ) ≤
        Polynomial.degreeLE F ((k + 1 : ℕ) : WithBot ℕ) := by
      intro k p hp
      rw [Polynomial.mem_degreeLE] at hp ⊢
      exact hp.trans (by exact_mod_cast Nat.le_succ k)
    have hD0 : ∀ c : F, algebraMap F _ c ∈ Polynomial.degreeLE F ((0 : ℕ) : WithBot ℕ) := by
      intro c
      rw [Polynomial.mem_degreeLE, Polynomial.algebraMap_eq]
      exact_mod_cast Polynomial.degree_C_le
    have hE : ∀ k : ℕ, ∀ R ∈ I ^ (k + 1), ∃ h ∈ Polynomial.degreeLE F ((k + 1 : ℕ) : WithBot ℕ),
        h ∈ I ^ (k + 1) ∧ R - h ∈ I ^ (k + 2) := by
      intro k R hR
      rw [hmem, Polynomial.X_pow_dvd_iff] at hR
      refine ⟨Polynomial.monomial (k + 1) (R.coeff (k + 1)), ?_, ?_, ?_⟩
      · rw [Polynomial.mem_degreeLE]
        exact Polynomial.degree_monomial_le _ _
      · rw [hmem, Polynomial.X_pow_dvd_iff]
        intro d hd
        rw [Polynomial.coeff_monomial, if_neg (by omega)]
      · rw [hmem, Polynomial.X_pow_dvd_iff]
        intro d hd
        rw [Polynomial.coeff_sub, Polynomial.coeff_monomial]
        by_cases hdk : k + 1 = d
        · rw [if_pos hdk, hdk, sub_self]
        · rw [if_neg hdk, sub_zero]
          exact hR d (by omega)
    have hU : ∀ k : ℕ, ∀ δ ∈ Polynomial.degreeLE F (k : WithBot ℕ), δ ∈ I ^ (k + 1) → δ = 0 := by
      intro k δ hδD hδI
      rw [Polynomial.mem_degreeLE] at hδD
      rw [hmem, Polynomial.X_pow_dvd_iff] at hδI
      ext d
      rw [Polynomial.coeff_zero]
      by_cases hd : d < k + 1
      · exact hδI d hd
      · apply Polynomial.coeff_eq_zero_of_degree_lt
        exact lt_of_le_of_lt hδD (by exact_mod_cast (by omega : k < d))
    have hpt : Function.update (⇑(Polynomial.aeval (0 : F)) ∘
        (![Polynomial.X, 0] : Fin 2 → Polynomial F)) 1 α =
        ![0, α] := by
      funext i
      fin_cases i <;> simp
    have hv : ∀ φ : Polynomial F,
        Function.update (![Polynomial.X, 0] : Fin 2 → Polynomial F) 1 φ = ![Polynomial.X, φ] := by
      intro φ
      funext i
      fin_cases i <;> rfl
    have key := P2M_42c95c9c.abstract_hensel I (Polynomial.aeval (0 : F)) hI hIε
      (fun k => Polynomial.degreeLE F (k : WithBot ℕ)) hmono hD0 hE hU B
      (![Polynomial.X, 0] : Fin 2 → Polynomial F) 1 α
      (by rw [hpt]; exact hB) (by rw [hpt]; exact hB') k
    refine (existsUnique_congr fun φ => ?_).mp key
    rw [Polynomial.mem_degreeLE, ← Polynomial.natDegree_le_iff_degree_le,
      Polynomial.coe_aeval_eq_eval, hv φ, hmem]
