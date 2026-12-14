-- Prove2me | solution 1 for StreamDQI.proposition_C_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:42:22.353612+00:00
-- url     : https://prove2.me/submissions/296bc339-d458-402d-91c4-1d59f8433244

import Mathlib
import Definitions.hex_65.hex_90.Def_StreamDQI_Interpolation

set_option autoImplicit false

open Polynomial

open StreamDQI

namespace P2M_1387d3b5

/-- A finite family of linear functionals with fewer members than the dimension has a common
nonzero zero (rank-nullity). -/
theorem exists_ne_zero_of_card_lt {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Finset (V →ₗ[K] K)) (hT : T.card < Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ ∀ φ ∈ T, φ v = 0 := by
  let L : V →ₗ[K] (T → K) := LinearMap.pi (fun φ : T => (φ : V →ₗ[K] K))
  have hfr : Module.finrank K (T → K) < Module.finrank K V := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hT
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L) hfr
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨v, hv0, fun φ hφ => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hv) ⟨φ, hφ⟩
  simpa [L] using this

end P2M_1387d3b5

theorem solution (q ℓ n : ℕ) [Fact q.Prime] (a : Fin n → ZMod q)
    (ha : Function.Injective a) (F : Fin n → Finset (Sym q ℓ)) (D t K r : ℕ) (hD : 1 ≤ D)
    (ht : 1 ≤ t) (hK : 1 ≤ K) (M : ℝ) (hM : 0 ≤ M)
    (Qs : Submodule (ZMod q) (MvPolynomial (IVar r) (ZMod q)))
    [FiniteDimensional (ZMod q) Qs]
    (hdeg : ∀ Q ∈ Qs, ∀ P : (ZMod q)[X], P.degree < K →
      (specialize P Q).degree < ((D * t : ℕ) : WithBot ℕ))
    (cond : Fin n → Sym q ℓ → Finset (Qs →ₗ[ZMod q] ZMod q))
    (hcard : ∀ i, ∀ y ∈ F i, ((cond i y).card : ℝ) ≤ M)
    (hloc : ∀ i, ∀ y ∈ F i, ∀ Q : Qs, (∀ φ ∈ cond i y, φ Q = 0) →
      ∀ P : (ZMod q)[X], P.degree < K → jet ℓ P (a i) = y →
        (X - C (a i)) ^ D ∣ specialize P (Q : MvPolynomial (IVar r) (ZMod q)))
    (hdim : ((∑ i, (F i).card : ℕ) : ℝ) * M < (Module.finrank (ZMod q) Qs : ℝ)) :
    (∃ Q : Qs, Q ≠ 0 ∧ ∀ i, ∀ y ∈ F i, ∀ φ ∈ cond i y, φ Q = 0) ∧
    (∀ Q : Qs, (∀ i, ∀ y ∈ F i, ∀ φ ∈ cond i y, φ Q = 0) →
      ∀ P : (ZMod q)[X], P.degree < K →
        t ≤ (Finset.univ.filter fun i => jet ℓ P (a i) ∈ F i).card →
          specialize P (Q : MvPolynomial (IVar r) (ZMod q)) = 0) := by
  classical
  constructor
  · -- Part 1: a nonzero common zero of all local conditions.
    let T : Finset (Qs →ₗ[ZMod q] ZMod q) :=
      Finset.univ.biUnion (fun i => (F i).biUnion (cond i))
    have hTcard : (T.card : ℝ) < (Module.finrank (ZMod q) Qs : ℝ) := by
      have h1 : T.card ≤ ∑ i, ∑ y ∈ F i, (cond i y).card := by
        refine (Finset.card_biUnion_le).trans ?_
        exact Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le)
      have h2 : ((∑ i, ∑ y ∈ F i, (cond i y).card : ℕ) : ℝ) ≤
          ((∑ i, (F i).card : ℕ) : ℝ) * M := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun i _ => ?_)
        calc ∑ y ∈ F i, ((cond i y).card : ℝ) ≤ ∑ y ∈ F i, M :=
              Finset.sum_le_sum (fun y hy => hcard i y hy)
          _ = ((F i).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      calc (T.card : ℝ) ≤ ((∑ i, ∑ y ∈ F i, (cond i y).card : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ _ := h2
        _ < _ := hdim
    have hT : T.card < Module.finrank (ZMod q) Qs := by exact_mod_cast hTcard
    obtain ⟨v, hv0, hv⟩ := P2M_1387d3b5.exists_ne_zero_of_card_lt T hT
    refine ⟨v, hv0, fun i y hy φ hφ => hv φ ?_⟩
    simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, y, hy, hφ⟩
  · -- Part 2: too many roots of multiplicity `D` force `F_{Q,P} = 0`.
    intro Q hQ P hP hcardt
    set S := Finset.univ.filter fun i => jet ℓ P (a i) ∈ F i with hS
    have hdvd : (∏ i ∈ S, (X - C (a i)) ^ D) ∣
        specialize P (Q : MvPolynomial (IVar r) (ZMod q)) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        exact (Polynomial.pairwise_coprime_X_sub_C ha hij).pow
      · intro i hi
        have hi' : jet ℓ P (a i) ∈ F i := (Finset.mem_filter.mp hi).2
        exact hloc i _ hi' Q (hQ i _ hi') P hP rfl
    have hdegprod : (∏ i ∈ S, (X - C (a i)) ^ D : (ZMod q)[X]).degree =
        ((S.card * D : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_prod]
      simp [Polynomial.degree_pow, Polynomial.degree_X_sub_C]
    refine Polynomial.eq_zero_of_dvd_of_degree_lt hdvd ?_
    calc (specialize P (Q : MvPolynomial (IVar r) (ZMod q))).degree
        < ((D * t : ℕ) : WithBot ℕ) := hdeg Q Q.2 P hP
      _ ≤ ((S.card * D : ℕ) : WithBot ℕ) := by
        exact_mod_cast (by nlinarith : D * t ≤ S.card * D)
      _ = _ := hdegprod.symm
