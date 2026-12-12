-- Prove2me | solution 1 for PSDPolyApprox.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T13:44:49.246145+00:00
-- url     : https://prove2.me/submissions/8ca74a10-f343-42a2-ad9c-d6a718ca9650

import Mathlib
import Theorems.hex_85.hex_f9.Thm_PSDPolyApprox_reduction_to_identity
import Theorems.hex_b9.hex_36.Thm_PSDPolyApprox_slack_submatrix_factorization
import Theorems.hex_0c.hex_a5.Thm_PSDPolyApprox_nonneg_factorization_lower_bound

open Matrix ExtensionComplexity.TSP PSDPolyApprox Filter
open scoped Pointwise
set_option autoImplicit false

namespace PSDLower

/-- With at most one inequality the two residual vectors are comparable. Thus
one of the two extrapolations of any chord remains feasible. -/
lemma extrapolate {ι : Type} [Fintype ι] (P : Set (ι → ℝ)) {r : ℕ}
    (ef : IsEFOfSize P r) (hr : r ≤ 1) (x y : ι → ℝ) (hx : x ∈ P) (hy : y ∈ P)
    (t : ℝ) (ht : 0 ≤ t) :
    x + t • (x-y) ∈ P ∨ y + t • (y-x) ∈ P := by
  obtain ⟨k,p,E,F,g,H,K,b,hs⟩ := ef
  obtain ⟨u,hu,hu'⟩ := (hs x).mp hx
  obtain ⟨v,hv,hv'⟩ := (hs y).mp hy
  have extend (a c : ι → ℝ) (w z : Fin k → ℝ)
      (ha : E *ᵥ a + F *ᵥ w = g) (hc : E *ᵥ c + F *ᵥ z = g)
      (hb : H *ᵥ a + K *ᵥ w ≤ b)
      (hle : H *ᵥ a + K *ᵥ w ≤ H *ᵥ c + K *ᵥ z) :
      a + t • (a-c) ∈ P := by
    apply (hs _).mpr
    refine ⟨w + t • (w-z), ?_, ?_⟩
    · simp only [mulVec_add,mulVec_smul,mulVec_sub]
      ext i
      have ha' := congrFun ha i
      have hc' := congrFun hc i
      simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at *
      linear_combination (1+t)*ha' - t*hc'
    · simp only [mulVec_add,mulVec_smul,mulVec_sub]
      intro i
      have hb' := hb i
      have hle' := hle i
      simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at *
      nlinarith
  have cmp (a c : Fin r → ℝ) : a ≤ c ∨ c ≤ a := by
    by_cases h : a ≤ c
    · exact .inl h
    right
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, a i ≤ c i from h)
    intro j
    have : i = j := Fin.ext (by omega)
    subst j
    exact le_of_not_ge hi
  rcases cmp (H *ᵥ x + K *ᵥ u) (H *ᵥ y + K *ᵥ v) with h | h
  · exact .inl (extend x y u v hu hv hu' h)
  · exact .inr (extend y x v u hv hu hv' h)

lemma atLeastTwo {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : ε < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (P : Set (Fin n × Fin n → ℝ))
    (hin : (1-ε) • shiftedDensity n A ⊆ P) (hout : P ⊆ shiftedDensity n A)
    (hpos : 0 < extensionComplexity P) : 2 ≤ extensionComplexity P := by
  have hne : {r | IsEFOfSize P r}.Nonempty := by
    by_contra h
    rw [extensionComplexity,Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at hpos
    omega
  have hef : IsEFOfSize P (extensionComplexity P) := Nat.sInf_mem hne
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let D (a : Fin n) : Matrix (Fin n) (Fin n) ℝ := diagonal (fun b => if b = a then 1 else 0)
  let x (a : Fin n) := (1-ε) • (D a - A).vec
  have hx (a : Fin n) : x a ∈ P := by
    apply hin
    apply Set.smul_mem_smul_set
    refine ⟨D a - A,⟨D a,⟨?_,?_⟩,rfl⟩,rfl⟩
    · apply posSemidef_diagonal_iff.mpr
      intro b; split <;> norm_num
    · simp [D,trace_diagonal]
  have hb (z : Fin n × Fin n → ℝ) (hz : z ∈ P) :
      0 ≤ z (i,i) + A i i ∧ z (i,i) + A i i ≤ 1 := by
    obtain ⟨_,⟨M,⟨hp,ht⟩,rfl⟩,rfl⟩ := hout hz
    change 0 ≤ M i i - A i i + A i i ∧ M i i - A i i + A i i ≤ 1
    rw [sub_add_cancel, ← ht]
    exact ⟨hp.diag_nonneg,Finset.single_le_sum (f := fun a => M a a)
      (fun a _ => hp.diag_nonneg) (Finset.mem_univ i)⟩
  have hdiff : x i (i,i) - x j (i,i) = 1 - ε := by
    change (1-ε) * (D i i i - A i i) - (1-ε) * (D j i i - A i i) = _
    simp [D,hij]; ring
  have h0 : 0 < 1 - ε := by linarith
  let t := (1-ε)⁻¹
  have hd : t * (x i (i,i) - x j (i,i)) = 1 := by rw [hdiff]; exact inv_mul_cancel₀ h0.ne'
  by_contra! h
  rcases extrapolate P hef (by omega) _ _ (hx i) (hx j) t (inv_nonneg.mpr h0.le) with h | h
  · have h1 := (hb _ h).2
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at h1
    linarith [(hb _ (hx j)).1]
  · have h1 := (hb _ h).1
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at h1
    linarith [(hb _ (hx i)).2]

lemma absorb (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, 0 < x → 2 ≤ y → Real.exp (C*x) ≤ x^2*y →
      Real.exp (c*x) ≤ y := by
  let a := C/2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((Real.tendsto_exp_div_pow_atTop 2).eventually
    (eventually_ge_atTop (1/a^2)))
  let M := max 1 T
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨min a (Real.log 2 * a / M),by positivity,?_⟩
  intro x y hx hy he
  rcases le_total (a*x) M with h | h
  · apply le_trans _ hy
    apply (Real.exp_le_exp.mpr _).trans (Real.exp_log (by norm_num : (0:ℝ)<2)).le
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le)
    rw [div_mul_eq_mul_div,div_le_iff₀ hM]
    linarith [mul_le_mul_of_nonneg_left h hl.le]
  · have ht := hT (a*x) ((le_max_right _ _).trans h)
    have hxt : x^2 ≤ Real.exp (a*x) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_pow] at ht
      exact le_of_mul_le_mul_left (by linarith : a^2*x^2 ≤ a^2 * Real.exp (a*x)) (by positivity)
    apply le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le))
    apply le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right hxt (Real.exp_pos _).le)
    rw [← Real.exp_add, show a*x+a*x = C*x by unfold a; ring]
    exact he
end PSDLower

theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → A.trace = 1 →
      ∀ P : Set (Fin n × Fin n → ℝ), IsPolytope P →
        (1 - ε) • shiftedDensity n A ⊆ P → P ⊆ shiftedDensity n A →
        Real.exp (c * Real.sqrt n) ≤ (extensionComplexity P : ℝ) := by
  obtain ⟨C,hC,hbound⟩ := nonneg_factorization_lower_bound ε hε0 hε1
  obtain ⟨c,hc,h⟩ := PSDLower.absorb C hC
  refine ⟨c,hc,?_⟩
  intro n hn A hA htr P hp hin hout
  have hH : A.IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
    exact hA
  let U := star hH.eigenvectorUnitary
  have hd : ((U.val * A * U.valᵀ)).IsDiag := by
    have he := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at he
    rw [show U.val * A * U.valᵀ = _ from he]
    exact isDiag_diagonal _
  obtain ⟨hq,hl,hu,hxc⟩ := reduction_to_identity n ε hε0 hε1 A hA htr P hp hin hout U.val U.property hd
  have hfac := slack_submatrix_factorization n hn ε hε0 hε1 _ hq hl hu
  have hle := (hbound n hn _ hfac).trans (Nat.cast_le.mpr hxc)
  rw [Nat.cast_mul] at hle
  have hpos : 0 < extensionComplexity P := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero,mul_zero] at hle
    exact (Real.exp_pos _).not_ge hle
  have htwo := PSDLower.atLeastTwo hn hε1 A P hin hout hpos
  apply h _ _ (by positivity) (by exact_mod_cast htwo)
  rw [Real.sq_sqrt (by positivity)]
  exact hle
