-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.quantum_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:30:29.683471+00:00
-- url     : https://prove2.me/submissions/5c59af05-261e-44dc-aeb3-08d71dbfa35b

import Definitions.hex_e7.hex_4e.Def_RandomStreamCI_CodeIntersection_Separation

open scoped BigOperators ComplexConjugate Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QUB


section fourier

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}

/-- The full `F_q`-bilinear pairing on unfolded words. -/
def dotW (y c : Fin n → Fin m → K) : K := ∑ i, ∑ j, y i j * c i j

lemma dotW_comm (y c : Fin n → Fin m → K) : dotW y c = dotW c y := by
  unfold dotW; simp [mul_comm]

lemma dotW_add_left (y y' c : Fin n → Fin m → K) : dotW (y + y') c = dotW y c + dotW y' c := by
  unfold dotW
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [add_mul]

lemma dotW_add_right (y c c' : Fin n → Fin m → K) : dotW y (c + c') = dotW y c + dotW y c' := by
  rw [dotW_comm, dotW_add_left, dotW_comm c, dotW_comm c']

lemma dotW_neg_left (y c : Fin n → Fin m → K) : dotW (-y) c = -dotW y c := by
  unfold dotW; simp [Finset.sum_neg_distrib]

lemma dotW_neg_right (y c : Fin n → Fin m → K) : dotW y (-c) = -dotW y c := by
  rw [dotW_comm, dotW_neg_left, dotW_comm]

lemma dotW_sub_right (y c c' : Fin n → Fin m → K) : dotW y (c - c') = dotW y c - dotW y c' := by
  rw [sub_eq_add_neg, dotW_add_right, dotW_neg_right, ← sub_eq_add_neg]

lemma dotW_smul_left (a : K) (y c : Fin n → Fin m → K) : dotW (a • y) c = a * dotW y c := by
  unfold dotW; simp [Finset.mul_sum, mul_assoc]

lemma dotW_zero_left (c : Fin n → Fin m → K) : dotW 0 c = 0 := by unfold dotW; simp

lemma dotW_single (y : Fin n → Fin m → K) (i : Fin n) (j : Fin m) (v : K) :
    dotW y (Pi.single i (Pi.single j v)) = y i j * v := by
  unfold dotW
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · simp
  · intro i' _ hi'; simp [hi']
  · simp

variable (ψ : AddChar K ℂ)

/-- Additive characters of the word space. -/
def chiW (y c : Fin n → Fin m → K) : ℂ := ψ (dotW y c)

lemma chiW_add_left (y y' c : Fin n → Fin m → K) :
    chiW ψ (y + y') c = chiW ψ y c * chiW ψ y' c := by
  unfold chiW; rw [dotW_add_left, AddChar.map_add_eq_mul]

lemma chiW_add_right (y c c' : Fin n → Fin m → K) :
    chiW ψ y (c + c') = chiW ψ y c * chiW ψ y c' := by
  unfold chiW; rw [dotW_add_right, AddChar.map_add_eq_mul]

lemma chiW_comm (y c : Fin n → Fin m → K) : chiW ψ y c = chiW ψ c y := by
  unfold chiW; rw [dotW_comm]

lemma chiW_neg_right (y c : Fin n → Fin m → K) : chiW ψ y (-c) = conj (chiW ψ y c) := by
  unfold chiW; rw [dotW_neg_right, AddChar.map_neg_eq_conj]

lemma chiW_sub_right (y c c' : Fin n → Fin m → K) :
    chiW ψ y (c - c') = chiW ψ y c * conj (chiW ψ y c') := by
  rw [sub_eq_add_neg, chiW_add_right, chiW_neg_right]

lemma chiW_mul_conj (y c : Fin n → Fin m → K) : chiW ψ y c * conj (chiW ψ y c) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold chiW
  rw [AddChar.norm_apply]; simp

lemma chiW_zero_left (c : Fin n → Fin m → K) : chiW ψ 0 c = 1 := by
  unfold chiW; rw [dotW_zero_left, AddChar.map_zero_eq_one]

/-- Orthogonality of the characters. -/
lemma sum_chiW (hψ : ∃ a, ψ a ≠ 1) (y : Fin n → Fin m → K) :
    ∑ c, chiW ψ y c = if y = 0 then (Fintype.card (Fin n → Fin m → K) : ℂ) else 0 := by
  split_ifs with hy
  · subst hy; simp [chiW_zero_left]
  · obtain ⟨a, ha⟩ := hψ
    have hex : ∃ i j, y i j ≠ 0 := by
      by_contra h
      apply hy
      funext i j
      by_contra h'
      exact h ⟨i, j, h'⟩
    obtain ⟨i, j, hij⟩ := hex
    set c0 : Fin n → Fin m → K := Pi.single i (Pi.single j (a / y i j)) with hc0
    have hdot : dotW y c0 = a := by rw [hc0, dotW_single]; field_simp
    have hne : chiW ψ y c0 ≠ 1 := by unfold chiW; rw [hdot]; exact ha
    have hshift : ∑ c, chiW ψ y c = chiW ψ y c0 * ∑ c, chiW ψ y c := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft c0) _ _ (fun c => by
        simp only [Equiv.coe_addLeft]; rw [chiW_add_right])).symm
    have h1 : (1 - chiW ψ y c0) * ∑ c, chiW ψ y c = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hne
    · exact h

/-- Unitary Fourier transform and its inverse. -/
noncomputable def fourier (f : (Fin n → Fin m → K) → ℂ) (e : Fin n → Fin m → K) : ℂ :=
  ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ)⁻¹ * ∑ c, conj (chiW ψ e c) * f c

noncomputable def ifourier (g : (Fin n → Fin m → K) → ℂ) (c : Fin n → Fin m → K) : ℂ :=
  ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ)⁻¹ * ∑ e, chiW ψ e c * g e

/-- Squared ℓ² norm. -/
def nsq {α : Type*} [Fintype α] (f : α → ℂ) : ℝ := ∑ x, Complex.normSq (f x)

lemma nsq_nonneg {α : Type*} [Fintype α] (f : α → ℂ) : 0 ≤ nsq f :=
  Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _)

lemma sqrt_card_sq : ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ) *
    ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ) =
      (Fintype.card (Fin n → Fin m → K) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp

lemma card_ne_zero' : (Fintype.card (Fin n → Fin m → K) : ℂ) ≠ 0 := by
  have : 0 < Fintype.card (Fin n → Fin m → K) := Fintype.card_pos
  exact_mod_cast this.ne'

lemma ifourier_fourier (hψ : ∃ a, ψ a ≠ 1) (f : (Fin n → Fin m → K) → ℂ) :
    ifourier ψ (fourier ψ f) = f := by
  funext c
  unfold ifourier fourier
  set s : ℂ := ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ) with hs
  have key : ∑ e, chiW ψ e c * (s⁻¹ * ∑ u, conj (chiW ψ e u) * f u) =
      s⁻¹ * ∑ u, f u * ∑ e, chiW ψ (c - u) e := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun e _ => ?_))
    rw [chiW_comm ψ (c - u) e, chiW_sub_right]
    ring
  rw [key]
  simp_rw [sum_chiW ψ hψ]
  rw [Finset.sum_eq_single c]
  · simp only [sub_self, if_true]
    rw [← mul_assoc, ← mul_assoc, ← mul_inv, sqrt_card_sq]
    field_simp [card_ne_zero' (K := K) (n := n) (m := m)]
  · intro u _ hu
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hu)), mul_zero]
  · simp

lemma nsq_eq_re {α : Type*} [Fintype α] (f : α → ℂ) : nsq f = (∑ x, f x * conj (f x)).re := by
  unfold nsq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.mul_conj]; simp

lemma fourier_parseval_c (hψ : ∃ a, ψ a ≠ 1) (f : (Fin n → Fin m → K) → ℂ) :
    ∑ e, fourier ψ f e * conj (fourier ψ f e) = ∑ u, f u * conj (f u) := by
  unfold fourier
  set s : ℂ := ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ) with hs
  have hsc : conj s = s := by rw [hs, Complex.conj_ofReal]
  have key : ∀ e, (s⁻¹ * ∑ u, conj (chiW ψ e u) * f u) * conj (s⁻¹ * ∑ u, conj (chiW ψ e u) * f u)
      = s⁻¹ * s⁻¹ * ∑ u, ∑ u', f u * conj (f u') * chiW ψ (u' - u) e := by
    intro e
    rw [map_mul, map_inv₀, hsc, map_sum]
    rw [show (s⁻¹ * ∑ u, conj (chiW ψ e u) * f u) * (s⁻¹ * ∑ u, conj (conj (chiW ψ e u) * f u))
        = s⁻¹ * s⁻¹ * ((∑ u, conj (chiW ψ e u) * f u) * (∑ u, conj (conj (chiW ψ e u) * f u)))
        by ring]
    congr 1
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun u' _ => ?_))
    rw [map_mul, Complex.conj_conj, chiW_comm ψ (u' - u) e, chiW_sub_right]
    ring
  simp_rw [key]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have inner : ∀ u, ∑ e, ∑ u', f u * conj (f u') * chiW ψ (u' - u) e =
      f u * conj (f u) * (Fintype.card (Fin n → Fin m → K) : ℂ) := by
    intro u
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_chiW ψ hψ]
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'; rw [if_neg (sub_ne_zero.mpr hu'), mul_zero]
    · simp
  simp_rw [inner]
  rw [← Finset.sum_mul]
  have hss : s⁻¹ * s⁻¹ * (Fintype.card (Fin n → Fin m → K) : ℂ) = 1 := by
    rw [← mul_inv, sqrt_card_sq]
    exact inv_mul_cancel₀ (card_ne_zero' (K := K) (n := n) (m := m))
  calc s⁻¹ * s⁻¹ * ((∑ i, f i * conj (f i)) * (Fintype.card (Fin n → Fin m → K) : ℂ))
      = (s⁻¹ * s⁻¹ * (Fintype.card (Fin n → Fin m → K) : ℂ)) * ∑ i, f i * conj (f i) := by ring
    _ = ∑ u, f u * conj (f u) := by rw [hss, one_mul]

lemma nsq_fourier (hψ : ∃ a, ψ a ≠ 1) (f : (Fin n → Fin m → K) → ℂ) :
    nsq (fourier ψ f) = nsq f := by
  rw [nsq_eq_re, nsq_eq_re, fourier_parseval_c ψ hψ]

lemma ifourier_eq_conj (g : (Fin n → Fin m → K) → ℂ) (c : Fin n → Fin m → K) :
    ifourier ψ g c = conj (fourier ψ (fun e => conj (g e)) c) := by
  unfold ifourier fourier
  rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [map_mul, Complex.conj_conj, Complex.conj_conj, chiW_comm]

lemma nsq_ifourier (hψ : ∃ a, ψ a ≠ 1) (g : (Fin n → Fin m → K) → ℂ) :
    nsq (ifourier ψ g) = nsq g := by
  have h1 : nsq (ifourier ψ g) = nsq (fourier ψ (fun e => conj (g e))) := by
    unfold nsq
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [ifourier_eq_conj, Complex.normSq_conj]
  rw [h1, nsq_fourier ψ hψ]
  unfold nsq
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Complex.normSq_conj]

lemma fourier_add (f g : (Fin n → Fin m → K) → ℂ) :
    fourier ψ (f + g) = fourier ψ f + fourier ψ g := by
  funext e; unfold fourier
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma ifourier_add (f g : (Fin n → Fin m → K) → ℂ) :
    ifourier ψ (f + g) = ifourier ψ f + ifourier ψ g := by
  funext e; unfold ifourier
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma ifourier_sub (f g : (Fin n → Fin m → K) → ℂ) :
    ifourier ψ (f - g) = ifourier ψ f - ifourier ψ g := by
  funext e; unfold ifourier
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

end fourier

section duality

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}

/-- The dual code as a finset, as in `CodeParameters.dual`. -/
def dualSet (C : Finset (Fin n → Fin m → K)) : Finset (Fin n → Fin m → K) :=
  Finset.univ.filter (fun x => ∀ c ∈ C, dotW x c = 0)

lemma mem_dualSet (C : Finset (Fin n → Fin m → K)) (x : Fin n → Fin m → K) :
    x ∈ dualSet C ↔ ∀ c ∈ C, dotW x c = 0 := by
  unfold dualSet; simp

lemma dualSet_add (C : Finset (Fin n → Fin m → K)) {x y : Fin n → Fin m → K}
    (hx : x ∈ dualSet C) (hy : y ∈ dualSet C) : x + y ∈ dualSet C := by
  rw [mem_dualSet] at *
  intro c hc; rw [dotW_add_left, hx c hc, hy c hc, add_zero]

lemma dualSet_neg (C : Finset (Fin n → Fin m → K)) {x : Fin n → Fin m → K}
    (hx : x ∈ dualSet C) : -x ∈ dualSet C := by
  rw [mem_dualSet] at *
  intro c hc; rw [dotW_neg_left, hx c hc, neg_zero]

lemma dualSet_sub (C : Finset (Fin n → Fin m → K)) {x y : Fin n → Fin m → K}
    (hx : x ∈ dualSet C) (hy : y ∈ dualSet C) : x - y ∈ dualSet C := by
  rw [sub_eq_add_neg]; exact dualSet_add C hx (dualSet_neg C hy)

lemma dualSet_smul (C : Finset (Fin n → Fin m → K)) (a : K) {x : Fin n → Fin m → K}
    (hx : x ∈ dualSet C) : a • x ∈ dualSet C := by
  rw [mem_dualSet] at *
  intro c hc; rw [dotW_smul_left, hx c hc, mul_zero]

lemma zero_mem_dualSet (C : Finset (Fin n → Fin m → K)) : (0 : Fin n → Fin m → K) ∈ dualSet C := by
  rw [mem_dualSet]; intro c _; exact dotW_zero_left c

lemma expand_word (c : Fin n → Fin m → K) :
    c = ∑ i, ∑ j, c i j • (Pi.single i (Pi.single j (1 : K)) : Fin n → Fin m → K) := by
  funext i' j'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single j']
    · simp
    · intro j _ hj; simp [Pi.single_apply, Ne.symm hj]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _; simp [Pi.single_apply, Ne.symm hi]
  · simp

/-- Separation: a word outside a linear code pairs nontrivially with some dual word. -/
lemma exists_dual_ne (V : Submodule K (Fin n → Fin m → K)) (C : Finset (Fin n → Fin m → K))
    (hC : ∀ c, c ∈ C ↔ c ∈ V) (c : Fin n → Fin m → K) (hc : c ∉ C) :
    ∃ x ∈ dualSet C, dotW x c ≠ 0 := by
  have hcV : c ∉ V := fun h => hc ((hC c).mpr h)
  have h := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V c).not.mpr hcV
  have h' : ∃ φ ∈ V.dualAnnihilator, φ c ≠ 0 := by
    by_contra hne
    apply h
    intro φ hφ
    by_contra h0
    exact hne ⟨φ, hφ, h0⟩
  obtain ⟨φ, hφ, hφc⟩ := h'
  set x : Fin n → Fin m → K := fun i j => φ (Pi.single i (Pi.single j (1 : K))) with hx
  have hdot : ∀ c', dotW x c' = φ c' := by
    intro c'
    conv_rhs => rw [expand_word c']
    rw [map_sum]
    unfold dotW
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, smul_eq_mul, hx, mul_comm]
  refine ⟨x, ?_, by rw [hdot]; exact hφc⟩
  rw [mem_dualSet]
  intro c' hc'
  rw [hdot]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ c' ((hC c').mp hc')

variable (ψ : AddChar K ℂ)

/-- Poisson summation over the dual code. -/
lemma sum_dual_chi (hψ : ∃ a, ψ a ≠ 1) (V : Submodule K (Fin n → Fin m → K))
    (C : Finset (Fin n → Fin m → K)) (hC : ∀ c, c ∈ C ↔ c ∈ V) (c : Fin n → Fin m → K) :
    ∑ x ∈ dualSet C, chiW ψ x c = if c ∈ C then ((dualSet C).card : ℂ) else 0 := by
  split_ifs with hc
  · have : ∀ x ∈ dualSet C, chiW ψ x c = 1 := by
      intro x hx
      unfold chiW
      rw [(mem_dualSet C x).mp hx c hc, AddChar.map_zero_eq_one]
    rw [Finset.sum_congr rfl this]; simp
  · obtain ⟨x1, hx1, hne⟩ := exists_dual_ne V C hC c hc
    obtain ⟨a, ha⟩ := hψ
    set x0 := (a / dotW x1 c) • x1 with hx0
    have hx0mem : x0 ∈ dualSet C := dualSet_smul C _ hx1
    have hdot : dotW x0 c = a := by rw [hx0, dotW_smul_left]; field_simp
    have hchi : chiW ψ x0 c ≠ 1 := by unfold chiW; rw [hdot]; exact ha
    have hshift : ∑ x ∈ dualSet C, chiW ψ x c = chiW ψ x0 c * ∑ x ∈ dualSet C, chiW ψ x c := by
      rw [Finset.mul_sum]
      symm
      apply Finset.sum_nbij' (fun x => x + x0) (fun x => x - x0)
      · intro x hx; exact dualSet_add C hx hx0mem
      · intro x hx; exact dualSet_sub C hx hx0mem
      · intro x _; simp
      · intro x _; simp
      · intro x _; rw [chiW_add_left, mul_comm]
    have h1 : (1 - chiW ψ x0 c) * ∑ x ∈ dualSet C, chiW ψ x c = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hchi
    · exact h

end duality

section ineq

variable {α' : Type*}

lemma normSq_add_ge (a b : ℂ) (θ : ℝ) (hθ : 0 < θ) :
    (1 - θ) * Complex.normSq a - Complex.normSq b / θ ≤ Complex.normSq (a + b) := by
  rw [Complex.normSq_add]
  have hre : -(‖a‖ * ‖b‖) ≤ (a * conj b).re := by
    have h1 := Complex.abs_re_le_norm (a * conj b)
    rw [norm_mul, Complex.norm_conj] at h1
    have := neg_abs_le (a * conj b).re
    linarith
  have ha : Complex.normSq a = ‖a‖^2 := Complex.normSq_eq_norm_sq a
  have hb : Complex.normSq b = ‖b‖^2 := Complex.normSq_eq_norm_sq b
  rw [ha, hb]
  have hx := norm_nonneg a
  have hy := norm_nonneg b
  have key : 2 * (‖a‖ * ‖b‖) ≤ θ * ‖a‖^2 + ‖b‖^2 / θ := by
    have h0 : 0 ≤ (θ * ‖a‖ - ‖b‖)^2 := sq_nonneg _
    rw [div_eq_mul_inv]
    have hθinv : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ.ne'
    nlinarith [inv_pos.mpr hθ, sq_nonneg (θ * ‖a‖ - ‖b‖)]
  have h3 : ‖b‖^2 / θ ≥ 0 := by positivity
  nlinarith

lemma normSq_sub_le (a b : ℂ) :
    Complex.normSq (a - b) ≤ 2 * Complex.normSq a + 2 * Complex.normSq b := by
  rw [Complex.normSq_sub]
  have hre : (a * conj b).re ≥ -(‖a‖ * ‖b‖) := by
    have h1 := Complex.abs_re_le_norm (a * conj b)
    rw [norm_mul, Complex.norm_conj] at h1
    have := neg_abs_le (a * conj b).re
    linarith
  have ha : Complex.normSq a = ‖a‖^2 := Complex.normSq_eq_norm_sq a
  have hb : Complex.normSq b = ‖b‖^2 := Complex.normSq_eq_norm_sq b
  rw [ha, hb]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

end ineq

section yz

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
variable (ψ : AddChar K ℂ) (C : Finset (Fin n → Fin m → K))
  (Dec : (Fin n → Fin m → K) → (Fin n → Fin m → K))

/-- Decode-and-uncompute map (first register projected on zero). -/
noncomputable def Rmap (h : (Fin n → Fin m → K) → ℂ) (y : Fin n → Fin m → K) : ℂ :=
  ((Real.sqrt (dualSet C).card : ℝ) : ℂ)⁻¹ * (if Dec y ∈ dualSet C then h (y - Dec y) else 0)

/-- The ideal state over the dual cosets. -/
noncomputable def psiD (h : (Fin n → Fin m → K) → ℂ) (y : Fin n → Fin m → K) : ℂ :=
  ((Real.sqrt (dualSet C).card : ℝ) : ℂ)⁻¹ * ∑ x ∈ dualSet C, h (y - x)

/-- Error patterns that are decoded correctly for every dual codeword. -/
def GoodE (e : Fin n → Fin m → K) : Prop := ∀ x ∈ dualSet C, Dec (x + e) = x

noncomputable def Tmap (f : (Fin n → Fin m → K) → ℂ) : (Fin n → Fin m → K) → ℂ :=
  ifourier ψ (Rmap C Dec (fourier ψ f))

lemma dual_card_pos : 0 < (dualSet C).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_dualSet C⟩

lemma fiber_card_le (e : Fin n → Fin m → K) :
    (Finset.univ.filter (fun y => Dec y ∈ dualSet C ∧ y - Dec y = e)).card ≤ (dualSet C).card := by
  apply Finset.card_le_card_of_injOn Dec
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter] at hy
    exact hy.2.1
  · intro y hy y' hy' h
    rw [Finset.mem_coe, Finset.mem_filter] at hy hy'
    have h1 : y = e + Dec y := by rw [← hy.2.2]; abel
    have h2 : y' = e + Dec y' := by rw [← hy'.2.2]; abel
    rw [h1, h2, h]

lemma fiber_card_good (e : Fin n → Fin m → K) (he : GoodE C Dec e) :
    (Finset.univ.filter (fun y => Dec y ∈ dualSet C ∧ y - Dec y = e)).card = (dualSet C).card := by
  apply le_antisymm (fiber_card_le C Dec e)
  apply Finset.card_le_card_of_injOn (fun x => x + e)
  · intro x hx
    rw [Finset.mem_coe] at hx
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [he x hx]; exact hx
    · rw [he x hx]; simp
  · intro x _ x' _ h
    simpa using h

lemma sum_fiber (F : (Fin n → Fin m → K) → ℝ) :
    ∑ y, (if Dec y ∈ dualSet C then F (y - Dec y) else 0) =
      ∑ e, F e * ((Finset.univ.filter (fun y => Dec y ∈ dualSet C ∧ y - Dec y = e)).card : ℝ) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun y => y - Dec y)
    (fun y => if Dec y ∈ dualSet C then F (y - Dec y) else 0)]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases h1 : y - Dec y = e <;> by_cases h2 : Dec y ∈ dualSet C <;> simp [h1, h2]

lemma nsq_Rmap_eq (h : (Fin n → Fin m → K) → ℂ) :
    nsq (Rmap C Dec h) = ((dualSet C).card : ℝ)⁻¹ *
      ∑ e, Complex.normSq (h e) *
        ((Finset.univ.filter (fun y => Dec y ∈ dualSet C ∧ y - Dec y = e)).card : ℝ) := by
  unfold nsq Rmap
  have hD := dual_card_pos C
  have hs : Complex.normSq (((Real.sqrt (dualSet C).card : ℝ) : ℂ)⁻¹) = ((dualSet C).card : ℝ)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp_rw [Complex.normSq_mul, hs]
  rw [← Finset.mul_sum, ← sum_fiber C Dec (fun e => Complex.normSq (h e))]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs <;> simp

lemma nsq_Rmap_le (h : (Fin n → Fin m → K) → ℂ) : nsq (Rmap C Dec h) ≤ nsq h := by
  rw [nsq_Rmap_eq]
  have hD : (0:ℝ) < (dualSet C).card := by exact_mod_cast dual_card_pos C
  rw [inv_mul_le_iff₀ hD, nsq, Finset.mul_sum]
  refine Finset.sum_le_sum (fun e _ => ?_)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  exact_mod_cast fiber_card_le C Dec e

lemma Rmap_eq_psiD (g : (Fin n → Fin m → K) → ℂ) (hg : ∀ e, g e ≠ 0 → GoodE C Dec e) :
    Rmap C Dec g = psiD C g := by
  funext y
  unfold Rmap psiD
  congr 1
  split_ifs with hy
  · rw [Finset.sum_eq_single_of_mem (Dec y) hy]
    intro x hx hne
    by_contra h0
    have := hg _ h0 x hx
    apply hne
    rw [← this]; congr 1; abel
  · symm
    apply Finset.sum_eq_zero
    intro x hx
    by_contra h0
    have := hg _ h0 x hx
    apply hy
    have e1 : x + (y - x) = y := by abel
    rw [e1] at this
    rw [this]; exact hx

lemma nsq_psiD_good (g : (Fin n → Fin m → K) → ℂ) (hg : ∀ e, g e ≠ 0 → GoodE C Dec e) :
    nsq (psiD C g) = nsq g := by
  rw [← Rmap_eq_psiD C Dec g hg, nsq_Rmap_eq]
  have hD : (0:ℝ) < (dualSet C).card := by exact_mod_cast dual_card_pos C
  rw [nsq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases he : g e = 0
  · rw [he]; simp
  · rw [fiber_card_good C Dec e (hg e he)]
    field_simp

lemma ifourier_psiD (h : (Fin n → Fin m → K) → ℂ) (c : Fin n → Fin m → K) :
    ifourier ψ (psiD C h) c = ((Real.sqrt (dualSet C).card : ℝ) : ℂ)⁻¹ *
      (∑ x ∈ dualSet C, chiW ψ x c) * ifourier ψ h c := by
  unfold ifourier psiD
  set S : ℂ := ((Real.sqrt (Fintype.card (Fin n → Fin m → K)) : ℝ) : ℂ)
  set s : ℂ := ((Real.sqrt (dualSet C).card : ℝ) : ℂ)
  have key : ∑ y, chiW ψ y c * (s⁻¹ * ∑ x ∈ dualSet C, h (y - x)) =
      s⁻¹ * ∑ x ∈ dualSet C, chiW ψ x c * ∑ e, chiW ψ e c * h e := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Fintype.sum_equiv (Equiv.addRight x) (fun e => s⁻¹ * (chiW ψ x c * (chiW ψ e c * h e)))
      (fun y => chiW ψ y c * (s⁻¹ * h (y - x)))]
    intro e
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [chiW_comm ψ (e + x) c, chiW_add_right, chiW_comm ψ c e, chiW_comm ψ c x]
    ring
  rw [key]
  rw [← Finset.sum_mul]
  ring

lemma psiD_add (g b : (Fin n → Fin m → K) → ℂ) : psiD C (g + b) = psiD C g + psiD C b := by
  funext y; unfold psiD; simp [Finset.sum_add_distrib, mul_add]

lemma Rmap_add (g b : (Fin n → Fin m → K) → ℂ) : Rmap C Dec (g + b) = Rmap C Dec g + Rmap C Dec b := by
  funext y; simp only [Rmap, Pi.add_apply]; split_ifs <;> ring

lemma nsq_Tmap_le (hψ : ∃ a, ψ a ≠ 1) (f : (Fin n → Fin m → K) → ℂ) :
    nsq (Tmap ψ C Dec f) ≤ nsq f := by
  unfold Tmap
  rw [nsq_ifourier ψ hψ]
  calc nsq (Rmap C Dec (fourier ψ f)) ≤ nsq (fourier ψ f) := nsq_Rmap_le C Dec _
    _ = nsq f := nsq_fourier ψ hψ f

lemma nsq_add_ge {α' : Type*} [Fintype α'] (f g : α' → ℂ) (θ : ℝ) (hθ : 0 < θ) :
    (1 - θ) * nsq f - nsq g / θ ≤ nsq (f + g) := by
  unfold nsq
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun x _ => normSq_add_ge (f x) (g x) θ hθ)

lemma nsq_sub_le {α' : Type*} [Fintype α'] (f g : α' → ℂ) : nsq (f - g) ≤ 2 * nsq f + 2 * nsq g := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun x _ => normSq_sub_le (f x) (g x))

/-- The Yamakawa–Zhandry post-processing succeeds up to the bad-noise mass. -/
lemma yz_bound (hψ : ∃ a, ψ a ≠ 1) (V : Submodule K (Fin n → Fin m → K))
    (hC : ∀ c, c ∈ C ↔ c ∈ V) (τ : (Fin n → Fin m → K) → ℂ) (hτ1 : nsq τ = 1)
    (S : (Fin n → Fin m → K) → Prop) (hS : ∀ c, τ c ≠ 0 → S c) (θ : ℝ) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) :
    (1 - θ)^2 * (1 - nsq (fun e => if GoodE C Dec e then 0 else fourier ψ τ e)) -
        3 * (nsq (fun e => if GoodE C Dec e then 0 else fourier ψ τ e) +
          nsq (psiD C (fun e => if GoodE C Dec e then 0 else fourier ψ τ e))) / θ ≤
      ∑ c, (if c ∈ C ∧ S c then Complex.normSq (Tmap ψ C Dec τ c) else 0) := by
  set hh := fourier ψ τ with hhh
  set b : (Fin n → Fin m → K) → ℂ := fun e => if GoodE C Dec e then 0 else hh e with hb
  set g : (Fin n → Fin m → K) → ℂ := fun e => if GoodE C Dec e then hh e else 0 with hg
  have hgb : hh = g + b := by
    funext e; simp only [hg, hb, Pi.add_apply]; split_ifs <;> simp
  have hgsupp : ∀ e, g e ≠ 0 → GoodE C Dec e := by
    intro e he; by_contra h; apply he; simp [hg, h]
  set w := ifourier ψ (psiD C hh) with hw
  set δ := ifourier ψ (Rmap C Dec b - psiD C b) with hδ
  have hT : Tmap ψ C Dec τ = w + δ := by
    unfold Tmap
    rw [← hhh, hw, hδ, hgb, Rmap_add, Rmap_eq_psiD C Dec g hgsupp, psiD_add, ← ifourier_add]
    congr 1
    funext y; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hwc : ∀ c, w c ≠ 0 → c ∈ C ∧ S c := by
    intro c hc
    rw [hw, ifourier_psiD, sum_dual_chi ψ hψ V C hC c, hhh, ifourier_fourier ψ hψ] at hc
    by_cases hcC : c ∈ C
    · refine ⟨hcC, hS c ?_⟩
      intro h0; apply hc; rw [h0]; ring
    · exfalso; apply hc; rw [if_neg hcC]; ring
  -- the valid part of w + δ
  have hP : (1 - θ) * nsq w - nsq δ / θ ≤
      ∑ c, (if c ∈ C ∧ S c then Complex.normSq (Tmap ψ C Dec τ c) else 0) := by
    rw [hT]
    have h1 : nsq w = ∑ c, (if c ∈ C ∧ S c then Complex.normSq (w c) else 0) := by
      unfold nsq
      refine Finset.sum_congr rfl (fun c _ => ?_)
      split_ifs with hv
      · rfl
      · by_cases h0 : w c = 0
        · rw [h0]; simp
        · exact absurd (hwc c h0) hv
    have h2 : ∑ c, (if c ∈ C ∧ S c then Complex.normSq (δ c) else 0) ≤ nsq δ := by
      unfold nsq
      exact Finset.sum_le_sum (fun c _ => by split_ifs <;> simp [Complex.normSq_nonneg])
    rw [h1]
    have h3 : (1 - θ) * (∑ c, (if c ∈ C ∧ S c then Complex.normSq (w c) else 0)) -
        (∑ c, (if c ∈ C ∧ S c then Complex.normSq (δ c) else 0)) / θ ≤
        ∑ c, (if c ∈ C ∧ S c then Complex.normSq ((w + δ) c) else 0) := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun c _ => ?_)
      split_ifs
      · exact normSq_add_ge (w c) (δ c) θ hθ0
      · simp
    have h4 : nsq δ / θ ≥ (∑ c, (if c ∈ C ∧ S c then Complex.normSq (δ c) else 0)) / θ :=
      div_le_div_of_nonneg_right h2 hθ0.le
    linarith
  -- norms
  have hnw : (1 - θ) * nsq g - nsq (psiD C b) / θ ≤ nsq w := by
    rw [hw, nsq_ifourier ψ hψ, hgb, psiD_add, ← nsq_psiD_good C Dec g hgsupp]
    exact nsq_add_ge _ _ θ hθ0
  have hng : nsq g = 1 - nsq b := by
    have h1 : nsq hh = 1 := by rw [hhh, nsq_fourier ψ hψ, hτ1]
    have h2 : nsq hh = nsq g + nsq b := by
      unfold nsq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [hg, hb]; split_ifs <;> simp
    linarith
  have hnd : nsq δ ≤ 2 * nsq b + 2 * nsq (psiD C b) := by
    rw [hδ, nsq_ifourier ψ hψ]
    have := nsq_sub_le (Rmap C Dec b) (psiD C b)
    have := nsq_Rmap_le C Dec b
    linarith
  have hb0 := nsq_nonneg b
  have hp0 := nsq_nonneg (psiD C b)
  have hθ' : 0 ≤ 1 - θ := by linarith
  have e1 : (1 - θ) * nsq w ≥ (1 - θ) * ((1 - θ) * (1 - nsq b) - nsq (psiD C b) / θ) := by
    rw [← hng]; exact mul_le_mul_of_nonneg_left hnw hθ'
  have e2 : (1 - θ) * (nsq (psiD C b) / θ) ≤ nsq (psiD C b) / θ := by
    have : 0 ≤ nsq (psiD C b) / θ := div_nonneg hp0 hθ0.le
    nlinarith
  have e3 : nsq δ / θ ≤ (2 * nsq b + 2 * nsq (psiD C b)) / θ :=
    div_le_div_of_nonneg_right hnd hθ0.le
  have e4 : 3 * (nsq b + nsq (psiD C b)) / θ = nsq (psiD C b) / θ +
      (2 * nsq b + 2 * nsq (psiD C b)) / θ + nsq b / θ := by ring
  have e5 : 0 ≤ nsq b / θ := div_nonneg hb0 hθ0.le
  nlinarith

end yz



section coord

variable {Al : Type} [Fintype Al] [DecidableEq Al]

/-- The normalized indicator of the ones of a Boolean function. -/
noncomputable def tau1 (h : Al → Bool) (u : Al) : ℝ :=
  if h u = true then (Real.sqrt ((Finset.univ.filter (fun v => h v = true)).card))⁻¹ else 0

lemma tau1_nonneg (h : Al → Bool) (u : Al) : 0 ≤ tau1 h u := by
  unfold tau1; split_ifs <;> positivity

lemma sum_tau1_sq (h : Al → Bool) :
    ∑ u, tau1 h u ^ 2 = if (Finset.univ.filter (fun v => h v = true)).Nonempty then 1 else 0 := by
  set F := Finset.univ.filter (fun v => h v = true) with hF
  have : ∀ u, tau1 h u ^ 2 = if h u = true then ((F.card : ℝ))⁻¹ else 0 := by
    intro u; unfold tau1
    split_ifs
    · rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  simp_rw [this]
  rw [← Finset.sum_filter, ← hF, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hne
  · have : (0:ℝ) < F.card := by exact_mod_cast hne.card_pos
    field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma sum_tau1 (h : Al → Bool) :
    (∑ u, tau1 h u) ^ 2 = ((Finset.univ.filter (fun v => h v = true)).card : ℝ) := by
  set F := Finset.univ.filter (fun v => h v = true) with hF
  have : ∀ u, tau1 h u = if h u = true then (Real.sqrt F.card)⁻¹ else 0 := fun u => rfl
  simp_rw [this]
  rw [← Finset.sum_filter, ← hF, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · rw [h0]; simp
  · have hp : (0:ℝ) < F.card := by exact_mod_cast hpos
    rw [mul_pow, inv_pow, Real.sq_sqrt hp.le]
    field_simp

/-- Precomposition with a permutation of the alphabet. -/
lemma tau1_perm (σ : Equiv.Perm Al) (h : Al → Bool) (u : Al) :
    tau1 (h ∘ σ) u = tau1 h (σ u) := by
  unfold tau1
  have hc : (Finset.univ.filter (fun v => (h ∘ σ) v = true)).card =
      (Finset.univ.filter (fun v => h v = true)).card := by
    apply Finset.card_bij (fun v _ => σ v)
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hv ⊢; exact hv
    · intro v _ v' _ h; exact σ.injective h
    · intro w hw
      refine ⟨σ.symm w, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hw ⊢
      simpa using hw
  rw [hc]; rfl

/-- The pair moments of the normalized indicator. -/
noncomputable def gam (u v : Al) : ℝ := ∑ h : Al → Bool, tau1 h u * tau1 h v

lemma gam_perm (σ : Equiv.Perm Al) (u v : Al) : gam (σ u) (σ v) = gam u v := by
  unfold gam
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl Bool))]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have e : (Equiv.arrowCongr σ (Equiv.refl Bool)) h = h ∘ σ.symm := by
    funext x; simp [Equiv.arrowCongr_apply]
  rw [e, tau1_perm, tau1_perm]
  simp

lemma gam_diag (u u' : Al) : gam u u = gam u' u' := by
  have := gam_perm (Equiv.swap u u') u u
  rw [Equiv.swap_apply_left] at this
  exact this.symm

lemma gam_off (u v u' v' : Al) (huv : u ≠ v) (huv' : u' ≠ v') : gam u v = gam u' v' := by
  set σ1 := Equiv.swap u u' with hσ1
  have hv1 : σ1 v ≠ u' := by
    intro h
    have : v = σ1.symm u' := by rw [← h]; simp
    rw [hσ1, Equiv.symm_swap, Equiv.swap_apply_right] at this
    exact huv this.symm
  set σ2 := Equiv.swap (σ1 v) v' with hσ2
  have h1 : (σ1.trans σ2) u = u' := by
    simp only [Equiv.trans_apply, hσ1, Equiv.swap_apply_left]
    rw [hσ2]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hv1) huv'
  have h2 : (σ1.trans σ2) v = v' := by
    simp only [Equiv.trans_apply]
    rw [hσ2, Equiv.swap_apply_left]
  have := gam_perm (σ1.trans σ2) u v
  rw [h1, h2] at this
  exact this.symm

end coord

section coordF

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
variable (ψ : AddChar K ℂ)

def dot1 (a u : Fin m → K) : K := ∑ j, a j * u j

noncomputable def chi1 (a u : Fin m → K) : ℂ := ψ (dot1 a u)

lemma chi1_add_right (a u u' : Fin m → K) : chi1 ψ a (u + u') = chi1 ψ a u * chi1 ψ a u' := by
  unfold chi1 dot1
  rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl (fun j _ => ?_); simp [mul_add]

lemma chi1_mul_conj (a u : Fin m → K) : chi1 ψ a u * conj (chi1 ψ a u) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold chi1; rw [AddChar.norm_apply]; simp

lemma chi1_neg_right (a u : Fin m → K) : chi1 ψ a (-u) = conj (chi1 ψ a u) := by
  unfold chi1 dot1
  rw [← AddChar.map_neg_eq_conj]; congr 1
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_); simp

lemma chi1_sub_left (a a' u : Fin m → K) :
    chi1 ψ a u * conj (chi1 ψ a' u) = chi1 ψ (a - a') u := by
  unfold chi1 dot1
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_); simp; ring

lemma chi1_zero_left (u : Fin m → K) : chi1 ψ 0 u = 1 := by
  unfold chi1 dot1; simp

lemma exists_chi1_ne (hψ : ∃ a, ψ a ≠ 1) (b : Fin m → K) (hb : b ≠ 0) :
    ∃ w, chi1 ψ b w ≠ 1 := by
  obtain ⟨a, ha⟩ := hψ
  have hex : ∃ j, b j ≠ 0 := by
    by_contra h
    apply hb; funext j; by_contra h'; exact h ⟨j, h'⟩
  obtain ⟨j, hj⟩ := hex
  refine ⟨Pi.single j (a / b j), ?_⟩
  unfold chi1 dot1
  rw [Finset.sum_eq_single j]
  · simp; field_simp; exact ha
  · intro j' _ hj'; simp [hj']
  · simp

lemma sum_chi1 (hψ : ∃ a, ψ a ≠ 1) (b : Fin m → K) (hb : b ≠ 0) :
    ∑ u, chi1 ψ b u = 0 := by
  obtain ⟨w, hw⟩ := exists_chi1_ne ψ hψ b hb
  have hshift : ∑ u, chi1 ψ b u = chi1 ψ b w * ∑ u, chi1 ψ b u := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun c => by
      simp only [Equiv.coe_addLeft]; rw [chi1_add_right])).symm
  have h1 : (1 - chi1 ψ b w) * ∑ u, chi1 ψ b u = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hw
  · exact h

/-- Fourier coefficient of a real function on one coordinate. -/
noncomputable def four1 (f : (Fin m → K) → ℝ) (a : Fin m → K) : ℂ :=
  ((Real.sqrt (Fintype.card (Fin m → K)) : ℝ) : ℂ)⁻¹ * ∑ u, conj (chi1 ψ a u) * (f u : ℂ)

lemma four1_shift (h : (Fin m → K) → Bool) (w a : Fin m → K) :
    four1 ψ (tau1 (h ∘ Equiv.addRight w)) a = chi1 ψ a w * four1 ψ (tau1 h) a := by
  unfold four1
  rw [← Equiv.sum_comp (Equiv.subRight w)
    (fun u => conj (chi1 ψ a u) * ((tau1 (h ∘ Equiv.addRight w) u : ℝ) : ℂ))]
  have key : ∀ v, conj (chi1 ψ a ((Equiv.subRight w) v)) *
      ((tau1 (h ∘ Equiv.addRight w) ((Equiv.subRight w) v) : ℝ) : ℂ) =
      chi1 ψ a w * (conj (chi1 ψ a v) * ((tau1 h v : ℝ) : ℂ)) := by
    intro v
    rw [tau1_perm]
    simp only [Equiv.subRight_apply, Equiv.coe_addRight, sub_add_cancel]
    rw [sub_eq_add_neg, chi1_add_right, chi1_neg_right, map_mul, Complex.conj_conj]
    ring
  simp only [key]
  rw [← Finset.mul_sum]
  ring

/-- Different frequencies are uncorrelated over a uniform random Boolean function. -/
lemma sum_four1_cross (hψ : ∃ a, ψ a ≠ 1) (a a' : Fin m → K) (haa : a ≠ a') :
    ∑ h : (Fin m → K) → Bool, four1 ψ (tau1 h) a * conj (four1 ψ (tau1 h) a') = 0 := by
  obtain ⟨w, hw⟩ := exists_chi1_ne ψ hψ (a - a') (sub_ne_zero.mpr haa)
  set X := ∑ h : (Fin m → K) → Bool, four1 ψ (tau1 h) a * conj (four1 ψ (tau1 h) a')
  have hsum : ∀ F : ((Fin m → K) → Bool) → ℂ, ∑ h, F h = ∑ h, F (h ∘ Equiv.addRight w) := by
    intro F
    rw [← Equiv.sum_comp ((Equiv.addRight w).symm.arrowCongr (Equiv.refl Bool)) F]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    congr 1
  have hshift : X = chi1 ψ (a - a') w * X := by
    calc X = ∑ h : (Fin m → K) → Bool, four1 ψ (tau1 (h ∘ Equiv.addRight w)) a *
          conj (four1 ψ (tau1 (h ∘ Equiv.addRight w)) a') := hsum _
      _ = chi1 ψ (a - a') w * X := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [four1_shift, four1_shift, map_mul, ← chi1_sub_left]
          ring
  have h1 : (1 - chi1 ψ (a - a') w) * X = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hw
  · exact h

end coordF

section counts

variable {Al : Type} [Fintype Al] [DecidableEq Al]

/-- Flip one value of a Boolean function. -/
def flipE (u : Al) : Equiv.Perm (Al → Bool) where
  toFun h := Function.update h u (!h u)
  invFun h := Function.update h u (!h u)
  left_inv h := by funext x; by_cases hx : x = u <;> simp [Function.update, hx]
  right_inv h := by funext x; by_cases hx : x = u <;> simp [Function.update, hx]

lemma count_true (u : Al) :
    ∑ h : Al → Bool, (if h u = true then (1:ℝ) else 0) = 2 ^ Fintype.card Al / 2 := by
  have h1 : ∑ h : Al → Bool, (if h u = true then (1:ℝ) else 0) =
      ∑ h : Al → Bool, (if h u = true then (0:ℝ) else 1) := by
    rw [← Equiv.sum_comp (flipE u)]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp only [flipE, Equiv.coe_fn_mk, Function.update_self]
    cases h u <;> simp
  have h2 : ∑ h : Al → Bool, (if h u = true then (1:ℝ) else 0) +
      ∑ h : Al → Bool, (if h u = true then (0:ℝ) else 1) = 2 ^ Fintype.card Al := by
    rw [← Finset.sum_add_distrib]
    have : ∀ h : Al → Bool, (if h u = true then (1:ℝ) else 0) + (if h u = true then (0:ℝ) else 1) = 1 := by
      intro h; split_ifs <;> simp
    simp_rw [this]
    simp [Fintype.card_fun, Fintype.card_bool]
  linarith

lemma sum_card_true :
    ∑ h : Al → Bool, ((Finset.univ.filter (fun v => h v = true)).card : ℝ) =
      Fintype.card Al * (2 ^ Fintype.card Al / 2) := by
  have : ∀ h : Al → Bool, ((Finset.univ.filter (fun v => h v = true)).card : ℝ) =
      ∑ u, (if h u = true then (1:ℝ) else 0) := by
    intro h; rw [Finset.card_filter]; push_cast; rfl
  simp_rw [this]
  rw [Finset.sum_comm]
  simp_rw [count_true]
  simp

end counts

section diag

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
variable (ψ : AddChar K ℂ)

lemma normSq_four1 (f : (Fin m → K) → ℝ) (a : Fin m → K) :
    Complex.normSq (four1 ψ f a) = (Fintype.card (Fin m → K) : ℝ)⁻¹ *
      ∑ u, ∑ v, (conj (chi1 ψ a u) * chi1 ψ a v).re * (f u * f v) := by
  unfold four1
  rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  congr 1
  have hz : ∀ z : ℂ, Complex.normSq z = (z * conj z).re := by
    intro z; rw [Complex.mul_conj]; simp
  rw [hz, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  have : conj (chi1 ψ a u) * (f u : ℂ) * (chi1 ψ a v * (f v : ℂ)) =
      (conj (chi1 ψ a u) * chi1 ψ a v) * ((f u * f v : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.re_mul_ofReal]

/-- The off-zero Fourier mass of a random half-set, averaged over the set. -/
lemma sum_normSq_four1_ne (hψ : ∃ a, ψ a ≠ 1) (a : Fin m → K) (ha : a ≠ 0)
    (u0 v0 : Fin m → K) (huv : u0 ≠ v0) :
    ∑ h : (Fin m → K) → Bool, Complex.normSq (four1 ψ (tau1 h) a) ≤
      2 ^ Fintype.card (Fin m → K) / (2 * ((Fintype.card (Fin m → K) : ℝ) - 1)) := by
  set Q : ℝ := (Fintype.card (Fin m → K) : ℝ) with hQ
  have hQ2 : (2:ℝ) ≤ Q := by
    have : 2 ≤ Fintype.card (Fin m → K) := by
      rw [← Finset.card_univ]
      exact Finset.one_lt_card.mpr ⟨u0, Finset.mem_univ _, v0, Finset.mem_univ _, huv⟩
    rw [hQ]; exact_mod_cast this
  set g1 := gam u0 u0 with hg1
  set g2 := gam u0 v0 with hg2
  have hgam : ∀ u v : Fin m → K, gam u v = if u = v then g1 else g2 := by
    intro u v
    split_ifs with h
    · rw [h, hg1]; exact gam_diag v u0
    · rw [hg2]; exact gam_off u v u0 v0 h huv
  -- the averaged normSq is g1 - g2
  have hsum : ∑ h : (Fin m → K) → Bool, Complex.normSq (four1 ψ (tau1 h) a) = g1 - g2 := by
    simp_rw [normSq_four1]
    rw [← Finset.mul_sum]
    have e1 : ∑ h : (Fin m → K) → Bool, ∑ u, ∑ v,
        (conj (chi1 ψ a u) * chi1 ψ a v).re * (tau1 h u * tau1 h v) =
        ∑ u, ∑ v, (conj (chi1 ψ a u) * chi1 ψ a v).re * gam u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      unfold gam
      rw [Finset.mul_sum]
    rw [e1]
    simp_rw [hgam]
    have e2 : ∀ u v : Fin m → K, (conj (chi1 ψ a u) * chi1 ψ a v).re * (if u = v then g1 else g2) =
        (conj (chi1 ψ a u) * chi1 ψ a v).re * g2 +
          (if u = v then (g1 - g2) else 0) := by
      intro u v
      split_ifs with h
      · rw [h, mul_comm (conj (chi1 ψ a v)), chi1_mul_conj]; simp
      · ring
    simp_rw [e2, Finset.sum_add_distrib]
    have e3 : ∑ u, ∑ v, (conj (chi1 ψ a u) * chi1 ψ a v).re * g2 = 0 := by
      have : ∑ u, ∑ v, (conj (chi1 ψ a u) * chi1 ψ a v).re * g2 =
          ((∑ u, conj (chi1 ψ a u)) * (∑ v, chi1 ψ a v)).re * g2 := by
        rw [Finset.sum_mul_sum, Complex.re_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Complex.re_sum, Finset.sum_mul]
      rw [this, sum_chi1 ψ hψ a ha]; simp
    rw [e3, zero_add]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← hQ]
    field_simp
  -- moment identities
  have hdiag : Q * g1 = ∑ h : (Fin m → K) → Bool,
      (if (Finset.univ.filter (fun v => h v = true)).Nonempty then (1:ℝ) else 0) := by
    have : ∑ u : Fin m → K, gam u u = Q * g1 := by
      simp_rw [fun u => hgam u u, if_true]; simp [hQ]
    rw [← this]
    unfold gam
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [← sum_tau1_sq]
    refine Finset.sum_congr rfl (fun u _ => by ring)
  have htot : Q * g1 + (Q * Q - Q) * g2 = Q * (2 ^ Fintype.card (Fin m → K) / 2) := by
    have h1 : ∑ u : Fin m → K, ∑ v : Fin m → K, gam u v = Q * g1 + (Q * Q - Q) * g2 := by
      simp_rw [hgam]
      have : ∀ u : Fin m → K, ∑ v, (if u = v then g1 else g2) = g1 + (Q - 1) * g2 := by
        intro u
        have : ∀ v : Fin m → K, (if u = v then g1 else g2) = g2 + (if u = v then g1 - g2 else 0) := by
          intro v; split_ifs <;> ring
        simp_rw [this, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        rw [← hQ]; ring
      simp_rw [this]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hQ]; ring
    have h2 : ∑ u : Fin m → K, ∑ v : Fin m → K, gam u v = Q * (2 ^ Fintype.card (Fin m → K) / 2) := by
      unfold gam
      have : ∑ u : Fin m → K, ∑ v : Fin m → K, ∑ h : (Fin m → K) → Bool, tau1 h u * tau1 h v =
          ∑ h : (Fin m → K) → Bool, (∑ u, tau1 h u) ^ 2 := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_congr rfl (fun (u : Fin m → K) _ => Finset.sum_comm)]
        exact Finset.sum_comm
      rw [this]
      simp_rw [sum_tau1]
      rw [sum_card_true]
    linarith
  have hN : ∑ h : (Fin m → K) → Bool,
      (if (Finset.univ.filter (fun v => h v = true)).Nonempty then (1:ℝ) else 0) ≤
        2 ^ Fintype.card (Fin m → K) := by
    calc _ ≤ ∑ _h : (Fin m → K) → Bool, (1:ℝ) :=
          Finset.sum_le_sum (fun h _ => by split_ifs <;> norm_num)
      _ = 2 ^ Fintype.card (Fin m → K) := by simp [Fintype.card_fun, Fintype.card_bool]
  rw [hsum]
  have hQ1 : 0 < Q - 1 := by linarith
  rw [le_div_iff₀ (by positivity)]
  have hg2' : (Q * Q - Q) * g2 = Q * (2 ^ Fintype.card (Fin m → K) / 2) - Q * g1 := by linarith
  have hg1' : Q * g1 ≤ 2 ^ Fintype.card (Fin m → K) := by rw [hdiag]; exact hN
  -- (g1 - g2) * 2(Q-1) * Q = 2((Q-1) Q g1 - (Q^2-Q) g2) = 2(Q^2 g1 - Q 2^Q/2) ≤ ... 
  have hQpos : 0 < Q := by linarith
  have key : (g1 - g2) * (2 * (Q - 1)) * Q = 2 * Q * (Q * g1) - Q * 2 ^ Fintype.card (Fin m → K) := by
    have : (g1 - g2) * (2 * (Q - 1)) * Q = 2 * ((Q * Q - Q) * g1) - 2 * ((Q * Q - Q) * g2) := by ring
    rw [this, hg2']; ring
  have : (g1 - g2) * (2 * (Q - 1)) * Q ≤ 2 ^ Fintype.card (Fin m → K) * Q := by
    rw [key]; nlinarith
  exact le_of_mul_le_mul_right this hQpos

end diag



section expect

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
variable (ψ : AddChar K ℂ)

lemma sum_normSq_four1_zero :
    ∑ h : (Fin m → K) → Bool, Complex.normSq (four1 ψ (tau1 h) 0) =
      2 ^ Fintype.card (Fin m → K) / 2 := by
  simp_rw [normSq_four1]
  rw [← Finset.mul_sum]
  have : ∀ h : (Fin m → K) → Bool, ∑ u, ∑ v,
      (conj (chi1 ψ (0 : Fin m → K) u) * chi1 ψ 0 v).re * (tau1 h u * tau1 h v) =
      ((Finset.univ.filter (fun v => h v = true)).card : ℝ) := by
    intro h
    rw [← sum_tau1, sq, Finset.sum_mul_sum]
    simp [chi1_zero_left]
  simp_rw [this]
  rw [sum_card_true]
  have : (0:ℝ) < Fintype.card (Fin m → K) := by exact_mod_cast Fintype.card_pos
  field_simp

/-- The per-coordinate noise law of Proposition 7: mass 1/2 at zero. -/
noncomputable def noiseW (a : Fin m → K) : ℝ :=
  if a = 0 then 1 / 2 else 1 / (2 * ((Fintype.card (Fin m → K) : ℝ) - 1))

lemma sum_normSq_four1_le (hψ : ∃ a, ψ a ≠ 1) (hm : 0 < m) (a : Fin m → K) :
    ∑ h : (Fin m → K) → Bool, Complex.normSq (four1 ψ (tau1 h) a) ≤
      2 ^ Fintype.card (Fin m → K) * noiseW a := by
  unfold noiseW
  split_ifs with ha
  · rw [ha, sum_normSq_four1_zero]; ring_nf; rfl
  · have hu : (Pi.single ⟨0, hm⟩ (1 : K) : Fin m → K) ≠ 0 := by
      intro h; have := congrFun h ⟨0, hm⟩; simp at this
    have := sum_normSq_four1_ne ψ hψ a ha (Pi.single ⟨0, hm⟩ (1 : K)) 0 hu
    rw [mul_one_div]; exact this

lemma addChar_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [AddChar.map_zero_eq_one]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, AddChar.map_add_eq_mul, ih]

lemma chiW_prod (e c : Fin n → Fin m → K) : chiW ψ e c = ∏ i, chi1 ψ (e i) (c i) := by
  unfold chiW dotW chi1 dot1
  rw [addChar_sum]

lemma sqrt_card_pow :
    Real.sqrt (Fintype.card (Fin n → Fin m → K)) = (Real.sqrt (Fintype.card (Fin m → K))) ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [show ((Fintype.card (Fin m → K) : ℝ)) ^ n =
      ((Real.sqrt (Fintype.card (Fin m → K))) ^ n) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]]
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) n)

/-- The product state of the selected copies. -/
noncomputable def tauH (H : Fin n × (Fin m → K) → Bool) (c : Fin n → Fin m → K) : ℂ :=
  ∏ i, ((tau1 (fun a => H (i, a)) (c i) : ℝ) : ℂ)

lemma fourier_tauH (H : Fin n × (Fin m → K) → Bool) (e : Fin n → Fin m → K) :
    fourier ψ (tauH H) e = ∏ i, four1 ψ (tau1 (fun a => H (i, a))) (e i) := by
  unfold fourier tauH four1
  rw [Finset.prod_mul_distrib, sqrt_card_pow]
  congr 1
  · push_cast; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  · rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [chiW_prod, map_prod, ← Finset.prod_mul_distrib]

lemma sum_oracle_prod (G : Fin n → ((Fin m → K) → Bool) → ℂ) :
    ∑ H : Fin n × (Fin m → K) → Bool, ∏ i, G i (fun a => H (i, a)) = ∏ i, ∑ h, G i h := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin n) (Fin m → K) Bool) _ _ (fun H => rfl)

lemma sum_oracle_prod_real (G : Fin n → ((Fin m → K) → Bool) → ℝ) :
    ∑ H : Fin n × (Fin m → K) → Bool, ∏ i, G i (fun a => H (i, a)) = ∏ i, ∑ h, G i h := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin n) (Fin m → K) Bool) _ _ (fun H => rfl)

lemma sum_cross_oracle (hψ : ∃ a, ψ a ≠ 1) (e e' : Fin n → Fin m → K) (hee : e ≠ e') :
    ∑ H : Fin n × (Fin m → K) → Bool,
      fourier ψ (tauH H) e * conj (fourier ψ (tauH H) e') = 0 := by
  simp_rw [fourier_tauH, map_prod, ← Finset.prod_mul_distrib]
  rw [sum_oracle_prod (fun i h => four1 ψ (tau1 h) (e i) * conj (four1 ψ (tau1 h) (e' i)))]
  have hex : ∃ i, e i ≠ e' i := by
    by_contra h; apply hee; funext i; by_contra h'; exact h ⟨i, h'⟩
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sum_four1_cross ψ hψ (e i) (e' i) hi)

/-- The product noise weight. -/
noncomputable def noiseWW (e : Fin n → Fin m → K) : ℝ := ∏ i, noiseW (e i)

lemma sum_diag_oracle (hψ : ∃ a, ψ a ≠ 1) (hm : 0 < m) (e : Fin n → Fin m → K) :
    ∑ H : Fin n × (Fin m → K) → Bool, Complex.normSq (fourier ψ (tauH H) e) ≤
      (Fintype.card (Fin n × (Fin m → K) → Bool) : ℝ) * noiseWW e := by
  simp_rw [fourier_tauH, map_prod]
  rw [sum_oracle_prod_real (fun i h => Complex.normSq (four1 ψ (tau1 h) (e i)))]
  have hcard : (Fintype.card (Fin n × (Fin m → K) → Bool) : ℝ) =
      ∏ _i : Fin n, (2:ℝ) ^ Fintype.card (Fin m → K) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rw [← pow_mul, mul_comm]
  rw [hcard, noiseWW, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _; exact Finset.sum_nonneg (fun h _ => Complex.normSq_nonneg _)
  · intro i _; exact sum_normSq_four1_le ψ hψ hm (e i)

end expect

section expect2

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
variable (ψ : AddChar K ℂ) (C : Finset (Fin n → Fin m → K))
  (Dec : (Fin n → Fin m → K) → (Fin n → Fin m → K))

/-- The bad part of the Fourier transform of the selected state. -/
noncomputable def bH (H : Fin n × (Fin m → K) → Bool) (e : Fin n → Fin m → K) : ℂ :=
  if GoodE C Dec e then 0 else fourier ψ (tauH H) e

lemma sum_nsq_bH (hψ : ∃ a, ψ a ≠ 1) (hm : 0 < m) :
    ∑ H : Fin n × (Fin m → K) → Bool, nsq (bH ψ C Dec H) ≤
      (Fintype.card (Fin n × (Fin m → K) → Bool) : ℝ) *
        ∑ e, (if GoodE C Dec e then 0 else noiseWW e) := by
  unfold nsq bH
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun e _ => ?_)
  split_ifs with he
  · simp
  · exact sum_diag_oracle ψ hψ hm e

lemma sum_cross_bH (hψ : ∃ a, ψ a ≠ 1) (e e' : Fin n → Fin m → K) (hee : e ≠ e') :
    ∑ H : Fin n × (Fin m → K) → Bool, bH ψ C Dec H e * conj (bH ψ C Dec H e') = 0 := by
  unfold bH
  by_cases h1 : GoodE C Dec e
  · simp [h1]
  · by_cases h2 : GoodE C Dec e'
    · simp [h2]
    · simp only [h1, h2, if_false]
      exact sum_cross_oracle ψ hψ e e' hee

lemma sum_nsq_psiD_bH (hψ : ∃ a, ψ a ≠ 1) :
    ∑ H : Fin n × (Fin m → K) → Bool, nsq (psiD C (bH ψ C Dec H)) =
      ∑ H : Fin n × (Fin m → K) → Bool, nsq (bH ψ C Dec H) := by
  have hD : (0:ℝ) < (dualSet C).card := by exact_mod_cast dual_card_pos C
  have hz : ∀ z : ℂ, Complex.normSq z = (z * conj z).re := by
    intro z; rw [Complex.mul_conj]; simp
  have h1 : ∀ H : Fin n × (Fin m → K) → Bool, nsq (psiD C (bH ψ C Dec H)) =
      ((dualSet C).card : ℝ)⁻¹ * ∑ y, ∑ x ∈ dualSet C, ∑ x' ∈ dualSet C,
        (bH ψ C Dec H (y - x) * conj (bH ψ C Dec H (y - x'))).re := by
    intro H
    unfold nsq psiD
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (Nat.cast_nonneg _), hz, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Complex.re_sum]
  simp_rw [h1]
  rw [← Finset.mul_sum]
  have h2 : ∑ H : Fin n × (Fin m → K) → Bool, ∑ y, ∑ x ∈ dualSet C, ∑ x' ∈ dualSet C,
      (bH ψ C Dec H (y - x) * conj (bH ψ C Dec H (y - x'))).re =
      ∑ y, ∑ x ∈ dualSet C, ∑ x' ∈ dualSet C,
        (∑ H : Fin n × (Fin m → K) → Bool, bH ψ C Dec H (y - x) * conj (bH ψ C Dec H (y - x'))).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [Complex.re_sum]
  rw [h2]
  have h3 : ∀ y, ∀ x ∈ dualSet C, ∑ x' ∈ dualSet C,
      (∑ H : Fin n × (Fin m → K) → Bool, bH ψ C Dec H (y - x) * conj (bH ψ C Dec H (y - x'))).re =
      ∑ H : Fin n × (Fin m → K) → Bool, Complex.normSq (bH ψ C Dec H (y - x)) := by
    intro y x hx
    rw [Finset.sum_eq_single_of_mem x hx]
    · rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun H _ => ?_)
      rw [hz]
    · intro x' _ hne
      rw [sum_cross_bH ψ C Dec hψ (y - x) (y - x') (by
        intro h; apply hne; have := congrArg (fun z => y - z) h; simpa using this.symm)]
      simp
  rw [Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x hx => h3 y x hx))]
  rw [Finset.sum_comm]
  have h4 : ∀ x ∈ dualSet C, ∑ y, ∑ H : Fin n × (Fin m → K) → Bool,
      Complex.normSq (bH ψ C Dec H (y - x)) =
      ∑ H : Fin n × (Fin m → K) → Bool, nsq (bH ψ C Dec H) := by
    intro x _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun H _ => ?_)
    unfold nsq
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun y => rfl)
  rw [Finset.sum_congr rfl h4, Finset.sum_const, nsmul_eq_mul]
  field_simp

end expect2

section tlin

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
variable (ψ : AddChar K ℂ) (C : Finset (Fin n → Fin m → K))
  (Dec : (Fin n → Fin m → K) → (Fin n → Fin m → K))

lemma fourier_smul (a : ℂ) (f : (Fin n → Fin m → K) → ℂ) :
    fourier ψ (a • f) = a • fourier ψ f := by
  funext e; unfold fourier
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => by ring)

lemma ifourier_smul (a : ℂ) (f : (Fin n → Fin m → K) → ℂ) :
    ifourier ψ (a • f) = a • ifourier ψ f := by
  funext e; unfold ifourier
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => by ring)

lemma Rmap_smul (a : ℂ) (f : (Fin n → Fin m → K) → ℂ) :
    Rmap C Dec (a • f) = a • Rmap C Dec f := by
  funext y; simp only [Rmap, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma Tmap_add (f g : (Fin n → Fin m → K) → ℂ) :
    Tmap ψ C Dec (f + g) = Tmap ψ C Dec f + Tmap ψ C Dec g := by
  unfold Tmap; rw [fourier_add, Rmap_add, ifourier_add]

lemma Tmap_smul (a : ℂ) (f : (Fin n → Fin m → K) → ℂ) :
    Tmap ψ C Dec (a • f) = a • Tmap ψ C Dec f := by
  unfold Tmap; rw [fourier_smul, Rmap_smul, ifourier_smul]

lemma Tmap_zero : Tmap ψ C Dec 0 = 0 := by
  have := Tmap_smul ψ C Dec 0 0
  simpa using this

lemma Tmap_sum (s : Finset (Fin n → Fin m → K)) (f : (Fin n → Fin m → K) → (Fin n → Fin m → K) → ℂ) :
    Tmap ψ C Dec (∑ w ∈ s, f w) = ∑ w ∈ s, Tmap ψ C Dec (f w) := by
  induction s using Finset.cons_induction with
  | empty => simp [Tmap_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Tmap_add, ih]

/-- The matrix of the post-processing map. -/
noncomputable def Tmat : Matrix (Fin n → Fin m → K) (Fin n → Fin m → K) ℂ :=
  fun c w => Tmap ψ C Dec (Pi.single w 1) c

lemma Tmat_mulVec (v : (Fin n → Fin m → K) → ℂ) : Tmat ψ C Dec *ᵥ v = Tmap ψ C Dec v := by
  have hv : v = ∑ w, v w • (Pi.single w 1 : (Fin n → Fin m → K) → ℂ) := by
    funext u; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [Tmap_sum]
  funext c
  simp only [Matrix.mulVec, dotProduct, Tmat, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Tmap_smul]; simp [mul_comm]

lemma Tmat_contraction (hψ : ∃ a, ψ a ≠ 1) (v : (Fin n → Fin m → K) → ℂ) :
    ∑ c, Complex.normSq ((Tmat ψ C Dec *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w) := by
  rw [Tmat_mulVec]
  exact nsq_Tmap_le ψ C Dec hψ v

end tlin



section reg

variable {Al : Type} [Fintype Al] [DecidableEq Al] {n k' : ℕ}

/-- Registers: slot-0 data, the other data copies, and one ancilla per copy. -/
abbrev RegX (n k' : ℕ) (Al : Type) := (Fin n → Fin k' → Al) × (Fin n → Fin (k' + 1) → Bool)
abbrev Reg (n k' : ℕ) (Al : Type) := (Fin n → Al) × RegX n k' Al

/-- Data of copy `j` of coordinate `i`. -/
def dat (r : Reg n k' Al) (i : Fin n) (j : Fin (k' + 1)) : Al :=
  Fin.cases (r.1 i) (fun j' => r.2.1 i j') j

lemma dat_zero (r : Reg n k' Al) (i : Fin n) : dat r i 0 = r.1 i := rfl
lemma dat_succ (r : Reg n k' Al) (i : Fin n) (j' : Fin k') : dat r i j'.succ = r.2.1 i j' := rfl

lemma reg_ext {r r' : Reg n k' Al} (h : ∀ i j, dat r i j = dat r' i j) (hz : r.2.2 = r'.2.2) :
    r = r' := by
  obtain ⟨w, x1, z⟩ := r
  obtain ⟨w', x1', z'⟩ := r'
  simp only at hz
  have hw : w = w' := funext fun i => h i 0
  have hx : x1 = x1' := funext fun i => funext fun j' => h i j'.succ
  rw [hw, hx, hz]

/-- The selected copy: some copy whose ancilla reads one, if there is any. -/
noncomputable def jsel (z : Fin (k' + 1) → Bool) : Fin (k' + 1) :=
  if h : ∃ j, z j = true then h.choose else 0

lemma jsel_spec (z : Fin (k' + 1) → Bool) (h : ∃ j, z j = true) : z (jsel z) = true := by
  unfold jsel; rw [dif_pos h]; exact h.choose_spec

noncomputable def swp (z : Fin (k' + 1) → Bool) : Equiv.Perm (Fin (k' + 1)) := Equiv.swap 0 (jsel z)

/-- Move the selected copy of every coordinate into slot 0. -/
noncomputable def selV (r : Reg n k' Al) : Reg n k' Al :=
  (fun i => dat r i (swp (r.2.2 i) 0), fun i j' => dat r i (swp (r.2.2 i) j'.succ), r.2.2)

lemma dat_selV (r : Reg n k' Al) (i : Fin n) (j : Fin (k' + 1)) :
    dat (selV r) i j = dat r i (swp (r.2.2 i) j) := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j' => rfl

lemma selV_selV (r : Reg n k' Al) : selV (selV r) = r := by
  apply reg_ext
  · intro i j
    rw [dat_selV, dat_selV]
    have : (selV r).2.2 = r.2.2 := rfl
    rw [this]
    unfold swp
    rw [Equiv.swap_apply_self]
  · rfl

noncomputable def selE : Equiv.Perm (Reg n k' Al) := ⟨selV, selV, selV_selV, selV_selV⟩

/-- Ancilla pattern with a success in every coordinate. -/
def goodZ (z : Fin n → Fin (k' + 1) → Bool) : Prop := ∀ i, ∃ j, z i j = true

/-- The state after the pass, up to the normalization `c0`. -/
noncomputable def ind (H : Fin n × Al → Bool) (r : Reg n k' Al) : ℝ :=
  ∏ i, ∏ j, (if r.2.2 i j = H (i, dat r i j) then (1:ℝ) else 0)

lemma ind_selV_good (H : Fin n × Al → Bool) (r : Reg n k' Al) (hz : goodZ r.2.2) :
    ind H (selV r) = (∏ i, (if H (i, r.1 i) = true then (1:ℝ) else 0)) *
      ∏ i, ∏ j' : Fin k', (if r.2.2 i (swp (r.2.2 i) j'.succ) = H (i, r.2.1 i j') then (1:ℝ) else 0) := by
  unfold ind
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hsel : (selV r).2.2 = r.2.2 := rfl
  simp_rw [hsel, dat_selV]
  rw [← Equiv.prod_comp (swp (r.2.2 i))
    (fun x => if r.2.2 i x = H (i, dat r i (swp (r.2.2 i) x)) then (1:ℝ) else 0)]
  simp only [swp, Equiv.swap_apply_self]
  rw [Fin.prod_univ_succ]
  congr 1
  have h0 : (Equiv.swap (0 : Fin (k' + 1)) (jsel (r.2.2 i))) 0 = jsel (r.2.2 i) :=
    Equiv.swap_apply_left _ _
  rw [h0, jsel_spec _ (hz i), dat_zero]
  by_cases hH : H (i, r.1 i) = true <;> simp [hH]
/-- One stream item flips the ancillas of the copies holding that address. -/
def flipF (u : Fin n × Al) (b : Bool) (r : Reg n k' Al) : Reg n k' Al :=
  (r.1, r.2.1, fun i j => xor (r.2.2 i j) (b && decide (i = u.1 ∧ dat r i j = u.2)))

lemma dat_flipF (u : Fin n × Al) (b : Bool) (r : Reg n k' Al) (i : Fin n) (j : Fin (k' + 1)) :
    dat (flipF u b r) i j = dat r i j := rfl

lemma flipF_flipF (u : Fin n × Al) (b : Bool) (r : Reg n k' Al) : flipF u b (flipF u b r) = r := by
  apply reg_ext
  · intro i j; rfl
  · funext i j
    show xor (xor (r.2.2 i j) (b && decide (i = u.1 ∧ dat r i j = u.2)))
      (b && decide (i = u.1 ∧ dat (flipF u b r) i j = u.2)) = r.2.2 i j
    rw [dat_flipF]
    generalize decide (i = u.1 ∧ dat r i j = u.2) = d
    cases r.2.2 i j <;> cases b <;> cases d <;> rfl

def flipP (u : Fin n × Al) (b : Bool) : Equiv.Perm (Reg n k' Al) :=
  ⟨flipF u b, flipF u b, flipF_flipF u b, flipF_flipF u b⟩

/-- Ancillas after the items in `A` have been read. -/
noncomputable def stA (H : Fin n × Al → Bool) (A : Finset (Fin n × Al)) (r : Reg n k' Al) : ℝ :=
  ∏ i, ∏ j, (if r.2.2 i j = (decide ((i, dat r i j) ∈ A) && H (i, dat r i j)) then (1:ℝ) else 0)

lemma stA_insert (H : Fin n × Al → Bool) (A : Finset (Fin n × Al)) (u : Fin n × Al) (hu : u ∉ A)
    (r : Reg n k' Al) : stA H (insert u A) r = stA H A (flipF u (H u) r) := by
  unfold stA
  refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
  have hz' : (flipF u (H u) r).2.2 i j = xor (r.2.2 i j) (H u && decide (i = u.1 ∧ dat r i j = u.2)) :=
    rfl
  rw [dat_flipF, hz']
  by_cases hv : (i, dat r i j) = u
  · have h1 : decide (i = u.1 ∧ dat r i j = u.2) = true := by
      rw [← hv]; simp
    have h2 : (i, dat r i j) ∈ insert u A := by rw [hv]; exact Finset.mem_insert_self _ _
    have h3 : (i, dat r i j) ∉ A := by rw [hv]; exact hu
    have hHu : H u = H (i, dat r i j) := by rw [hv]
    rw [h1, hHu, decide_eq_true h2, decide_eq_false h3]
    cases r.2.2 i j <;> cases H (i, dat r i j) <;> simp
  · have h1 : decide (i = u.1 ∧ dat r i j = u.2) = false := by
      simp only [decide_eq_false_iff_not, not_and]
      intro hi hd; exact hv (Prod.ext hi hd)
    have h2 : ((i, dat r i j) ∈ insert u A) ↔ ((i, dat r i j) ∈ A) := by
      rw [Finset.mem_insert]; exact ⟨fun h => h.resolve_left hv, Or.inr⟩
    rw [h1, Bool.and_false, Bool.xor_false]
    simp only [h2]

lemma stA_univ (H : Fin n × Al → Bool) (r : Reg n k' Al) :
    stA H Finset.univ r = ind H r := by
  unfold stA ind; simp

lemma stA_empty (H : Fin n × Al → Bool) (r : Reg n k' Al) :
    stA H ∅ r = if r.2.2 = (fun _ _ => false) then 1 else 0 := by
  unfold stA
  simp only [Finset.notMem_empty, decide_false, Bool.false_and]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, j, hij⟩ : ∃ i j, r.2.2 i j ≠ false := by
      by_contra hc
      apply h; funext i j
      by_contra h'
      exact hc ⟨i, j, h'⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hij]))

lemma sum_ind (H : Fin n × Al → Bool) :
    ∑ r : Reg n k' Al, ind H r = (Fintype.card ((Fin n → Al) × (Fin n → Fin k' → Al)) : ℝ) := by
  have e : ∀ (w : Fin n → Al) (x1 : Fin n → Fin k' → Al),
      ∑ z : Fin n → Fin (k' + 1) → Bool, ind H (w, x1, z) = 1 := by
    intro w x1
    unfold ind
    rw [show (∑ z : Fin n → Fin (k' + 1) → Bool, ∏ i, ∏ j,
        (if z i j = H (i, dat ((w, x1, z) : Reg n k' Al) i j) then (1:ℝ) else 0)) =
        ∑ z : Fin n → Fin (k' + 1) → Bool, ∏ i, ∏ j,
        (if z i j = H (i, dat ((w, x1, fun _ _ => false) : Reg n k' Al) i j) then (1:ℝ) else 0)
      from rfl]
    rw [← Fintype.prod_sum (fun i (zi : Fin (k' + 1) → Bool) => ∏ j,
      (if zi j = H (i, dat ((w, x1, fun _ _ => false) : Reg n k' Al) i j) then (1:ℝ) else 0))]
    apply Finset.prod_eq_one
    intro i _
    rw [← Fintype.prod_sum (fun j (b : Bool) =>
      (if b = H (i, dat ((w, x1, fun _ _ => false) : Reg n k' Al) i j) then (1:ℝ) else 0))]
    apply Finset.prod_eq_one
    intro j _
    rw [Fintype.sum_bool]
    cases H (i, dat ((w, x1, fun _ _ => false) : Reg n k' Al) i j) <;> simp
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  simp_rw [Fintype.sum_prod_type]
  simp_rw [e]
  simp [Fintype.card_prod]

lemma ind_sq (H : Fin n × Al → Bool) (r : Reg n k' Al) : ind H r ^ 2 = ind H r := by
  unfold ind
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

lemma ind_nonneg (H : Fin n × Al → Bool) (r : Reg n k' Al) : 0 ≤ ind H r := by
  unfold ind
  exact Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => by split_ifs <;> norm_num))

lemma selV_z (r : Reg n k' Al) : (selV r).2.2 = r.2.2 := rfl

/-- Data registers are all copies. -/
def datE : (Fin n → Al) × (Fin n → Fin k' → Al) ≃ (Fin n → Fin (k' + 1) → Al) where
  toFun d := fun i => Fin.cases (d.1 i) (fun j' => d.2 i j')
  invFun D := (fun i => D i 0, fun i j' => D i j'.succ)
  left_inv d := by ext <;> rfl
  right_inv D := by
    funext i j
    cases j using Fin.cases with
    | zero => rfl
    | succ j' => rfl

lemma ind_sum_z (H : Fin n × Al → Bool) (i : Fin n) (w : Fin n → Al) (x1 : Fin n → Fin k' → Al) :
    ∑ z : Fin n → Fin (k' + 1) → Bool,
      (if ∀ j, z i j = false then ind H ((w, x1, z) : Reg n k' Al) else 0) =
      ∏ j, (if H (i, datE (w, x1) i j) = false then (1:ℝ) else 0) := by
  have e1 : ∀ z : Fin n → Fin (k' + 1) → Bool,
      (if ∀ j, z i j = false then ind H ((w, x1, z) : Reg n k' Al) else 0) =
      ∏ i', ∏ j, ((if z i' j = H (i', datE (w, x1) i' j) then (1:ℝ) else 0) *
        (if i' = i then (if z i' j = false then 1 else 0) else 1)) := by
    intro z
    have hchi : (∏ i', ∏ j, (if i' = i then (if z i' j = false then (1:ℝ) else 0) else 1)) =
        if ∀ j, z i j = false then 1 else 0 := by
      rw [Finset.prod_eq_single i]
      · simp only [if_true]
        rw [Finset.prod_boole]; simp
      · intro i' _ hi'; simp [hi']
      · simp
    simp_rw [Finset.prod_mul_distrib]
    rw [hchi]
    have hd : ∀ i' j, dat ((w, x1, z) : Reg n k' Al) i' j = datE (w, x1) i' j := fun _ _ => rfl
    unfold ind
    simp_rw [hd]
    split_ifs <;> ring
  simp_rw [e1]
  rw [← Fintype.prod_sum (fun i' (zi : Fin (k' + 1) → Bool) => ∏ j,
    ((if zi j = H (i', datE (w, x1) i' j) then (1:ℝ) else 0) *
      (if i' = i then (if zi j = false then 1 else 0) else 1)))]
  rw [Finset.prod_eq_single i]
  · simp only [if_true]
    rw [← Fintype.prod_sum (fun j (b : Bool) =>
      ((if b = H (i, datE (w, x1) i j) then (1:ℝ) else 0) * (if b = false then 1 else 0)))]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_bool]
    cases H (i, datE (w, x1) i j) <;> simp
  · intro i' _ hi'
    simp only [hi', if_false, mul_one]
    rw [← Fintype.prod_sum (fun j (b : Bool) =>
      (if b = H (i', datE (w, x1) i' j) then (1:ℝ) else 0))]
    apply Finset.prod_eq_one
    intro j _
    rw [Fintype.sum_bool]
    cases H (i', datE (w, x1) i' j) <;> simp
  · simp

/-- The mass with no success in coordinate `i`. -/
lemma bad_coord_mass (H : Fin n × Al → Bool) (i : Fin n) :
    ∑ r : Reg n k' Al, (if ∀ j, r.2.2 i j = false then ind H r else 0) =
      ∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
        ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else (Fintype.card Al : ℝ)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have e2 : ∀ (w : Fin n → Al) (x1 : Fin n → Fin k' → Al),
      ∑ z : Fin n → Fin (k' + 1) → Bool,
        (if ∀ j, z i j = false then ind H ((w, x1, z) : Reg n k' Al) else 0) =
      ∏ i', ∏ j, (if i' = i then (if H (i', datE (w, x1) i' j) = false then (1:ℝ) else 0) else 1) := by
    intro w x1
    rw [ind_sum_z, Finset.prod_eq_single i]
    · simp
    · intro i' _ hi'; simp [hi']
    · simp
  simp_rw [e2]
  rw [← Fintype.sum_prod_type' (f := fun w x1 => ∏ i', ∏ j,
    (if i' = i then (if H (i', datE (w, x1) i' j) = false then (1:ℝ) else 0) else 1))]
  rw [← Equiv.sum_comp datE.symm]
  have e3 : ∀ D : Fin n → Fin (k' + 1) → Al, datE (datE.symm D) = D := fun D => datE.apply_symm_apply D
  simp only [Prod.mk.eta, e3]
  rw [← Fintype.prod_sum (fun i' (Di : Fin (k' + 1) → Al) => ∏ j,
    (if i' = i then (if H (i', Di j) = false then (1:ℝ) else 0) else 1))]
  refine Finset.prod_congr rfl (fun i' _ => ?_)
  rw [← Fintype.prod_sum (fun j (a : Al) =>
    (if i' = i then (if H (i', a) = false then (1:ℝ) else 0) else 1))]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  split_ifs with hi'
  · rw [hi', Finset.card_filter]; push_cast; rfl
  · simp

lemma half_one_add_exp_le (x : ℝ) : (1 + Real.exp (-x)) / 2 ≤ Real.exp (-x / 2 + x^2 / 8) := by
  have ha : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add, show -x / 2 + x / 2 = 0 by ring, Real.exp_zero]
  have hb : Real.exp (-x / 2) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : (1 + Real.exp (-x)) / 2 = Real.exp (-x / 2) * Real.cosh (x / 2) := by
    rw [Real.cosh_eq]
    calc (1 + Real.exp (-x)) / 2
        = (Real.exp (-x / 2) * Real.exp (x / 2) + Real.exp (-x / 2) * Real.exp (-(x / 2))) / 2 := by
          rw [ha, hb]
      _ = Real.exp (-x / 2) * ((Real.exp (x / 2) + Real.exp (-(x / 2))) / 2) := by ring
  rw [h1, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have := Real.cosh_le_exp_half_sq (x / 2)
  have e3 : (x / 2) ^ 2 / 2 = x^2 / 8 := by ring
  rw [e3] at this; exact this

lemma sum_exp_card (c : ℝ) :
    ∑ h : Al → Bool, Real.exp (-c * ((Finset.univ.filter (fun a => h a = true)).card : ℝ)) =
      (1 + Real.exp (-c)) ^ Fintype.card Al := by
  have e : ∀ h : Al → Bool, Real.exp (-c * ((Finset.univ.filter (fun a => h a = true)).card : ℝ)) =
      ∏ u, (if h u = true then Real.exp (-c) else 1) := by
    intro h
    rw [Finset.card_filter]; push_cast
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl (fun u _ => ?_)
    split_ifs <;> simp
  simp_rw [e]
  rw [← Fintype.prod_sum (fun (u : Al) (b : Bool) => if b = true then Real.exp (-c) else 1)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.sum_bool]
  simp [add_comm]

/-- Averaged probability that `k` independent copies all miss a random half-set. -/
lemma avg_miss_le (k : ℕ) (hQ : 0 < Fintype.card Al) :
    ∑ h : Al → Bool, ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ k ≤
      2 ^ Fintype.card Al * (Fintype.card Al : ℝ) ^ k *
        Real.exp (-(k : ℝ) / 2 + (k : ℝ)^2 / (8 * Fintype.card Al)) := by
  set Q : ℝ := (Fintype.card Al : ℝ) with hQd
  have hQ0 : 0 < Q := by rw [hQd]; exact_mod_cast hQ
  have hmiss : ∀ h : Al → Bool, ((Finset.univ.filter (fun a => h a = false)).card : ℝ) =
      Q - ((Finset.univ.filter (fun a => h a = true)).card : ℝ) := by
    intro h
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Al))
      (fun a => h a = true)
    rw [Finset.card_univ] at this
    have e : (Finset.univ.filter (fun a => ¬ h a = true)) = Finset.univ.filter (fun a => h a = false) := by
      ext a; simp
    rw [e] at this
    rw [hQd]; push_cast [← this]; ring
  have hbound : ∀ h : Al → Bool, ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ k ≤
      Q ^ k * Real.exp (-((k : ℝ) / Q) * ((Finset.univ.filter (fun a => h a = true)).card : ℝ)) := by
    intro h
    set K : ℝ := ((Finset.univ.filter (fun a => h a = true)).card : ℝ)
    have hK0 : 0 ≤ K := Nat.cast_nonneg _
    have hKQ : K ≤ Q := by
      have := hmiss h
      have : (0:ℝ) ≤ ((Finset.univ.filter (fun a => h a = false)).card : ℝ) := Nat.cast_nonneg _
      linarith
    rw [hmiss h]
    have h1 : Q - K = Q * (1 - K / Q) := by field_simp
    have h2 : 0 ≤ 1 - K / Q := by rw [sub_nonneg, div_le_one hQ0]; exact hKQ
    have h3 : 1 - K / Q ≤ Real.exp (-(K / Q)) := by
      have := Real.add_one_le_exp (-(K / Q)); linarith
    rw [h1, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hQ0.le k)
    calc (1 - K / Q) ^ k ≤ Real.exp (-(K / Q)) ^ k := pow_le_pow_left₀ h2 h3 k
      _ = Real.exp (-((k : ℝ) / Q) * K) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  calc ∑ h : Al → Bool, ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ k
      ≤ ∑ h : Al → Bool, Q ^ k *
          Real.exp (-((k : ℝ) / Q) * ((Finset.univ.filter (fun a => h a = true)).card : ℝ)) :=
        Finset.sum_le_sum (fun h _ => hbound h)
    _ = Q ^ k * (1 + Real.exp (-((k : ℝ) / Q))) ^ Fintype.card Al := by
        rw [← Finset.mul_sum, sum_exp_card]
    _ = Q ^ k * 2 ^ Fintype.card Al * ((1 + Real.exp (-((k : ℝ) / Q))) / 2) ^ Fintype.card Al := by
        rw [div_pow]; field_simp
    _ ≤ Q ^ k * 2 ^ Fintype.card Al *
          Real.exp (-((k : ℝ) / Q) / 2 + ((k : ℝ) / Q) ^ 2 / 8) ^ Fintype.card Al := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (half_one_add_exp_le _) _
    _ = 2 ^ Fintype.card Al * Q ^ k *
          Real.exp (-(k : ℝ) / 2 + (k : ℝ)^2 / (8 * Q)) := by
        rw [← Real.exp_nat_mul]
        rw [show ((Fintype.card Al : ℕ) : ℝ) = Q from rfl]
        have : Q * (-((k : ℝ) / Q) / 2 + ((k : ℝ) / Q) ^ 2 / 8) = -(k : ℝ) / 2 + (k : ℝ)^2 / (8 * Q) := by
          field_simp
        rw [this]; ring

end reg



section mats

variable {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]

/-- Permutation unitary: `(permU σ φ) x = φ (σ⁻¹ x)`. -/
def permU (σ : Equiv.Perm R) : Matrix R R ℂ := Matrix.of fun x y => if y = σ.symm x then 1 else 0

lemma permU_unitary (σ : Equiv.Perm R) : (permU σ)ᴴ * permU σ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permU, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ x)]
  · simp only [Equiv.symm_apply_apply, if_true, star_one, one_mul]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg (fun h' => h (by rw [h'])), if_neg h]
      -- y ≠ x so the entry vanishes
  · intro b _ hb
    have : ¬ x = σ.symm b := by
      intro h; apply hb; rw [h]; simp
    simp [this]
  · simp

/-- The pure density matrix of a vector. -/
def pd (φ : R → ℂ) : Matrix R R ℂ := Matrix.of fun x y => φ x * conj (φ y)

lemma permU_pd (σ : Equiv.Perm R) (φ : R → ℂ) :
    permU σ * pd φ * (permU σ)ᴴ = pd (fun x => φ (σ.symm x)) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permU, Matrix.of_apply, pd]
  rw [Finset.sum_eq_single (σ.symm y)]
  · simp only [if_true, star_one, mul_one]
    rw [Finset.sum_eq_single (σ.symm x)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- Embedding matrix of an injection. -/
def Jm (ι : R ↪ X) : Matrix R X ℂ := Matrix.of fun r x => if ι r = x then 1 else 0

def Pout (ι : R ↪ X) : Matrix X X ℂ :=
  Matrix.diagonal fun x => if ∃ r, ι r = x then 0 else 1

lemma Pout_herm (ι : R ↪ X) : (Pout ι)ᴴ = Pout ι := by
  unfold Pout; rw [Matrix.diagonal_conjTranspose]; congr 1; funext x
  by_cases h : ∃ r, ι r = x <;> simp [h]

lemma Pout_idem (ι : R ↪ X) : Pout ι * Pout ι = Pout ι := by
  unfold Pout; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext x
  by_cases h : ∃ r, ι r = x <;> simp [h]

lemma Jm_mul_conj (ι : R ↪ X) : Jm ι * (Jm ι)ᴴ = 1 := by
  ext r r'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jm, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (ι r)]
  · by_cases h : r = r'
    · subst h; simp
    · simp [h, Ne.symm (fun h' => h (ι.injective h'))]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma Pout_conjJ (ι : R ↪ X) : Pout ι * (Jm ι)ᴴ = 0 := by
  ext x r
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jm, Pout, Matrix.of_apply,
    Matrix.diagonal_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single x]
  · simp only [if_true]
    by_cases h : ι r = x
    · rw [if_pos ⟨r, h⟩]; simp
    · simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma J_Pout (ι : R ↪ X) : Jm ι * Pout ι = 0 := by
  have := congrArg Matrix.conjTranspose (Pout_conjJ ι)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  rw [Pout_herm] at this; exact this

lemma JconjJ_add_Pout (ι : R ↪ X) : (Jm ι)ᴴ * Jm ι + Pout ι = 1 := by
  ext x y
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Jm, Pout,
    Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hx : ∃ r, ι r = x
  · obtain ⟨r, hr⟩ := hx
    rw [Finset.sum_eq_single r]
    · subst hr
      by_cases hxy : ι r = y
      · subst hxy; simp
      · simp [hxy]
    · intro b _ hb
      have : ι b ≠ x := by rw [← hr]; exact fun h => hb (ι.injective h)
      simp [this]
    · simp
  · have h0 : ∀ r, ι r ≠ x := fun r h => hx ⟨r, h⟩
    rw [Finset.sum_eq_zero (fun r _ => by simp [h0 r])]
    by_cases hxy : x = y
    · subst hxy; simp [hx]
    · simp [hxy]

/-- Lift an operator on the registers to the qubit space, identity outside the image. -/
def liftU (ι : R ↪ X) (U : Matrix R R ℂ) : Matrix X X ℂ := (Jm ι)ᴴ * U * Jm ι + Pout ι

lemma liftU_unitary (ι : R ↪ X) (U : Matrix R R ℂ) (hU : Uᴴ * U = 1) :
    (liftU ι U)ᴴ * liftU ι U = 1 := by
  unfold liftU
  have hP : (Pout ι)ᴴ = Pout ι := Pout_herm ι
  have hPP : Pout ι * Pout ι = Pout ι := Pout_idem ι
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hP]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have e1 : (Jm ι)ᴴ * (Uᴴ * (Jm ι * ((Jm ι)ᴴ * (U * Jm ι)))) = (Jm ι)ᴴ * Jm ι := by
    rw [← Matrix.mul_assoc (Jm ι), Jm_mul_conj, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul]
  have e2 : (Jm ι)ᴴ * (Uᴴ * (Jm ι * Pout ι)) = 0 := by rw [J_Pout]; simp
  have e3 : Pout ι * ((Jm ι)ᴴ * (U * Jm ι)) = 0 := by
    rw [← Matrix.mul_assoc, Pout_conjJ]; simp
  rw [e1, e2, e3, hPP, add_zero, zero_add]
  exact JconjJ_add_Pout ι

lemma liftU_conj (ι : R ↪ X) (U ρ : Matrix R R ℂ) :
    liftU ι U * ((Jm ι)ᴴ * ρ * Jm ι) * (liftU ι U)ᴴ = (Jm ι)ᴴ * (U * ρ * Uᴴ) * Jm ι := by
  unfold liftU
  have hP : (Pout ι)ᴴ = Pout ι := Pout_herm ι
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hP]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have e1 : Jm ι * ((Jm ι)ᴴ * (ρ * (Jm ι * ((Jm ι)ᴴ * (Uᴴ * Jm ι))))) = ρ * (Uᴴ * Jm ι) := by
    rw [← Matrix.mul_assoc (Jm ι) (Jm ι)ᴴ, Jm_mul_conj, Matrix.one_mul,
      ← Matrix.mul_assoc (Jm ι) (Jm ι)ᴴ, Jm_mul_conj, Matrix.one_mul]
  have e2 : Jm ι * ((Jm ι)ᴴ * (ρ * (Jm ι * Pout ι))) = 0 := by rw [J_Pout]; simp
  have e3 : Pout ι * ((Jm ι)ᴴ * (ρ * (Jm ι * ((Jm ι)ᴴ * (Uᴴ * Jm ι))))) = 0 := by
    rw [← Matrix.mul_assoc, Pout_conjJ]; simp
  have e4 : Pout ι * ((Jm ι)ᴴ * (ρ * (Jm ι * Pout ι))) = 0 := by
    rw [← Matrix.mul_assoc, Pout_conjJ]; simp
  rw [e1, e2, e3, e4]
  simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc]

end mats

section povm

variable {W' X' : Type} [Fintype W'] [DecidableEq W'] [Fintype X'] [DecidableEq X']

open scoped Kronecker

lemma one_sub_contraction_psd (Tm : Matrix W' W' ℂ)
    (hT : ∀ v : W' → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w)) :
    (1 - Tmᴴ * Tm).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have h1 : star v ⬝ᵥ v = ((∑ w, Complex.normSq (v w) : ℝ) : ℂ) := by
      unfold dotProduct; push_cast
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    have h2 : star (Tm *ᵥ v) ⬝ᵥ (Tm *ᵥ v) = ((∑ c, Complex.normSq ((Tm *ᵥ v) c) : ℝ) : ℂ) := by
      unfold dotProduct; push_cast
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    rw [h1, h2, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (by linarith [hT v])

noncomputable def Gd (good : X' → Prop) : Matrix X' X' ℂ :=
  Matrix.diagonal fun x => if good x then 1 else 0

lemma Gd_psd (good : X' → Prop) : (Gd good).PosSemidef := by
  unfold Gd; apply Matrix.PosSemidef.diagonal
  intro x; simp only [Pi.zero_apply]; split_ifs <;> simp

lemma one_sub_Gd_psd (good : X' → Prop) : (1 - Gd good).PosSemidef := by
  have : 1 - Gd good = Matrix.diagonal fun x => if good x then 0 else 1 := by
    unfold Gd; rw [← Matrix.diagonal_one, Matrix.diagonal_sub]; congr 1; funext x
    split_ifs <;> simp
  rw [this]; apply Matrix.PosSemidef.diagonal
  intro x; simp only [Pi.zero_apply]; split_ifs <;> simp

/-- The final POVM on (selected data) × (rest). -/
noncomputable def Mr (Tm : Matrix W' W' ℂ) (good : X' → Prop) :
    Option W' → Matrix (W' × X') (W' × X') ℂ
  | some c => Matrix.vecMulVec (star (Tm c)) (Tm c) ⊗ₖ Gd good
  | none => (1 - Tmᴴ * Tm) ⊗ₖ Gd good + (1 : Matrix W' W' ℂ) ⊗ₖ (1 - Gd good)

lemma Mr_psd (Tm : Matrix W' W' ℂ) (good : X' → Prop)
    (hT : ∀ v : W' → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w))
    (o : Option W') : (Mr Tm good o).PosSemidef := by
  cases o with
  | some c => exact (Matrix.posSemidef_vecMulVec_star_self _).kronecker (Gd_psd good)
  | none =>
    exact ((one_sub_contraction_psd Tm hT).kronecker (Gd_psd good)).add
      (Matrix.PosSemidef.one.kronecker (one_sub_Gd_psd good))

lemma Mr_sum (Tm : Matrix W' W' ℂ) (good : X' → Prop) : ∑ o, Mr Tm good o = 1 := by
  rw [Fintype.sum_option]
  ext ⟨w, x⟩ ⟨w', x'⟩
  simp only [Mr, Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Prod.mk.injEq]
  have e1 : ∑ c, star (Tm c w) * Tm c w' * Gd good x x' =
      (∑ c, star (Tm c w) * Tm c w') * Gd good x x' := by rw [Finset.sum_mul]
  rw [e1]
  by_cases hw : w = w' <;> by_cases hx : x = x' <;> simp [hw, hx, Complex.star_def] <;> ring

lemma effectProb_lift {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
    (ι : R ↪ X) (M ρ : Matrix R R ℂ) (c : ℂ) :
    (((Jm ι)ᴴ * M * Jm ι + c • Pout ι) * ((Jm ι)ᴴ * ρ * Jm ι)).trace = (M * ρ).trace := by
  rw [Matrix.add_mul, Matrix.trace_add]
  have h0 : (c • Pout ι * ((Jm ι)ᴴ * ρ * Jm ι)).trace = 0 := by
    rw [Matrix.smul_mul, Matrix.trace_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Pout_conjJ]; simp
  rw [h0, add_zero]
  have : (Jm ι)ᴴ * M * Jm ι * ((Jm ι)ᴴ * ρ * Jm ι) = (Jm ι)ᴴ * (M * ρ) * Jm ι := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Jm ι) (Jm ι)ᴴ, Jm_mul_conj, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Jm_mul_conj, Matrix.one_mul]

/-- The success weight of the outcome `some c` on a pure state of the registers. -/
lemma trace_Mr_pd (Tm : Matrix W' W' ℂ) (good : X' → Prop) (Ψ : W' × X' → ℂ) (c : W') :
    ((Mr Tm good (some c)) * pd Ψ).trace =
      ∑ x, (if good x then ((Complex.normSq (∑ w, Tm c w * Ψ (w, x)) : ℝ) : ℂ) else 0) := by
  unfold Mr pd Gd
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.diagonal_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have e : ∀ w, ∑ p : W' × X', star (Tm c w) * Tm c p.1 * (if x = p.2 then (if good x then 1 else 0) else 0) *
      (Ψ p * conj (Ψ (w, x))) =
      (if good x then star (Tm c w) * conj (Ψ (w, x)) * ∑ w', Tm c w' * Ψ (w', x) else 0) := by
    intro w
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · split_ifs with hg
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w' _ => ?_); simp; ring
      · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp_rw [e]
  split_ifs with hg
  · rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [map_mul, Complex.star_def]
  · simp

end povm


section prog

open RandomStreamCI.CodeIntersection

variable {Al : Type} [Fintype Al] [DecidableEq Al] {n k' NQ : ℕ}

lemma pd_psd {R : Type} [Fintype R] (φ : R → ℂ) : (pd φ).PosSemidef := by
  have : pd φ = Matrix.vecMulVec φ (star φ) := by
    ext x y; simp [pd, Matrix.vecMulVec_apply, Complex.star_def]
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star φ

lemma trace_pd {R : Type} [Fintype R] (φ : R → ℂ) :
    (pd φ).trace = ((∑ r, Complex.normSq (φ r) : ℝ) : ℂ) := by
  unfold pd Matrix.trace; push_cast
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [Matrix.diag_apply, Matrix.of_apply]
  rw [Complex.mul_conj]

/-- Lift a register operator to the qubits by the embedding. -/
noncomputable def liftR {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
    (ι : R ↪ X) (ρ : Matrix R R ℂ) : Matrix X X ℂ := (Jm ι)ᴴ * ρ * Jm ι

/-- A one-operator channel. -/
noncomputable def chan {R : Type} [Fintype R] [DecidableEq R] (ι : R ↪ QAlgorithms.Qubits NQ)
    (U : Matrix R R ℂ) (hU : Uᴴ * U = 1) : FiniteChannel NQ where
  count := 1
  kraus := fun _ => liftU ι U
  complete := by
    unfold QAlgorithms.IsKrausFamily
    rw [Fintype.sum_unique]
    convert liftU_unitary ι U hU
  count_bound := Nat.one_le_pow _ _ (by positivity)

lemma chan_apply {R : Type} [Fintype R] [DecidableEq R] (ι : R ↪ QAlgorithms.Qubits NQ)
    (U : Matrix R R ℂ) (hU : Uᴴ * U = 1) (ρ : Matrix R R ℂ) :
    (chan ι U hU).apply (liftR ι ρ) = liftR ι (U * ρ * Uᴴ) := by
  unfold FiniteChannel.apply QAlgorithms.krausApply chan liftR
  simp only
  rw [Fintype.sum_unique]
  convert liftU_conj ι U ρ

/-- The data normalization. -/
noncomputable def c0 (n k' : ℕ) (Al : Type) [Fintype Al] : ℝ :=
  (Real.sqrt (Fintype.card ((Fin n → Al) × (Fin n → Fin k' → Al))))⁻¹

lemma c0_sq [Nonempty Al] :
    c0 n k' Al ^ 2 * (Fintype.card ((Fin n → Al) × (Fin n → Fin k' → Al)) : ℝ) = 1 := by
  unfold c0
  have hpos : (0:ℝ) < Fintype.card ((Fin n → Al) × (Fin n → Fin k' → Al)) := by
    exact_mod_cast Fintype.card_pos
  rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Initial vector: all data uniform, all ancillas zero. -/
noncomputable def phi0 (n k' : ℕ) (Al : Type) [Fintype Al] [DecidableEq Al] (r : Reg n k' Al) : ℂ :=
  ((c0 n k' Al : ℝ) : ℂ) * ((ind (fun _ => false) r : ℝ) : ℂ)

lemma stA_empty_eq (H : Fin n × Al → Bool) (r : Reg n k' Al) :
    stA H ∅ r = ind (fun _ => false) r := by
  unfold stA ind; simp

lemma sum_normSq_c0_ind [Nonempty Al] (H : Fin n × Al → Bool) :
    ∑ r : Reg n k' Al, Complex.normSq (((c0 n k' Al : ℝ) : ℂ) * ((ind H r : ℝ) : ℂ)) = 1 := by
  have e : ∀ r : Reg n k' Al, Complex.normSq (((c0 n k' Al : ℝ) : ℂ) * ((ind H r : ℝ) : ℂ)) =
      c0 n k' Al ^ 2 * ind H r := by
    intro r
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq, ind_sq]
  simp_rw [e]
  rw [← Finset.mul_sum, sum_ind, c0_sq]

lemma initial_valid [Nonempty Al] (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ) :
    QAlgorithms.IsDensityMatrix (liftR ι (pd (phi0 n k' Al))) := by
  unfold liftR
  refine ⟨(pd_psd _).conjTranspose_mul_mul_same _, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Jm_mul_conj, Matrix.one_mul, trace_pd]
  unfold phi0
  rw [sum_normSq_c0_ind]; simp

lemma Pout_psd {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] (ι : R ↪ X) :
    (Pout ι).PosSemidef := by
  unfold Pout; apply Matrix.PosSemidef.diagonal
  intro x; simp only [Pi.zero_apply]; split_ifs <;> simp

/-- The measurement on the qubits. -/
noncomputable def meas (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ) (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (o : Option (Fin n → Al)) : Matrix (QAlgorithms.Qubits NQ) (QAlgorithms.Qubits NQ) ℂ :=
  (Jm ι)ᴴ * Mr Tm (fun x : RegX n k' Al => goodZ x.2) o * Jm ι +
    (if o = none then (1:ℂ) else 0) • Pout ι

lemma meas_valid (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ) (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (hT : ∀ v : (Fin n → Al) → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w)) :
    QAlgorithms.IsPOVM (meas ι Tm) := by
  refine ⟨fun o => ?_, ?_⟩
  · have h1 := (Mr_psd Tm (fun x : RegX n k' Al => goodZ x.2) hT o).conjTranspose_mul_mul_same (Jm ι)
    unfold meas
    cases o with
    | none => simp only [if_true, one_smul]; exact h1.add (Pout_psd ι)
    | some c => simp only [reduceCtorEq, if_false, zero_smul, add_zero]; exact h1
  · unfold meas
    rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, Mr_sum, Matrix.mul_one,
      ← Finset.sum_smul, Fintype.sum_option]
    simp only [if_true, reduceCtorEq, if_false, Finset.sum_const_zero, add_zero, one_smul]
    convert JconjJ_add_Pout ι

/-- The streaming program. -/
noncomputable def prog [Nonempty Al] (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ)
    (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (hT : ∀ v : (Fin n → Al) → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w)) :
    QuantumProgram n Al where
  q := NQ
  initial := liftR ι (pd (phi0 n k' Al))
  initial_valid := initial_valid ι
  step := fun _ item => chan ι (permU (flipP item.1 item.2)) (permU_unitary _)
  finish := chan ι (permU (selE (n := n) (k' := k') (Al := Al))) (permU_unitary _)
  measurement := meas ι Tm
  measurement_valid := meas_valid ι Tm hT

/-- Addresses read before time `t`. -/
def seenS (π : Order n Al) (t : ℕ) : Finset (Fin n × Al) :=
  Finset.univ.filter (fun u => (π.symm u).val < t)

lemma seenS_zero (π : Order n Al) : seenS π 0 = ∅ := by
  unfold seenS; ext u; simp

lemma seenS_succ (π : Order n Al) (t : ℕ) (h : t < Fintype.card (Address n Al)) :
    seenS π (t + 1) = insert (π ⟨t, h⟩) (seenS π t) := by
  unfold seenS; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h1 | h1
    · exact Or.inr h1
    · left
      have : π.symm u = ⟨t, h⟩ := Fin.ext h1
      rw [← this]; simp
  · rintro (h1 | h1)
    · rw [h1]; simp
    · omega

lemma not_mem_seenS (π : Order n Al) (t : ℕ) (h : t < Fintype.card (Address n Al)) :
    π ⟨t, h⟩ ∉ seenS π t := by
  unfold seenS; simp

lemma seenS_all (π : Order n Al) : seenS π (Fintype.card (Address n Al)) = Finset.univ := by
  unfold seenS; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact (π.symm u).isLt

lemma prog_state [Nonempty Al] (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ)
    (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (hT : ∀ v : (Fin n → Al) → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w))
    (H : Oracle n Al) (π : Order n Al) (t : ℕ) (ht : t ≤ Fintype.card (Address n Al)) :
    (prog ι Tm hT).state (H, π) t =
      liftR ι (pd (fun r => ((c0 n k' Al : ℝ) : ℂ) * ((stA H (seenS π t) r : ℝ) : ℂ))) := by
  induction t with
  | zero =>
    simp only [QuantumProgram.state, prog]
    have : phi0 n k' Al = fun r => ((c0 n k' Al : ℝ) : ℂ) * ((stA H (seenS π 0) r : ℝ) : ℂ) := by
      funext r; rw [seenS_zero, stA_empty_eq]; rfl
    rw [this]
  | succ t ih =>
    have h : t < Fintype.card (Address n Al) := ht
    simp only [QuantumProgram.state, dif_pos h]
    rw [ih h.le]
    simp only [prog]
    rw [chan_apply, permU_pd]
    congr 2
    funext r
    simp only [streamItem]
    rw [seenS_succ π t h, stA_insert H _ _ (not_mem_seenS π t h)]
    rfl

/-- Final register amplitudes after the selection permutation. -/
noncomputable def PsiF (n k' : ℕ) (Al : Type) [Fintype Al] [DecidableEq Al] (H : Fin n × Al → Bool)
    (r : Reg n k' Al) : ℂ :=
  ((c0 n k' Al : ℝ) : ℂ) * ((ind H (selV r) : ℝ) : ℂ)

lemma meas_prob (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ) (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (o : Option (Fin n → Al)) (ρ : Matrix (Reg n k' Al) (Reg n k' Al) ℂ) :
    QAlgorithms.effectProb (meas ι Tm o) (liftR ι ρ) =
      ((Mr Tm (fun x : RegX n k' Al => goodZ x.2) o) * ρ).trace.re := by
  unfold QAlgorithms.effectProb meas liftR
  rw [effectProb_lift]

lemma prog_outcome [Nonempty Al] (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ)
    (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (hT : ∀ v : (Fin n → Al) → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w))
    (H : Oracle n Al) (π : Order n Al) (o : Option (Fin n → Al)) :
    (prog ι Tm hT).outcomeProbability (H, π) o =
      ((Mr Tm (fun x : RegX n k' Al => goodZ x.2) o) * pd (PsiF n k' Al H)).trace.re := by
  unfold QuantumProgram.outcomeProbability
  rw [prog_state ι Tm hT H π _ le_rfl]
  simp only [prog]
  rw [chan_apply, permU_pd]
  show QAlgorithms.effectProb (meas ι Tm o) (liftR ι _) = _
  rw [meas_prob]
  congr 4
  funext r
  rw [seenS_all, stA_univ]
  rfl

lemma prog_success [Nonempty Al] (ι : Reg n k' Al ↪ QAlgorithms.Qubits NQ)
    (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ)
    (hT : ∀ v : (Fin n → Al) → ℂ, ∑ c, Complex.normSq ((Tm *ᵥ v) c) ≤ ∑ w, Complex.normSq (v w))
    (C : Finset (Fin n → Al)) (π : Order n Al) :
    (prog ι Tm hT).successAtOrder C π =
      (Fintype.card (Oracle n Al) : ℝ)⁻¹ * ∑ H : Oracle n Al, ∑ c : Fin n → Al,
        (if c ∈ C ∧ ∀ i, H (i, c i) = true then
          ∑ x : RegX n k' Al, (if goodZ x.2 then
            Complex.normSq (∑ w, Tm c w * PsiF n k' Al H (w, x)) else 0) else 0) := by
  unfold QuantumProgram.successAtOrder
  congr 1
  · simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  apply Finset.sum_congr (by convert rfl)
  intro H _
  rw [Fintype.sum_option]
  rw [if_neg (show ¬ ValidOutput C H none from fun h => h), zero_add]
  apply Finset.sum_congr (by convert rfl)
  intro c _
  by_cases hc : c ∈ C ∧ ∀ i, H (i, c i) = true
  · rw [if_pos (show ValidOutput C H (some c) from hc), if_pos hc]
    rw [prog_outcome, trace_Mr_pd]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp
  · rw [if_neg (show ¬ ValidOutput C H (some c) from hc), if_neg hc]

end prog

section anal

variable {Al : Type} [Fintype Al] [DecidableEq Al] {n k' : ℕ}

noncomputable def tauG (H : Fin n × Al → Bool) (w : Fin n → Al) : ℂ :=
  ∏ i, ((tau1 (fun a => H (i, a)) (w i) : ℝ) : ℂ)

noncomputable def Gx (H : Fin n × Al → Bool) (x : RegX n k' Al) : ℝ :=
  ∏ i, ∏ j' : Fin k', (if x.2 i (swp (x.2 i) j'.succ) = H (i, x.1 i j') then (1:ℝ) else 0)

noncomputable def muX (H : Fin n × Al → Bool) (x : RegX n k' Al) : ℂ :=
  ((c0 n k' Al : ℝ) : ℂ) * ((Gx H x : ℝ) : ℂ) *
    ∏ i, ((Real.sqrt ((Finset.univ.filter (fun a => H (i, a) = true)).card : ℝ) : ℝ) : ℂ)

lemma ind_eq_tau1 (h : Al → Bool) (u : Al) :
    (if h u = true then (1:ℝ) else 0) =
      Real.sqrt ((Finset.univ.filter (fun a => h a = true)).card : ℝ) * tau1 h u := by
  unfold tau1
  split_ifs with hu
  · have hpos : (0:ℝ) < Real.sqrt ((Finset.univ.filter (fun a => h a = true)).card : ℝ) := by
      apply Real.sqrt_pos.mpr
      have : 0 < (Finset.univ.filter (fun a => h a = true)).card :=
        Finset.card_pos.mpr ⟨u, by simp [hu]⟩
      exact_mod_cast this
    field_simp
  · simp

lemma PsiF_good (H : Fin n × Al → Bool) (w : Fin n → Al) (x : RegX n k' Al) (hx : goodZ x.2) :
    PsiF n k' Al H (w, x) = muX H x * tauG H w := by
  unfold PsiF muX tauG
  rw [ind_selV_good H (w, x) hx]
  simp only
  have e : (∏ i, (if H (i, w i) = true then (1:ℝ) else 0)) =
      (∏ i, Real.sqrt ((Finset.univ.filter (fun a => H (i, a) = true)).card : ℝ)) *
        ∏ i, tau1 (fun a => H (i, a)) (w i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact ind_eq_tau1 (fun a => H (i, a)) (w i)
  rw [e]
  unfold Gx
  push_cast
  ring

lemma normSq_PsiF (H : Fin n × Al → Bool) (r : Reg n k' Al) :
    Complex.normSq (PsiF n k' Al H r) = c0 n k' Al ^ 2 * ind H (selV r) := by
  unfold PsiF
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq, ind_sq]

lemma total_PsiF [Nonempty Al] (H : Fin n × Al → Bool) :
    ∑ r : Reg n k' Al, Complex.normSq (PsiF n k' Al H r) = 1 := by
  simp_rw [normSq_PsiF]
  rw [← Finset.mul_sum]
  rw [show ∑ r : Reg n k' Al, ind H (selV r) = ∑ r : Reg n k' Al, ind H r from
    Equiv.sum_comp (selE (n := n) (k' := k') (Al := Al)) (fun r => ind H r)]
  rw [sum_ind, c0_sq]

/-- Success weight factorizes over the classical part and the Yamakawa–Zhandry part. -/
lemma success_factor (Tm : Matrix (Fin n → Al) (Fin n → Al) ℂ) (C : Finset (Fin n → Al))
    (H : Fin n × Al → Bool) :
    ∑ c : Fin n → Al, (if c ∈ C ∧ ∀ i, H (i, c i) = true then
          ∑ x : RegX n k' Al, (if goodZ x.2 then
            Complex.normSq (∑ w, Tm c w * PsiF n k' Al H (w, x)) else 0) else 0) =
      (∑ x : RegX n k' Al, (if goodZ x.2 then Complex.normSq (muX H x) else 0)) *
        ∑ c : Fin n → Al, (if c ∈ C ∧ ∀ i, H (i, c i) = true then
          Complex.normSq ((Tm *ᵥ tauG H) c) else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with hc
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with hx
    · have : ∑ w, Tm c w * PsiF n k' Al H (w, x) = muX H x * (Tm *ᵥ tauG H) c := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [PsiF_good H w x hx]; ring
      rw [this, Complex.normSq_mul]
    · simp
  · simp

lemma PG_eq (H : Fin n × Al → Bool) :
    ∑ r : Reg n k' Al, (if goodZ r.2.2 then Complex.normSq (PsiF n k' Al H r) else 0) =
      (∑ x : RegX n k' Al, (if goodZ x.2 then Complex.normSq (muX H x) else 0)) *
        ∑ w, Complex.normSq (tauG H w) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro w _
  split_ifs with hx
  · rw [PsiF_good H w x hx, Complex.normSq_mul]
  · simp

lemma nsq_tauG (H : Fin n × Al → Bool) :
    ∑ w, Complex.normSq (tauG H w) =
      ∏ i, (if (Finset.univ.filter (fun a => H (i, a) = true)).Nonempty then (1:ℝ) else 0) := by
  unfold tauG
  simp_rw [map_prod, Complex.normSq_ofReal]
  rw [← Fintype.prod_sum (fun i (u : Al) => tau1 (fun a => H (i, a)) u * tau1 (fun a => H (i, a)) u)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← sum_tau1_sq]
  refine Finset.sum_congr rfl (fun u _ => by ring)

lemma bad_mass_le (H : Fin n × Al → Bool) :
    ∑ r : Reg n k' Al, (if goodZ r.2.2 then 0 else Complex.normSq (PsiF n k' Al H r)) ≤
      c0 n k' Al ^ 2 * ∑ i : Fin n, ∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
        ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else (Fintype.card Al : ℝ)) := by
  simp_rw [← bad_coord_mass]
  simp_rw [normSq_PsiF]
  have e1 : ∑ r : Reg n k' Al, (if goodZ r.2.2 then 0 else c0 n k' Al ^ 2 * ind H (selV r)) =
      ∑ r : Reg n k' Al, (if goodZ r.2.2 then 0 else c0 n k' Al ^ 2 * ind H r) := by
    exact Equiv.sum_comp (selE (n := n) (k' := k') (Al := Al))
      (fun r => if goodZ r.2.2 then 0 else c0 n k' Al ^ 2 * ind H r)
  rw [e1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  split_ifs with hg
  · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => by
      split_ifs <;> simp [ind_nonneg]))
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    obtain ⟨i, hi⟩ : ∃ i, ∀ j, r.2.2 i j = false := by
      by_contra hc
      apply hg
      intro i
      by_contra hi
      apply hc
      refine ⟨i, fun j => ?_⟩
      by_contra hj
      exact hi ⟨j, by simpa using hj⟩
    calc ind H r = (if ∀ j, r.2.2 i j = false then ind H r else 0) := by rw [if_pos hi]
      _ ≤ ∑ i', (if ∀ j, r.2.2 i' j = false then ind H r else 0) :=
          Finset.single_le_sum (f := fun i' => if ∀ j, r.2.2 i' j = false then ind H r else 0)
            (fun i' _ => by split_ifs <;> simp [ind_nonneg]) (Finset.mem_univ i)

lemma sum_oracle_prodG (G : Fin n → (Al → Bool) → ℝ) :
    ∑ H : Fin n × Al → Bool, ∏ i, G i (fun a => H (i, a)) = ∏ i, ∑ h, G i h := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin n) Al Bool) _ _ (fun H => rfl)

/-- Averaged mass of the ancilla patterns with a coordinate without success. -/
lemma avg_bad_le [Nonempty Al] :
    ∑ H : Fin n × Al → Bool, c0 n k' Al ^ 2 * ∑ i : Fin n, ∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
        ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else (Fintype.card Al : ℝ)) ≤
      (Fintype.card (Fin n × Al → Bool) : ℝ) * n *
        Real.exp (-((k' + 1 : ℕ) : ℝ) / 2 + ((k' + 1 : ℕ) : ℝ)^2 / (8 * Fintype.card Al)) := by
  set Q : ℝ := (Fintype.card Al : ℝ) with hQd
  have hQ0 : 0 < Q := by rw [hQd]; exact_mod_cast Fintype.card_pos
  set E := Real.exp (-((k' + 1 : ℕ) : ℝ) / 2 + ((k' + 1 : ℕ) : ℝ)^2 / (8 * Fintype.card Al)) with hE
  set B : ℝ := 2 ^ Fintype.card Al * Q ^ (k' + 1) with hB
  have hB0 : 0 < B := by positivity
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hi : ∀ i : Fin n, ∑ H : Fin n × Al → Bool, ∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
      ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else Q) ≤ B ^ n * E := by
    intro i
    have e1 : ∀ H : Fin n × Al → Bool, (∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
        ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else Q)) =
        ∏ i', (if i' = i then
          ((Finset.univ.filter (fun a => H (i', a) = false)).card : ℝ) ^ (k' + 1) else Q ^ (k' + 1)) := by
      intro H
      refine Finset.prod_congr rfl (fun i' _ => ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [Finset.sum_congr rfl (fun H _ => e1 H)]
    have hprod := sum_oracle_prodG (n := n) (Al := Al) (fun i' h => if i' = i then
      ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ (k' + 1) else Q ^ (k' + 1))
    simp only at hprod
    rw [hprod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [if_true]
    have e2 : ∏ x ∈ Finset.univ.erase i, ∑ h : Al → Bool,
        (if x = i then ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ (k' + 1)
          else Q ^ (k' + 1)) = B ^ (n - 1) := by
      have hx : ∀ x ∈ Finset.univ.erase i, ∑ h : Al → Bool,
          (if x = i then ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ (k' + 1)
            else Q ^ (k' + 1)) = B := by
        intro x hx
        rw [Finset.sum_congr rfl (fun h _ => if_neg (Finset.ne_of_mem_erase hx))]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hB]
        simp [Fintype.card_fun, Fintype.card_bool]
      rw [Finset.prod_congr rfl hx, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [e2]
    have h1 := avg_miss_le (Al := Al) (k' + 1) Fintype.card_pos
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
    have e3 : B ^ n = B * B ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e3]
    have hBp : 0 ≤ B ^ (n - 1) := by positivity
    calc (∑ h : Al → Bool, ((Finset.univ.filter (fun a => h a = false)).card : ℝ) ^ (k' + 1)) *
          B ^ (n - 1) ≤ (B * E) * B ^ (n - 1) := by
            apply mul_le_mul_of_nonneg_right _ hBp
            rw [hB, hE]; exact h1
      _ = B * B ^ (n - 1) * E := by ring
  calc c0 n k' Al ^ 2 * ∑ i : Fin n, ∑ H : Fin n × Al → Bool, ∏ i', ∏ _j : Fin (k' + 1),
        (if i' = i then ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ) else Q)
      ≤ c0 n k' Al ^ 2 * ∑ _i : Fin n, B ^ n * E := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hi i)) (sq_nonneg _)
    _ = (Fintype.card (Fin n × Al → Bool) : ℝ) * n * E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc := c0_sq (n := n) (k' := k') (Al := Al)
        have hcard : (Fintype.card ((Fin n → Al) × (Fin n → Fin k' → Al)) : ℝ) = Q ^ (n * (k' + 1)) := by
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun,
            Fintype.card_fin]
          push_cast
          rw [← hQd, ← pow_mul, ← pow_add]; congr 1; ring
        have hO : (Fintype.card (Fin n × Al → Bool) : ℝ) = (2 ^ Fintype.card Al) ^ n := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
          push_cast; rw [← pow_mul, mul_comm]
        rw [hcard] at hc
        have hBn : B ^ n = (2 ^ Fintype.card Al) ^ n * Q ^ (n * (k' + 1)) := by
          rw [hB, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k' + 1) n]
        have hc' : c0 n k' Al ^ 2 = (Q ^ (n * (k' + 1)))⁻¹ := by
          have hq : (0:ℝ) < Q ^ (n * (k' + 1)) := by positivity
          field_simp; linarith [hc]
        rw [hO, hBn, hc']
        have hq : (0:ℝ) < Q ^ (n * (k' + 1)) := by positivity
        field_simp

end anal

section mainK

open RandomStreamCI.CodeIntersection

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m k' NQ : ℕ}
variable (ψ : AddChar K ℂ) (C : Finset (Fin n → Fin m → K))
  (Dec : (Fin n → Fin m → K) → (Fin n → Fin m → K))

lemma tauG_eq_tauH (H : Fin n × (Fin m → K) → Bool) : tauG H = tauH H := rfl

lemma nsq_tauG_cases (H : Fin n × (Fin m → K) → Bool) :
    nsq (tauH H) = 1 ∨ nsq (tauH H) = 0 := by
  have h := nsq_tauG (n := n) (Al := Fin m → K) H
  unfold nsq
  rw [← tauG_eq_tauH, h]
  by_cases hall : ∀ i, (Finset.univ.filter (fun a => H (i, a) = true)).Nonempty
  · left; exact Finset.prod_eq_one (fun i _ => by rw [if_pos (hall i)])
  · right
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg (by rw [Finset.not_nonempty_iff_eq_empty]; exact hi)])

/-- Per-oracle inequality: success dominates the YZ bound minus the selection failure. -/
lemma per_oracle (hψ : ∃ a, ψ a ≠ 1) (V : Submodule K (Fin n → Fin m → K))
    (hC : ∀ c, c ∈ C ↔ c ∈ V) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (H : Fin n × (Fin m → K) → Bool) :
    (1 - θ)^2 * (1 - nsq (bH ψ C Dec H)) -
        3 * (nsq (bH ψ C Dec H) + nsq (psiD C (bH ψ C Dec H))) / θ -
      ∑ r : Reg n k' (Fin m → K), (if goodZ r.2.2 then 0 else Complex.normSq (PsiF n k' _ H r)) ≤
    ∑ c : Fin n → Fin m → K, (if c ∈ C ∧ ∀ i, H (i, c i) = true then
          ∑ x : RegX n k' (Fin m → K), (if goodZ x.2 then
            Complex.normSq (∑ w, Tmat ψ C Dec c w * PsiF n k' _ H (w, x)) else 0) else 0) := by
  rw [success_factor]
  set SG := ∑ x : RegX n k' (Fin m → K), (if goodZ x.2 then Complex.normSq (muX H x) else 0) with hSG
  set PYZ := ∑ c : Fin n → Fin m → K, (if c ∈ C ∧ ∀ i, H (i, c i) = true then
      Complex.normSq ((Tmat ψ C Dec *ᵥ tauG H) c) else 0) with hPYZ
  set bad := ∑ r : Reg n k' (Fin m → K), (if goodZ r.2.2 then 0 else Complex.normSq (PsiF n k' _ H r))
    with hbad
  set LB := (1 - θ)^2 * (1 - nsq (bH ψ C Dec H)) -
        3 * (nsq (bH ψ C Dec H) + nsq (psiD C (bH ψ C Dec H))) / θ with hLB
  have hSG0 : 0 ≤ SG := Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [Complex.normSq_nonneg])
  have hPYZ0 : 0 ≤ PYZ := Finset.sum_nonneg (fun c _ => by split_ifs <;> simp [Complex.normSq_nonneg])
  have hbad0 : 0 ≤ bad := Finset.sum_nonneg (fun r _ => by split_ifs <;> simp [Complex.normSq_nonneg])
  have hsplit : (∑ r : Reg n k' (Fin m → K),
      (if goodZ r.2.2 then Complex.normSq (PsiF n k' _ H r) else 0)) + bad = 1 := by
    rw [hbad, ← Finset.sum_add_distrib, ← total_PsiF (n := n) (k' := k') (Al := Fin m → K) H]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    split_ifs <;> simp
  rw [PG_eq] at hsplit
  have hβ0 : 0 ≤ nsq (bH ψ C Dec H) := nsq_nonneg _
  have hβ'0 : 0 ≤ nsq (psiD C (bH ψ C Dec H)) := nsq_nonneg _
  have hLB1 : LB ≤ 1 := by
    have h1 : (1 - θ)^2 * (1 - nsq (bH ψ C Dec H)) ≤ 1 := by
      have : (1 - θ)^2 ≤ 1 := by nlinarith
      have : 0 ≤ (1 - θ)^2 := sq_nonneg _
      nlinarith
    have h2 : 0 ≤ 3 * (nsq (bH ψ C Dec H) + nsq (psiD C (bH ψ C Dec H))) / θ := by positivity
    rw [hLB]; linarith
  have hPYZ_eq : PYZ = ∑ c, (if c ∈ C ∧ ∀ i, H (i, c i) = true then
      Complex.normSq (Tmap ψ C Dec (tauH H) c) else 0) := by
    rw [hPYZ, Tmat_mulVec, tauG_eq_tauH]
  rcases nsq_tauG_cases H with h1 | h0
  · -- normalized state
    have hNS : ∑ w, Complex.normSq (tauG H w) = 1 := by
      have := h1; unfold nsq at this; rw [← tauG_eq_tauH] at this; exact this
    rw [hNS, mul_one] at hsplit
    have hyz := yz_bound ψ C Dec hψ V hC (tauH H) h1 (fun c => ∀ i, H (i, c i) = true)
      (fun c hc => by
        intro i
        by_contra hi
        apply hc
        unfold tauH
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have : tau1 (fun a => H (i, a)) (c i) = 0 := by
          unfold tau1; rw [if_neg hi]
        rw [this]; simp) θ hθ0 hθ1
    have hb : (fun e => if GoodE C Dec e then 0 else fourier ψ (tauH H) e) = bH ψ C Dec H := rfl
    rw [hb] at hyz
    have hyz' : LB ≤ PYZ := by
      refine le_of_le_of_eq hyz ?_
      rw [hPYZ_eq]
      apply Finset.sum_congr rfl
      intro c _
      split_ifs <;> rfl
    have hP1 : PYZ ≤ 1 := by
      rw [hPYZ_eq]
      calc _ ≤ ∑ c, Complex.normSq (Tmap ψ C Dec (tauH H) c) :=
            Finset.sum_le_sum (fun c _ => by split_ifs <;> simp [Complex.normSq_nonneg])
        _ = nsq (Tmap ψ C Dec (tauH H)) := rfl
        _ ≤ nsq (tauH H) := nsq_Tmap_le ψ C Dec hψ _
        _ = 1 := h1
    have hS1 : SG ≤ 1 := by linarith
    nlinarith
  · have hNS : ∑ w, Complex.normSq (tauG H w) = 0 := by
      have := h0; unfold nsq at this; rw [← tauG_eq_tauH] at this; exact this
    rw [hNS, mul_zero, zero_add] at hsplit
    have : 0 ≤ SG * PYZ := mul_nonneg hSG0 hPYZ0
    linarith

lemma main_bound (hψ : ∃ a, ψ a ≠ 1) (hm : 0 < m) (V : Submodule K (Fin n → Fin m → K))
    (hC : ∀ c, c ∈ C ↔ c ∈ V) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (ι : Reg n k' (Fin m → K) ↪ QAlgorithms.Qubits NQ) (π : Order n (Fin m → K)) :
    (1 - θ)^2 * (1 - ∑ e, (if GoodE C Dec e then 0 else noiseWW e)) -
        6 * (∑ e, (if GoodE C Dec e then 0 else noiseWW e)) / θ -
        n * Real.exp (-((k' + 1 : ℕ) : ℝ) / 2 + ((k' + 1 : ℕ) : ℝ)^2 / (8 * Fintype.card (Fin m → K))) ≤
      (prog ι (Tmat ψ C Dec) (fun v => Tmat_contraction ψ C Dec hψ v)).successAtOrder C π := by
  rw [prog_success]
  set δ := ∑ e, (if GoodE C Dec e then 0 else noiseWW e) with hδ
  set E := Real.exp (-((k' + 1 : ℕ) : ℝ) / 2 + ((k' + 1 : ℕ) : ℝ)^2 / (8 * Fintype.card (Fin m → K)))
    with hE
  have hOeq : (Fintype.card (Oracle n (Fin m → K)) : ℝ) =
      (Fintype.card (Fin n × (Fin m → K) → Bool) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [hOeq]
  set O : ℝ := (Fintype.card (Fin n × (Fin m → K) → Bool) : ℝ) with hO
  have hO0 : 0 < O := by rw [hO]; exact_mod_cast Fintype.card_pos
  set β := fun H : Fin n × (Fin m → K) → Bool => nsq (bH ψ C Dec H) with hβ
  set β' := fun H : Fin n × (Fin m → K) → Bool => nsq (psiD C (bH ψ C Dec H)) with hβ'
  set bad := fun H : Fin n × (Fin m → K) → Bool => ∑ r : Reg n k' (Fin m → K),
    (if goodZ r.2.2 then 0 else Complex.normSq (PsiF n k' _ H r)) with hbad
  have hper := fun H => per_oracle (k' := k') ψ C Dec hψ V hC θ hθ0 hθ1 H
  have hsum := Finset.sum_le_sum (fun (H : Fin n × (Fin m → K) → Bool) (_ : H ∈ Finset.univ) =>
    hper H)
  have hlin : ∀ H : Fin n × (Fin m → K) → Bool,
      (1 - θ)^2 * (1 - nsq (bH ψ C Dec H)) -
        3 * (nsq (bH ψ C Dec H) + nsq (psiD C (bH ψ C Dec H))) / θ -
      ∑ r : Reg n k' (Fin m → K), (if goodZ r.2.2 then 0 else Complex.normSq (PsiF n k' _ H r)) =
      (1 - θ)^2 - ((1 - θ)^2 + 3 / θ) * β H - (3 / θ) * β' H - bad H := by
    intro H; simp only [hβ, hβ', hbad]; ring
  rw [Finset.sum_congr rfl (fun H _ => hlin H)] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hSβ : ∑ H, β H ≤ O * δ := sum_nsq_bH ψ C Dec hψ hm
  have hSβ' : ∑ H, β' H = ∑ H, β H := sum_nsq_psiD_bH ψ C Dec hψ
  have hSbad : ∑ H, bad H ≤ O * n * E := by
    calc ∑ H, bad H ≤ ∑ H : Fin n × (Fin m → K) → Bool, c0 n k' (Fin m → K) ^ 2 *
          ∑ i : Fin n, ∏ i', ∏ _j : Fin (k' + 1), (if i' = i then
            ((Finset.univ.filter (fun a => H (i, a) = false)).card : ℝ)
              else (Fintype.card (Fin m → K) : ℝ)) :=
          Finset.sum_le_sum (fun H _ => bad_mass_le H)
      _ ≤ O * n * E := avg_bad_le
  have hβ0 : 0 ≤ ∑ H, β H := Finset.sum_nonneg (fun H _ => nsq_nonneg _)
  have hcoef : 0 ≤ (1 - θ)^2 + 3 / θ := by positivity
  have hfin : O * ((1 - θ)^2 * (1 - δ) - 6 * δ / θ - n * E) ≤
      ∑ H : Fin n × (Fin m → K) → Bool, ∑ c : Fin n → Fin m → K,
        (if c ∈ C ∧ ∀ i, H (i, c i) = true then
          ∑ x : RegX n k' (Fin m → K), (if goodZ x.2 then
            Complex.normSq (∑ w, Tmat ψ C Dec c w * PsiF n k' _ H (w, x)) else 0) else 0) := by
    refine le_trans ?_ hsum
    rw [hSβ']
    have h1 : ((1 - θ)^2 + 3 / θ) * ∑ H, β H ≤ ((1 - θ)^2 + 3 / θ) * (O * δ) :=
      mul_le_mul_of_nonneg_left hSβ hcoef
    have h2 : (3 / θ) * ∑ H, β H ≤ (3 / θ) * (O * δ) :=
      mul_le_mul_of_nonneg_left hSβ (by positivity)
    have h3 : O * (6 * δ / θ) = (3 / θ) * (O * δ) + (3 / θ) * (O * δ) := by
      field_simp; ring
    nlinarith
  rw [le_inv_mul_iff₀ hO0]
  convert hfin using 1
  -- the oracle sum in `prog_success` and here agree

end mainK

section final

open RandomStreamCI.CodeIntersection

lemma sum_noiseW {K : Type} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
    (hQ : 2 ≤ Fintype.card (Fin m → K)) : ∑ a : Fin m → K, noiseW a = 1 := by
  unfold noiseW
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : (Finset.univ.filter (fun a : Fin m → K => a = 0)).card = 1 := by
    rw [Finset.filter_eq' Finset.univ (0 : Fin m → K)]; simp
  have h2 : (Finset.univ.filter (fun a : Fin m → K => ¬ a = 0)).card = Fintype.card (Fin m → K) - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → K)))
      (fun a => a = 0)
    rw [h1, Finset.card_univ] at this; omega
  rw [h1, h2]
  have hQ' : (2:ℝ) ≤ (Fintype.card (Fin m → K) : ℝ) := by exact_mod_cast hQ
  have : ((Fintype.card (Fin m → K) - 1 : ℕ) : ℝ) = (Fintype.card (Fin m → K) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [this]
  have hpos : (0:ℝ) < (Fintype.card (Fin m → K) : ℝ) - 1 := by linarith
  field_simp
  ring

lemma sum_noiseWW {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
    (hQ : 2 ≤ Fintype.card (Fin m → K)) : ∑ e : Fin n → Fin m → K, noiseWW e = 1 := by
  unfold noiseWW
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin m → K) => noiseW a)]
  simp [sum_noiseW hQ]

lemma card_alph_ge_two (q m : ℕ) [Field (FieldLabel q)] (hm : 0 < m) :
    2 ≤ Fintype.card (Fin m → FieldLabel q) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  have hq : 2 ≤ Fintype.card (FieldLabel q) := by
    have : Nontrivial (FieldLabel q) := inferInstance
    exact Fintype.one_lt_card
  calc 2 ≤ Fintype.card (FieldLabel q) := hq
    _ = Fintype.card (FieldLabel q) ^ 1 := (pow_one _).symm
    _ ≤ Fintype.card (FieldLabel q) ^ m := Nat.pow_le_pow_right (by omega) hm

/-- Number of qubits used at blocklength `n`. -/
noncomputable def NQf (F : CodeFamily) (n : ℕ) : ℕ :=
  n * (n + 1) * (Nat.log 2 (Fintype.card (F n).Alphabet) + 2)

lemma card_reg_gen {Al : Type} [Fintype Al] (n k' : ℕ) :
    Fintype.card (Reg n k' Al) = (2 * Fintype.card Al) ^ (n * (k' + 1)) := by
  simp only [Reg, RegX, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [mul_pow]
  ring

lemma card_reg_le (F : CodeFamily) (n : ℕ) :
    Fintype.card (Reg n n (F n).Alphabet) ≤ Fintype.card (QAlgorithms.Qubits (NQf F n)) := by
  rw [card_reg_gen]
  set Q := Fintype.card (F n).Alphabet with hQ
  have hq : Fintype.card (QAlgorithms.Qubits (NQf F n)) = 2 ^ (NQf F n) := by
    simp [QAlgorithms.Qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hq]
  have h1 : 2 * Q ≤ 2 ^ (Nat.log 2 Q + 2) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Q
    rw [pow_succ] at this
    rw [pow_succ, pow_succ]
    omega
  calc (2 * Q) ^ (n * (n + 1)) ≤ (2 ^ (Nat.log 2 Q + 2)) ^ (n * (n + 1)) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ (NQf F n) := by
        rw [← pow_mul]; unfold NQf; rw [← hQ]; ring_nf

noncomputable def iotaF (F : CodeFamily) (n : ℕ) :
    Reg n n (F n).Alphabet ↪ QAlgorithms.Qubits (NQf F n) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (card_reg_le F n))

lemma exists_psi (q : ℕ) [Field (FieldLabel q)] : ∃ ψ : AddChar (FieldLabel q) ℂ, ψ 1 ≠ 1 :=
  AddChar.exists_apply_ne_zero.mpr one_ne_zero

noncomputable def psiF (F : CodeFamily) (n : ℕ) : AddChar (FieldLabel (F n).q) ℂ :=
  Classical.choose (exists_psi (F n).q)

lemma psiF_spec (F : CodeFamily) (n : ℕ) : ∃ a, psiF F n a ≠ 1 :=
  ⟨1, Classical.choose_spec (exists_psi (F n).q)⟩

/-- The program family. -/
noncomputable def progF (F : CodeFamily) (decode : (n : ℕ) → (F n).Words → (F n).Words) (n : ℕ) :
    QuantumProgram n (F n).Alphabet :=
  prog (iotaF F n) (Tmat (psiF F n) (F n).code (decode n))
    (fun v => Tmat_contraction (psiF F n) (F n).code (decode n) (psiF_spec F n) v)

lemma dual_eq (F : CodeFamily) (n : ℕ) : (F n).dual = dualSet (F n).code := by
  ext x
  rw [mem_dualSet]
  unfold CodeParameters.dual
  rw [Finset.mem_filter]
  simp [dotW]

lemma noiseWeight_eq (F : CodeFamily) (n : ℕ) (e : (F n).Words) :
    (F n).noiseWeight e = noiseWW e := by
  unfold CodeParameters.noiseWeight noiseWW noiseW
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h : e i = 0 <;> simp [h]

lemma numeric_final (θ δ E B : ℝ) (n : ℕ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ θ ^ 2) (hE : E ≤ B) :
    1 - (9 * θ + n * B) ≤ (1 - θ)^2 * (1 - δ) - 6 * δ / θ - n * E := by
  have h1 : 1 - 2 * θ - δ ≤ (1 - θ)^2 * (1 - δ) := by
    have hδ1 : δ ≤ 1 := by nlinarith
    nlinarith [sq_nonneg θ, mul_nonneg (sq_nonneg θ) (by linarith : (0:ℝ) ≤ 1 - δ),
      mul_nonneg hθ0.le hδ0]
  have h2 : 6 * δ / θ ≤ 6 * θ := by
    rw [div_le_iff₀ hθ0]; nlinarith
  have h3 : (n : ℝ) * E ≤ n * B := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg n)
  have h4 : δ ≤ θ := by nlinarith
  linarith

lemma logb_two_nat_le (n : ℕ) : Real.logb 2 n ≤ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc Real.logb 2 n ≤ Real.logb 2 (2 ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h) h1
      _ = n := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring

lemma natlog_le_logb (Q : ℕ) (hQ : Q ≠ 0) : (Nat.log 2 Q : ℝ) ≤ Real.logb 2 Q := by
  have h1 : (2:ℝ) ^ (Nat.log 2 Q) ≤ Q := by exact_mod_cast Nat.pow_log_le_self 2 hQ
  calc (Nat.log 2 Q : ℝ) = Real.logb 2 ((2:ℝ) ^ (Nat.log 2 Q)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    _ ≤ Real.logb 2 Q := Real.logb_le_logb_of_le (by norm_num) (by positivity) h1

lemma memory_bound (F : CodeFamily) (decode : (n : ℕ) → (F n).Words → (F n).Words) (n : ℕ)
    (hn : 1 ≤ n) (b1 : ℝ) (hb1 : 0 < b1)
    (hhi : log₂ (Fintype.card (F n).Alphabet) ≤ b1 * (n * log₂ n)) :
    ((progF F decode n).memoryBits : ℝ) ≤ (8 * (b1 + 2) + 1) * (n : ℝ) ^ 4 := by
  unfold QuantumProgram.memoryBits
  set Q := Fintype.card (F n).Alphabet with hQ
  have hQ0 : Q ≠ 0 := Fintype.card_ne_zero
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ0
  have hq : (progF F decode n).q = NQf F n := rfl
  rw [hq]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : log₂ n ≤ n := logb_two_nat_le n
  have hlogQ : log₂ Q ≤ b1 * (n:ℝ)^2 := by
    calc log₂ Q ≤ b1 * (n * log₂ n) := hhi
      _ ≤ b1 * (n * n) := by
          apply mul_le_mul_of_nonneg_left _ hb1.le
          exact mul_le_mul_of_nonneg_left hlogn (by positivity)
      _ = b1 * (n:ℝ)^2 := by ring
  have hNQ : (NQf F n : ℝ) ≤ 2 * (b1 + 2) * (n:ℝ)^4 := by
    unfold NQf
    push_cast
    have h1 : (Nat.log 2 Q : ℝ) ≤ b1 * (n:ℝ)^2 := le_trans (natlog_le_logb Q hQ0) hlogQ
    have h2 : (n:ℝ) + 1 ≤ 2 * n := by linarith
    have h3 : (Nat.log 2 Q : ℝ) + 2 ≤ (b1 + 2) * (n:ℝ)^2 := by nlinarith
    have h4 : (0:ℝ) ≤ (Nat.log 2 Q : ℝ) + 2 := by positivity
    calc (n:ℝ) * (n + 1) * ((Nat.log 2 Q : ℝ) + 2) ≤ (n:ℝ) * (2 * n) * ((b1 + 2) * (n:ℝ)^2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 h4 (by positivity)
      _ = 2 * (b1 + 2) * (n:ℝ)^4 := by ring
  have hcardO : (Fintype.card (Option (Word n (F n).Alphabet)) : ℝ) = (Q : ℝ) ^ n + 1 := by
    rw [Fintype.card_option, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hlogO : log₂ (Fintype.card (Option (Word n (F n).Alphabet))) ≤ 1 + b1 * (n:ℝ)^3 := by
    rw [hcardO]
    have hQn : (1:ℝ) ≤ (Q:ℝ)^n := one_le_pow₀ hQ1
    calc log₂ ((Q:ℝ)^n + 1) ≤ log₂ (2 * (Q:ℝ)^n) := by
          unfold log₂
          exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      _ = 1 + n * log₂ Q := by
          unfold log₂
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
            Real.logb_pow]
      _ ≤ 1 + n * (b1 * (n:ℝ)^2) := by
          have := mul_le_mul_of_nonneg_left hlogQ (Nat.cast_nonneg n)
          linarith
      _ = 1 + b1 * (n:ℝ)^3 := by ring
  have hceil : (⌈log₂ (Fintype.card (Option (Word n (F n).Alphabet)))⌉₊ : ℝ) ≤ 2 + b1 * (n:ℝ)^3 := by
    have h0 : 0 ≤ log₂ (Fintype.card (Option (Word n (F n).Alphabet))) := by
      unfold log₂
      apply Real.logb_nonneg (by norm_num)
      exact_mod_cast Fintype.card_pos
    have := Nat.ceil_lt_add_one h0
    linarith
  have hn3 : (n:ℝ)^3 ≤ (n:ℝ)^4 := by
    have : (n:ℝ)^4 = (n:ℝ)^3 * n := by ring
    rw [this]; nlinarith [pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 3]
  have hn4 : (1:ℝ) ≤ (n:ℝ)^4 := one_le_pow₀ hn1
  push_cast
  nlinarith

lemma card_large (Q n : ℕ) (a1 : ℝ) (ha1 : 0 < a1) (hn : 8 / a1 + 4 ≤ n)
    (hlo : a1 * (n * log₂ n) ≤ log₂ Q) (hQ : Q ≠ 0) : ((n:ℝ) + 1)^2 ≤ Q := by
  have hn4 : (4:ℝ) ≤ n := by have : 0 ≤ 8 / a1 := by positivity
                             linarith
  have hn0 : (0:ℝ) < n := by linarith
  have han : 8 ≤ a1 * n := by
    have : 8 / a1 ≤ n := by linarith
    rw [div_le_iff₀ ha1] at this; linarith
  have hl1 : 1 ≤ log₂ n := by
    unfold log₂
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn0, Real.rpow_one]
    linarith
  have hl2 : log₂ ((n:ℝ) + 1) ≤ 1 + log₂ n := by
    unfold log₂
    calc Real.logb 2 ((n:ℝ) + 1) ≤ Real.logb 2 (2 * n) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      _ = 1 + Real.logb 2 n := by
          rw [Real.logb_mul (by norm_num) hn0.ne', Real.logb_self_eq_one (by norm_num)]
  have hkey : log₂ (((n:ℝ) + 1)^2) ≤ log₂ Q := by
    have e : log₂ (((n:ℝ) + 1)^2) = 2 * log₂ ((n:ℝ) + 1) := by
      unfold log₂; rw [Real.logb_pow]; push_cast; ring
    rw [e]
    have : 2 * log₂ ((n:ℝ) + 1) ≤ a1 * (n * log₂ n) := by
      have h3 : a1 * (n * log₂ n) = (a1 * n) * log₂ n := by ring
      rw [h3]
      nlinarith
    linarith
  unfold log₂ at hkey
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ
  exact (Real.logb_le_logb (by norm_num) (by positivity) hQ0).mp hkey

lemma delta_bound (F : CodeFamily) (decode : (n : ℕ) → (F n).Words → (F n).Words) (n : ℕ)
    (hm : 0 < (F n).m) (a : ℝ)
    (hδ : 1 - (2 : ℝ)^(-a * n) ≤ eventMass ((F n).noiseWeight)
      (fun e => ∀ x ∈ (F n).dual, decode n (x + e) = x)) :
    ∑ e, (if GoodE (F n).code (decode n) e then 0 else noiseWW e) ≤
      (Real.exp (-(a * Real.log 2 / 2) * n)) ^ 2 := by
  have hsum := sum_noiseWW (n := n) (card_alph_ge_two (F n).q (F n).m hm)
  have hev : eventMass ((F n).noiseWeight) (fun e => ∀ x ∈ (F n).dual, decode n (x + e) = x) =
      ∑ e, (if GoodE (F n).code (decode n) e then noiseWW e else 0) := by
    unfold eventMass
    apply Finset.sum_congr rfl
    intro e _
    have hiff : (∀ x ∈ (F n).dual, decode n (x + e) = x) ↔ GoodE (F n).code (decode n) e := by
      unfold GoodE; rw [dual_eq]
    by_cases hg : GoodE (F n).code (decode n) e
    · rw [if_pos (hiff.mpr hg), if_pos hg, noiseWeight_eq]
    · rw [if_neg (fun h => hg (hiff.mp h)), if_neg hg]
  rw [hev] at hδ
  have hsplit : ∑ e, (if GoodE (F n).code (decode n) e then 0 else noiseWW e) +
      ∑ e, (if GoodE (F n).code (decode n) e then noiseWW e else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hsum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  have h2 : (2 : ℝ)^(-a * n) = (Real.exp (-(a * Real.log 2 / 2) * n)) ^ 2 := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [← h2]
  linarith

lemma eps_tendsto (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun n : ℕ => 9 * Real.exp (-(a * Real.log 2 / 2) * n) +
      n * Real.exp (1 / 8 - ((n:ℝ) + 1) / 2)) Filter.atTop (nhds 0) := by
  have hc : 0 < a * Real.log 2 / 2 := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  have h1 : Filter.Tendsto (fun n : ℕ => Real.exp (-(a * Real.log 2 / 2) * n)) Filter.atTop
      (nhds 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ => (n:ℝ) * Real.exp (1 / 8 - ((n:ℝ) + 1) / 2)) Filter.atTop
      (nhds 0) := by
    have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hdiv : Filter.Tendsto (fun n : ℕ => (n:ℝ) / 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
    have h3 := (hlim.comp hdiv).const_mul (2 * Real.exp (-3 / 8))
    rw [mul_zero] at h3
    refine h3.congr (fun n => ?_)
    simp only [Function.comp, pow_one]
    rw [show (1:ℝ) / 8 - ((n:ℝ) + 1) / 2 = -3 / 8 + -((n:ℝ) / 2) by ring, Real.exp_add]
    ring
  have := (h1.const_mul 9).add h2
  simpa using this

lemma noiseWW_nonneg {K : Type} [Field K] [Fintype K] [DecidableEq K] {n m : ℕ}
    (hQ : 2 ≤ Fintype.card (Fin m → K)) (e : Fin n → Fin m → K) : 0 ≤ noiseWW e := by
  unfold noiseWW
  apply Finset.prod_nonneg
  intro i _
  unfold noiseW
  have hQ' : (2:ℝ) ≤ (Fintype.card (Fin m → K) : ℝ) := by exact_mod_cast hQ
  split_ifs
  · norm_num
  · have : (0:ℝ) < 2 * ((Fintype.card (Fin m → K) : ℝ) - 1) := by linarith
    positivity

end final

end QUB

open RandomStreamCI.CodeIntersection

theorem solution (F : CodeFamily) (c c' : ℝ)
    (hc : 0 < c) (hcc : c < c') (hc' : c' < 1) (hF : FamilyProperties F c c') :
    QuantumEasy F := by
  obtain ⟨_, _, _, hlogA, _, ρ, ℓ, L, _, _, _, _, _, decode, a, ha, _, N0, _, hmain⟩ := hF
  obtain ⟨a1, b1, ha1, hb1, N1, hN1⟩ := hlogA
  refine ⟨QUB.progF F decode, fun n => 9 * Real.exp (-(a * Real.log 2 / 2) * n) +
      n * Real.exp (1 / 8 - ((n:ℝ) + 1) / 2), 8 * (b1 + 2) + 1, 4, fun n => by positivity,
      QUB.eps_tendsto a ha, by positivity, ?_⟩
  refine ⟨max (max N0 N1) (Nat.ceil (8 / a1) + 4), fun n hn => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : Nat.ceil (8 / a1) + 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn2' : 8 / a1 + 4 ≤ (n:ℝ) := by
    have h1 := Nat.le_ceil (8 / a1)
    have h2 : ((Nat.ceil (8 / a1) + 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
    push_cast at h2; linarith
  have hn1' : 1 ≤ n := by omega
  obtain ⟨hm, _, _, _, hδ⟩ := hmain n hn0
  obtain ⟨hlo, hhi⟩ := hN1 n hn1
  refine ⟨QUB.memory_bound F decode n hn1' b1 hb1 hhi, fun π => ?_⟩
  set θ := Real.exp (-(a * Real.log 2 / 2) * n) with hθ
  have hθ0 : 0 < θ := Real.exp_pos _
  have hθ1 : θ ≤ 1 := by
    rw [hθ, Real.exp_le_one_iff]
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have : 0 ≤ a * Real.log 2 / 2 * n := by positivity
    linarith
  have hV : ∀ x, x ∈ (F n).code ↔ x ∈ ReedSolomon.Folded.frsCode (F n).domain (F n).degree
      (F n).m (F n).multiplier := by
    intro x
    unfold CodeParameters.code
    rw [Set.mem_toFinset]
    rfl
  have hmb := QUB.main_bound (QUB.psiF F n) (F n).code (decode n) (QUB.psiF_spec F n) hm _ hV θ
    hθ0 hθ1 (QUB.iotaF F n) π
  have hδ' := QUB.delta_bound F decode n hm a hδ
  have hQ := QUB.card_large (Fintype.card (F n).Alphabet) n a1 ha1 hn2' hlo Fintype.card_ne_zero
  have hQ2 := QUB.card_alph_ge_two (F n).q (F n).m hm
  have hE : Real.exp (-((n + 1 : ℕ) : ℝ) / 2 + ((n + 1 : ℕ) : ℝ)^2 /
      (8 * Fintype.card (Fin (F n).m → FieldLabel (F n).q))) ≤
      Real.exp (1 / 8 - ((n:ℝ) + 1) / 2) := by
    apply Real.exp_le_exp.mpr
    have hpos : (0:ℝ) < Fintype.card (Fin (F n).m → FieldLabel (F n).q) := by
      exact_mod_cast Fintype.card_pos
    have h1 : ((n + 1 : ℕ) : ℝ)^2 / (8 * Fintype.card (Fin (F n).m → FieldLabel (F n).q)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      have : ((n:ℝ) + 1)^2 ≤ (Fintype.card (F n).Alphabet : ℝ) := hQ
      linarith
    push_cast at h1 ⊢
    linarith
  have hδ0 : 0 ≤ ∑ e, (if QUB.GoodE (F n).code (decode n) e then 0 else QUB.noiseWW e) :=
    Finset.sum_nonneg (fun e _ => by
      split_ifs with h
      exacts [le_refl _, QUB.noiseWW_nonneg hQ2 e])
  have hnum := QUB.numeric_final θ _ _ _ n hθ0 hθ1 hδ0 hδ' hE
  show 1 - _ ≤ (QUB.prog (QUB.iotaF F n) _ _).successAtOrder (F n).code π
  linarith
