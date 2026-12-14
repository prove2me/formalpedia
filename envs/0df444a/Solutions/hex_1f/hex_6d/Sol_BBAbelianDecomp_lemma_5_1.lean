-- Prove2me | solution 1 for BBAbelianDecomp.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:55:06.090667+00:00
-- url     : https://prove2.me/submissions/c037c642-f43d-4e29-beb9-adcba2e166b4

import Mathlib
import Definitions.hex_b5.hex_f7.Def_BBAbelianDecomp_Basic

open BBAbelianDecomp

set_option linter.unusedSectionVars false

namespace P2M_1f6d7978

open Finset

section Infra

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def push {α : Type*} [Fintype α] (f : α → G) : G → ℝ :=
  fun g => (∑ a, if f a = g then (1:ℝ) else 0) / (Fintype.card α : ℝ)

noncomputable def conv (μ ν : G → ℝ) : G → ℝ := fun g => ∑ h, μ h * ν (g - h)

lemma push_nonneg {α : Type*} [Fintype α] (f : α → G) (g : G) : 0 ≤ push f g := by
  unfold push
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg; intro a _; split_ifs <;> norm_num

lemma push_sum {α : Type*} [Fintype α] [Nonempty α] (f : α → G) : ∑ g, push f g = 1 := by
  unfold push
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have : (Fintype.card α : ℝ) ≠ 0 := by
    have : 0 < Fintype.card α := Fintype.card_pos
    positivity
  field_simp

lemma push_equiv {α β : Type*} [Fintype α] [Fintype β] (e : β ≃ α) (f : α → G) :
    push (f ∘ e) = push f := by
  funext g
  unfold push
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun b => rfl)

lemma push_prod {α β : Type*} [Fintype α] [Fintype β] (f1 : α → G) (f2 : β → G) :
    push (fun p : α × β => f1 p.1 + f2 p.2) = conv (push f1) (push f2) := by
  funext g
  unfold push conv
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  have hh : ∀ h, (∑ a, if f1 a = h then (1:ℝ) else 0) / (Fintype.card α : ℝ) *
      ((∑ b, if f2 b = g - h then (1:ℝ) else 0) / (Fintype.card β : ℝ)) =
      (∑ a, ∑ b, if f1 a = h then (if f2 b = g - h then (1:ℝ) else 0) else 0) /
        ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
    intro h
    rw [div_mul_div_comm, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> simp
  simp_rw [hh]
  rw [← Finset.sum_div]
  push_cast
  congr 1
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  by_cases h1 : f1 a + f2 b = g
  · have h2 : f2 b = g - f1 a := by rw [← h1]; abel
    simp [h2]
  · have h2 : ¬ f2 b = g - f1 a := by
      intro h2; apply h1; rw [h2]; abel
    simp [h1, h2]

lemma tv_triangle (μ ν ρ : G → ℝ) : tv μ ρ ≤ tv μ ν + tv ν ρ := by
  unfold tv
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro x _
  exact abs_sub_le _ _ _

lemma conv_comm (μ ν : G → ℝ) : conv μ ν = conv ν μ := by
  funext g
  unfold conv
  exact Fintype.sum_equiv (Equiv.subLeft g) _ _ (fun h => by simp [mul_comm])

lemma tv_conv_right (μ ν w : G → ℝ) (hw0 : ∀ g, 0 ≤ w g) (hw1 : ∑ g, w g = 1) :
    tv (conv μ w) (conv ν w) ≤ tv μ ν := by
  unfold tv conv
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∑ g, |∑ h, μ h * w (g - h) - ∑ h, ν h * w (g - h)|
      = ∑ g, |∑ h, (μ h - ν h) * w (g - h)| := by
        apply Finset.sum_congr rfl; intro g _
        rw [← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl; intro h _; ring
    _ ≤ ∑ g, ∑ h, |μ h - ν h| * w (g - h) := by
        apply Finset.sum_le_sum; intro g _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro h _
        rw [abs_mul, abs_of_nonneg (hw0 _)]
    _ = ∑ h, |μ h - ν h| * ∑ g, w (g - h) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h _; rw [Finset.mul_sum]
    _ = ∑ h, |μ h - ν h| := by
        apply Finset.sum_congr rfl; intro h _
        rw [show ∑ g, w (g - h) = ∑ g, w g from
          Fintype.sum_equiv (Equiv.subRight h) _ _ (fun _ => rfl), hw1, mul_one]

lemma tv_conv (μ1 μ2 ν1 ν2 : G → ℝ) (hμ2 : ∀ g, 0 ≤ μ2 g) (hμ2s : ∑ g, μ2 g = 1)
    (hν1 : ∀ g, 0 ≤ ν1 g) (hν1s : ∑ g, ν1 g = 1) :
    tv (conv μ1 μ2) (conv ν1 ν2) ≤ tv μ1 ν1 + tv μ2 ν2 := by
  calc tv (conv μ1 μ2) (conv ν1 ν2)
      ≤ tv (conv μ1 μ2) (conv ν1 μ2) + tv (conv ν1 μ2) (conv ν1 ν2) := tv_triangle _ _ _
    _ ≤ tv μ1 ν1 + tv μ2 ν2 := by
      apply add_le_add (tv_conv_right _ _ _ hμ2 hμ2s)
      rw [conv_comm ν1 μ2, conv_comm ν1 ν2]
      exact tv_conv_right _ _ _ hν1 hν1s

end Infra


section OneDim

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def cnt (g0 : G) (L : ℕ) (h : G) : ℝ :=
  ∑ a ∈ Finset.range L, if a • g0 = h then (1:ℝ) else 0

lemma cnt_nonneg (g0 : G) (L : ℕ) (h : G) : 0 ≤ cnt g0 L h := by
  unfold cnt
  apply Finset.sum_nonneg; intro a _; split_ifs <;> norm_num

lemma push_eq_cnt (g0 : G) (L : ℕ) (h : G) :
    push (fun a : Fin L => (a : ℕ) • g0) h = cnt g0 L h / L := by
  unfold push cnt
  rw [Fintype.card_fin]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun a => if a • g0 = h then (1:ℝ) else 0) L

lemma cnt_periodic (g0 : G) (h : G) (q r : ℕ) :
    cnt g0 (addOrderOf g0 * q + r) h = q * cnt g0 (addOrderOf g0) h + cnt g0 r h := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : addOrderOf g0 * (q + 1) + r = addOrderOf g0 + (addOrderOf g0 * q + r) := by ring
    rw [e]
    have hper : ∀ x : ℕ, ((addOrderOf g0 + x) • g0 = h) ↔ (x • g0 = h) := by
      intro x
      rw [add_nsmul, addOrderOf_nsmul_eq_zero, zero_add]
    have e2 : cnt g0 (addOrderOf g0 + (addOrderOf g0 * q + r)) h =
        cnt g0 (addOrderOf g0) h + cnt g0 (addOrderOf g0 * q + r) h := by
      unfold cnt
      rw [Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      simp only [hper]
    rw [e2, ih]
    push_cast
    ring

lemma cnt_sum (g0 : G) (L : ℕ) : ∑ h, cnt g0 L h = L := by
  unfold cnt
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

lemma cnt_mono (g0 : G) {r n : ℕ} (hrn : r ≤ n) (h : G) : cnt g0 r h ≤ cnt g0 n h := by
  unfold cnt
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hrn)
  intro i _ _; split_ifs <;> norm_num

lemma tv_oneDim (g0 : G) (M : ℕ) (hM : 1 ≤ M) :
    tv (push (fun a : Fin M => (a : ℕ) • g0))
      (push (fun a : Fin (Fintype.card G) => (a : ℕ) • g0)) ≤
      (Fintype.card G : ℝ) / (4 * M) := by
  have hn0 : 0 < addOrderOf g0 := addOrderOf_pos g0
  have hnN : addOrderOf g0 ∣ Fintype.card G := addOrderOf_dvd_card
  have hnleN : addOrderOf g0 ≤ Fintype.card G := addOrderOf_le_card_univ
  have hNpos : 0 < Fintype.card G := Fintype.card_pos
  have hMqr : addOrderOf g0 * (M / addOrderOf g0) + M % addOrderOf g0 = M :=
    Nat.div_add_mod M (addOrderOf g0)
  have hrn : M % addOrderOf g0 < addOrderOf g0 := Nat.mod_lt M hn0
  have hcM : ∀ h, cnt g0 M h = ((M / addOrderOf g0 : ℕ) : ℝ) * cnt g0 (addOrderOf g0) h +
      cnt g0 (M % addOrderOf g0) h := by
    intro h
    conv_lhs => rw [← hMqr]
    exact cnt_periodic g0 h _ _
  obtain ⟨k, hk⟩ := hnN
  have hcN : ∀ h, cnt g0 (Fintype.card G) h = (k : ℝ) * cnt g0 (addOrderOf g0) h := by
    intro h
    have := cnt_periodic g0 h k 0
    rw [add_zero] at this
    rw [hk, this]
    simp [cnt]
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hk; omega
    · exact h0
  generalize M / addOrderOf g0 = q at hMqr hcM
  generalize M % addOrderOf g0 = r at hMqr hcM hrn
  generalize addOrderOf g0 = n at hMqr hcM hrn hk hcN hn0 hnleN
  generalize Fintype.card G = N at hk hcN hnleN hNpos ⊢
  have hMR : (M:ℝ) = n * q + r := by exact_mod_cast hMqr.symm
  have hNR : (N:ℝ) = n * k := by exact_mod_cast hk
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hkR : (0:ℝ) < k := by exact_mod_cast hkpos
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have hrnR : (r:ℝ) < n := by exact_mod_cast hrn
  have hr0 : (0:ℝ) ≤ r := by positivity
  have hpt : ∀ h, |push (fun a : Fin M => (a : ℕ) • g0) h - push (fun a : Fin N => (a : ℕ) • g0) h|
      ≤ (((n:ℝ) - r) * cnt g0 r h + (r:ℝ) * (cnt g0 n h - cnt g0 r h)) / ((n:ℝ) * M) := by
    intro h
    rw [push_eq_cnt, push_eq_cnt, hcM h, hcN h]
    have e : ((q:ℝ) * cnt g0 n h + cnt g0 r h) / (M:ℝ) - (k:ℝ) * cnt g0 n h / (N:ℝ) =
        (((n:ℝ) - r) * cnt g0 r h - (r:ℝ) * (cnt g0 n h - cnt g0 r h)) / ((n:ℝ) * M) := by
      rw [hNR]
      field_simp
      rw [hMR]
      ring
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < n * M by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : 0 ≤ ((n:ℝ) - r) * cnt g0 r h := mul_nonneg (by linarith) (cnt_nonneg _ _ _)
    have h2 : 0 ≤ (r:ℝ) * (cnt g0 n h - cnt g0 r h) :=
      mul_nonneg hr0 (by linarith [cnt_mono g0 hrn.le h])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : ∑ h, (((n:ℝ) - r) * cnt g0 r h + (r:ℝ) * (cnt g0 n h - cnt g0 r h)) / ((n:ℝ) * M)
      = 2 * (r:ℝ) * (n - r) / ((n:ℝ) * M) := by
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      cnt_sum, cnt_sum]
    ring
  unfold tv
  calc (1 / 2 : ℝ) * ∑ h, |push (fun a : Fin M => (a : ℕ) • g0) h -
        push (fun a : Fin N => (a : ℕ) • g0) h|
      ≤ (1 / 2 : ℝ) * (2 * (r:ℝ) * (n - r) / ((n:ℝ) * M)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← hsum]
        exact Finset.sum_le_sum (fun h _ => hpt h)
    _ ≤ (N : ℝ) / (4 * M) := by
        have hnN' : (n:ℝ) ≤ N := by exact_mod_cast hnleN
        rw [show (1 / 2 : ℝ) * (2 * (r:ℝ) * (n - r) / ((n:ℝ) * M)) =
          (r:ℝ) * (n - r) / ((n:ℝ) * M) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : 4 * ((r:ℝ) * (n - r)) ≤ (n:ℝ) * n := by nlinarith [sq_nonneg ((n:ℝ) - 2 * r)]
        have : (n:ℝ) * n ≤ n * N := mul_le_mul_of_nonneg_left hnN' hnR.le
        nlinarith

end OneDim

section Main

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def law {t : ℕ} (L : ℕ) (ψ : (Fin t → ℤ) →+ G) : G → ℝ :=
  push (fun x : Fin t → Fin L => ψ (fun i => ((x i : ℕ) : ℤ)))

def consZero (t : ℕ) : (Fin t → ℤ) →+ (Fin (t+1) → ℤ) where
  toFun y := Fin.cons 0 y
  map_zero' := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_add' y z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma law_nonneg {t : ℕ} (L : ℕ) (ψ : (Fin t → ℤ) →+ G) (g : G) : 0 ≤ law L ψ g :=
  push_nonneg _ g

lemma law_sum {t : ℕ} (L : ℕ) (hL : 1 ≤ L) (ψ : (Fin t → ℤ) →+ G) : ∑ g, law L ψ g = 1 := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  exact push_sum _

lemma law_decomp {t : ℕ} (L : ℕ) (ψ : (Fin (t+1) → ℤ) →+ G) :
    law L ψ = conv (push (fun a : Fin L => (a : ℕ) • ψ (Pi.single 0 1)))
      (law L (ψ.comp (consZero t))) := by
  unfold law
  rw [← push_prod, ← push_equiv (Fin.consEquiv (fun _ => Fin L))]
  congr 1
  funext p
  simp only [Function.comp]
  have : (fun i => (((Fin.consEquiv (fun _ => Fin L) p i : Fin L) : ℕ) : ℤ)) =
      ((p.1 : ℕ) : ℤ) • (Pi.single 0 1 : Fin (t+1) → ℤ) +
        consZero t (fun i => ((p.2 i : ℕ) : ℤ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [consZero, Fin.consEquiv]
    · simp [consZero, Fin.consEquiv]
  rw [this, map_add, map_zsmul, AddMonoidHom.comp_apply]
  simp

lemma psi_decomp {t : ℕ} (ψ : (Fin (t+1) → ℤ) →+ G) (z : Fin (t+1) → ℤ) :
    ψ z = (z 0) • ψ (Pi.single 0 1) + (ψ.comp (consZero t)) (Fin.tail z) := by
  have : z = (z 0) • (Pi.single 0 1 : Fin (t+1) → ℤ) + consZero t (Fin.tail z) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [consZero]
    · simp [consZero, Fin.tail]
  conv_lhs => rw [this]
  rw [map_add, map_zsmul, AddMonoidHom.comp_apply]

lemma conv_inv_right (μ ν : G → ℝ) (x : G) (hν : ∀ h, ν (h + x) = ν h) (g : G) :
    conv μ ν (g + x) = conv μ ν g := by
  unfold conv
  apply Finset.sum_congr rfl; intro h _
  rw [show g + x - h = (g - h) + x by abel, hν]

lemma conv_inv_left (μ ν : G → ℝ) (x : G) (hμ : ∀ h, μ (h + x) = μ h) (g : G) :
    conv μ ν (g + x) = conv μ ν g := by
  rw [conv_comm]; exact conv_inv_right ν μ x hμ g

lemma inv_zsmul (μ : G → ℝ) (x : G) (hμ : ∀ h, μ (h + x) = μ h) (k : ℤ) (h : G) :
    μ (h + k • x) = μ h := by
  induction k using Int.induction_on generalizing h with
  | zero => simp
  | succ k ih => rw [add_zsmul, one_zsmul, ← add_assoc, hμ, ih]
  | pred k ih =>
    have e : h + (-(k:ℤ) - 1) • x + x = h + (-(k:ℤ)) • x := by rw [sub_zsmul, one_zsmul]; abel
    rw [← hμ (h + (-(k:ℤ) - 1) • x), e, ih]

lemma pushN_inv (g0 : G) (h : G) :
    push (fun a : Fin (Fintype.card G) => (a : ℕ) • g0) (h + g0) =
      push (fun a : Fin (Fintype.card G) => (a : ℕ) • g0) h := by
  rw [push_eq_cnt, push_eq_cnt]
  congr 1
  unfold cnt
  set F : ℕ → ℝ := fun a => if a • g0 = h + g0 then 1 else 0 with hF
  have h1 : ∑ a ∈ range (Fintype.card G), (if a • g0 = h then (1:ℝ) else 0) =
      ∑ a ∈ range (Fintype.card G), F (a + 1) := by
    apply Finset.sum_congr rfl; intro a _
    simp only [hF, succ_nsmul, add_left_inj]
  have h2 : ∑ a ∈ range (Fintype.card G), F (a + 1) = ∑ a ∈ range (Fintype.card G), F a := by
    have e1 := Finset.sum_range_succ' F (Fintype.card G)
    have e2 := Finset.sum_range_succ F (Fintype.card G)
    have e3 : F (Fintype.card G) = F 0 := by simp only [hF, card_nsmul_eq_zero, zero_nsmul]
    linarith
  rw [h1, h2]

lemma law_inv {t : ℕ} (ψ : (Fin t → ℤ) →+ G) (z : Fin t → ℤ) (h : G) :
    law (Fintype.card G) ψ (h + ψ z) = law (Fintype.card G) ψ h := by
  induction t generalizing h with
  | zero =>
    have : z = 0 := Subsingleton.elim _ _
    rw [this, map_zero, add_zero]
  | succ t ih =>
    rw [law_decomp, psi_decomp ψ z, ← add_assoc]
    rw [conv_inv_right _ _ _ (fun h' => ih (ψ.comp (consZero t)) (Fin.tail z) h')]
    exact conv_inv_left _ _ _ (fun h' => inv_zsmul _ _ (fun h'' => pushN_inv _ h'') (z 0) h') h

lemma law_unif {t : ℕ} (φ : (Fin t → ℤ) →+ G) (hφ : Function.Surjective φ) :
    law (Fintype.card G) φ = unif G := by
  have hconst : ∀ g, law (Fintype.card G) φ g = law (Fintype.card G) φ 0 := by
    intro g
    obtain ⟨z, rfl⟩ := hφ g
    have := law_inv φ z 0
    rw [zero_add] at this
    exact this
  have hsum : ∑ g, law (Fintype.card G) φ g = 1 := law_sum _ Fintype.card_pos φ
  rw [Finset.sum_congr rfl (fun g _ => hconst g), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  funext g
  rw [hconst g]
  unfold unif
  have : (Fintype.card G : ℝ) ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos
    positivity
  field_simp
  linarith

lemma law_zero (L : ℕ) (ψ : (Fin 0 → ℤ) →+ G) (g : G) :
    law L ψ g = if (0 : G) = g then 1 else 0 := by
  unfold law push
  have hx : ∀ x : Fin 0 → Fin L, (fun i => ((x i : ℕ) : ℤ)) = 0 :=
    fun x => funext (fun i => Fin.elim0 i)
  simp only [hx, map_zero]
  simp

lemma law_tv {t : ℕ} (ψ : (Fin t → ℤ) →+ G) (M : ℕ) (hM : 1 ≤ M) :
    tv (law M ψ) (law (Fintype.card G) ψ) ≤ (t : ℝ) * (Fintype.card G : ℝ) / (4 * M) := by
  induction t with
  | zero =>
    have : law M ψ = law (Fintype.card G) ψ := by
      funext g
      rw [law_zero, law_zero]
    rw [this]
    unfold tv
    simp
  | succ t ih =>
    rw [law_decomp M ψ, law_decomp (Fintype.card G) ψ]
    have : Nonempty (Fin (Fintype.card G)) := ⟨⟨0, Fintype.card_pos⟩⟩
    refine (tv_conv _ _ _ _ (law_nonneg _ _) (law_sum _ hM _) (push_nonneg _)
      (push_sum _)).trans ?_
    have h1 := tv_oneDim (ψ (Pi.single 0 1)) M hM
    have h2 := ih (ψ.comp (consZero t))
    push_cast
    have : ((t:ℝ) + 1) * (Fintype.card G : ℝ) / (4 * M) =
        (Fintype.card G : ℝ) / (4 * M) + (t : ℝ) * (Fintype.card G : ℝ) / (4 * M) := by ring
    rw [this]
    exact add_le_add h1 h2

end Main

end P2M_1f6d7978

open Classical in
theorem solution (G : Type*) [AddCommGroup G] [Fintype G] (t : ℕ) (φ : (Fin t → ℤ) →+ G)
    (hφ : Function.Surjective φ) (M : ℕ) (hM : 1 ≤ M) :
    tv (fun g : G => ((Finset.univ.filter fun x : Fin t → Fin M =>
          φ (fun i => ((x i : ℕ) : ℤ)) = g).card : ℝ) / (M : ℝ) ^ t) (unif G) ≤
      (t : ℝ) * (Fintype.card G : ℝ) / (4 * (M : ℝ)) := by
  have h1 : (fun g : G => ((Finset.univ.filter fun x : Fin t → Fin M =>
          φ (fun i => ((x i : ℕ) : ℤ)) = g).card : ℝ) / (M : ℝ) ^ t) = P2M_1f6d7978.law M φ := by
    funext g
    unfold P2M_1f6d7978.law P2M_1f6d7978.push
    rw [Finset.sum_boole]
    simp
  rw [h1, ← P2M_1f6d7978.law_unif φ hφ]
  exact P2M_1f6d7978.law_tv φ M hM
