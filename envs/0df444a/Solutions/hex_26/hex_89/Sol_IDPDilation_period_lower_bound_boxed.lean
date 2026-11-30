-- Prove2me | solution 1 for IDPDilation.period_lower_bound_boxed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:12:56.767144+00:00
-- url     : https://prove2.me/submissions/5b66ffc5-7f2c-45b0-8f44-e1fc112bee40

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation.P23Box

open FourBlockIP.FPT

section
variable {Γ : ℕ} (f : SepConvexExt Γ) (Lr : ℝ) (hL1 : 1 ≤ Lr) (u : Fin Γ → ℝ)
  (hf : ∀ (j : Fin Γ) (x : ℝ), f.coord j x =
      if 0 ≤ x ∧ x ≤ u j then ((Lr ^ (Γ - 1 - j.val) * x : ℝ) : EReal) else ⊤)
include hL1 hf

theorem coord_nonneg (j : Fin Γ) (x : ℝ) : 0 ≤ f.coord j x := by
  rw [hf]
  split_ifs with h
  · have : (0 : ℝ) ≤ Lr ^ (Γ - 1 - j.val) * x :=
      mul_nonneg (pow_nonneg (by linarith) _) h.1
    exact_mod_cast this
  · exact le_top

theorem term_le_eval (x : Fin Γ → ℝ) (j : Fin Γ) : f.coord j (x j) ≤ f.eval x := by
  unfold SepConvexExt.eval
  exact Finset.single_le_sum (f := fun k => f.coord k (x k))
    (fun k _ => coord_nonneg f Lr hL1 u hf k (x k)) (Finset.mem_univ j)

theorem eval_single (hu0 : ∀ j, 0 ≤ u j) (j0 : Fin Γ) (M : ℕ) (hMu : (M : ℝ) ≤ u j0) :
    f.eval (castVec (Pi.single j0 (M : ℤ))) = ((Lr ^ (Γ - 1 - j0.val) * M : ℝ) : EReal) := by
  classical
  unfold SepConvexExt.eval
  rw [Finset.sum_eq_single j0]
  · rw [hf]; simp [castVec, hMu]
  · intro b _ hb
    rw [hf]; simp [castVec, Pi.single_apply, hb, hu0 b]
  · simp

theorem eval_zero (hu0 : ∀ j, 0 ≤ u j) : f.eval (castVec (fun _ : Fin Γ => (0 : ℤ))) = 0 := by
  unfold SepConvexExt.eval
  apply Finset.sum_eq_zero
  intro j _
  rw [hf]; simp [castVec, hu0 j]

end

theorem valueFn_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f : SepConvexExt n) (r : Fin m → ℤ)
    (M : ℕ) (z : Fin m → ℤ) (x : Fin n → ℤ)
    (hx : (fun i => ∑ j, A i j * x j) = r + M • z) :
    valueFn A f r M z ≤ f.eval (castVec x) :=
  sInf_le ⟨x, hx, rfl⟩

theorem dvd_of_lt {Γ : ℕ} (f : SepConvexExt Γ) (Lr : ℝ) (hL1 : 1 ≤ Lr) (u : Fin Γ → ℝ)
    (hf : ∀ (j : Fin Γ) (x : ℝ), f.coord j x =
      if 0 ≤ x ∧ x ≤ u j then ((Lr ^ (Γ - 1 - j.val) * x : ℝ) : EReal) else ⊤)
    (M : ℕ) (hlt : (M : ℝ) < Lr) (hMu : ∀ j, (M : ℝ) ≤ u j)
    (hconv : ∀ Lline : AffineSubspace ℝ (Fin 2 → ℝ), Module.finrank ℝ Lline.direction = 1 →
      ConvexExtensibleOnExt
        (valueFn (Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) f 0 M)
        {z | castVec z ∈ Lline})
    (j0 : Fin Γ) : (j0.val + 1) ∣ M := by
  classical
  have hu0 : ∀ j, 0 ≤ u j := fun j => le_trans (Nat.cast_nonneg M) (hMu j)
  by_contra hnd
  set A : Matrix (Fin 2) (Fin Γ) ℤ :=
    Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1) with hA
  set i : ℕ := j0.val + 1 with hi
  have hi1 : (1 : ℝ) ≤ i := by simp [hi]
  have hipos : (0 : ℝ) < i := by linarith
  set c : ℝ := Lr ^ (Γ - 1 - j0.val) with hc
  have hcpos : 0 < c := pow_pos (by linarith) _
  set p1 : Fin 2 → ℤ := fun a => (i : ℤ) ^ a.val with hp1
  set p2 : Fin 2 → ℤ := fun a => (i : ℤ) ^ (a.val + 1) with hp2
  set v : Fin 2 → ℝ := castVec p1 with hv
  have hv0 : v ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [hv, castVec, hp1] at this
  set Lline : AffineSubspace ℝ (Fin 2 → ℝ) := (Submodule.span ℝ {v}).toAffineSubspace with hLl
  have hdir : Module.finrank ℝ Lline.direction = 1 := by
    rw [hLl, Submodule.toAffineSubspace_direction]; exact finrank_span_singleton hv0
  obtain ⟨F, hFc, hFeq⟩ := hconv Lline hdir
  have hm0 : castVec (fun _ : Fin 2 => (0 : ℤ)) ∈ Lline := by
    rw [hLl, Submodule.mem_toAffineSubspace]
    have : castVec (fun _ : Fin 2 => (0 : ℤ)) = 0 := by funext a; simp [castVec]
    rw [this]; exact Submodule.zero_mem _
  have hm1 : castVec p1 ∈ Lline := by
    rw [hLl, Submodule.mem_toAffineSubspace]; exact Submodule.mem_span_singleton_self v
  have hm2 : castVec p2 ∈ Lline := by
    rw [hLl, Submodule.mem_toAffineSubspace]
    have : castVec p2 = (i : ℝ) • v := by
      funext a; simp [castVec, hp2, hv, hp1, pow_succ]; ring
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  -- upper bounds
  have h0 : F (castVec (fun _ : Fin 2 => (0 : ℤ))) ≤ ((0 : ℝ) : EReal) := by
    rw [hFeq _ hm0]
    refine le_trans (P23Box.valueFn_le A f 0 M _ (fun _ => (0 : ℤ)) ?_) ?_
    · funext a; simp
    · rw [eval_zero f Lr hL1 u hf hu0]; simp
  have h2 : F (castVec p2) ≤ ((c * M : ℝ) : EReal) := by
    rw [hFeq _ hm2]
    refine le_trans (P23Box.valueFn_le A f 0 M _ (Pi.single j0 (M : ℤ)) ?_) ?_
    · funext a
      simp only [hA, Matrix.of_apply, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply,
        nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, hp2, hi]
      push_cast; ring
    · rw [eval_single f Lr hL1 u hf hu0 j0 M (hMu j0)]
  have hcomb := hFc (show (castVec (fun _ : Fin 2 => (0 : ℤ)), (0 : ℝ)) ∈
      {q : (Fin 2 → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} from h0)
    (show (castVec p2, c * M) ∈ {q : (Fin 2 → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} from h2)
    (a := 1 - 1 / (i : ℝ)) (b := 1 / (i : ℝ))
    (by rw [sub_nonneg]; exact (div_le_one hipos).mpr hi1) (by positivity) (by ring)
  have key : (1 - 1 / (i : ℝ)) • (castVec (fun _ : Fin 2 => (0 : ℤ)), (0 : ℝ)) +
      (1 / (i : ℝ)) • (castVec p2, c * M) = (castVec p1, c * M / i) := by
    ext a
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp [castVec, hp1, hp2, pow_succ]
      field_simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp; ring
  rw [key] at hcomb
  have hup : valueFn A f 0 M p1 ≤ ((c * M / i : ℝ) : EReal) := by
    rw [← hFeq _ hm1]; exact hcomb
  -- lower bound
  have hlow : ((Lr * c : ℝ) : EReal) ≤ valueFn A f 0 M p1 := by
    apply le_sInf
    rintro w ⟨x, hx, rfl⟩
    by_cases hneg : ∃ j, x j < 0
    · obtain ⟨j, hj⟩ := hneg
      have := term_le_eval f Lr hL1 u hf (castVec x) j
      have hneg' : ¬ (0 ≤ (castVec x j) ∧ castVec x j ≤ u j) := by
        intro h
        have h1 : (0:ℝ) ≤ (x j : ℝ) := h.1
        have : (0:ℤ) ≤ x j := by exact_mod_cast h1
        omega
      rw [hf, if_neg hneg'] at this
      exact le_top.trans this
    push Not at hneg
    by_cases hsmall : ∃ j : Fin Γ, j.val < j0.val ∧ 0 < x j
    · obtain ⟨j, hj, hxj⟩ := hsmall
      have := term_le_eval f Lr hL1 u hf (castVec x) j
      by_cases hxu : (x j : ℝ) ≤ u j
      swap
      · rw [hf, if_neg (by simp only [castVec]; exact fun h => hxu h.2)] at this
        exact le_top.trans this
      rw [hf, if_pos (by simp only [castVec]; exact ⟨by exact_mod_cast (hneg j), hxu⟩)] at this
      refine le_trans ?_ this
      apply EReal.coe_le_coe_iff.mpr
      have he : Γ - 1 - j.val = (Γ - 1 - j0.val) + (j0.val - j.val) := by
        have := j0.isLt; omega
      rw [he, pow_add]
      have hx1 : (1 : ℝ) ≤ (x j : ℝ) := by
        exact_mod_cast hxj
      have hLp : Lr ≤ Lr ^ (j0.val - j.val) := by
        calc Lr = Lr ^ 1 := (pow_one Lr).symm
          _ ≤ Lr ^ (j0.val - j.val) := pow_le_pow_right₀ hL1 (by omega)
      try simp only [castVec]
      have hcx : 0 ≤ c := hcpos.le
      calc Lr * c = c * Lr := by ring
        _ ≤ c * Lr ^ (j0.val - j.val) := mul_le_mul_of_nonneg_left hLp hcx
        _ ≤ c * Lr ^ (j0.val - j.val) * (x j : ℝ) := by
            have : 0 ≤ c * Lr ^ (j0.val - j.val) := mul_nonneg hcx (pow_nonneg (by linarith) _)
            nlinarith
    push Not at hsmall
    exfalso
    apply hnd
    have hz : ∀ j : Fin Γ, j.val < j0.val → x j = 0 := fun j hj =>
      le_antisymm (hsmall j hj) (hneg j)
    have e1 := congrFun hx 0
    have e2 := congrFun hx 1
    simp only [hA, Matrix.of_apply, Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, hp1] at e1 e2
    simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, pow_zero, mul_one] at e1 e2
    set t : Fin Γ → ℤ := fun j => ((j.val + 1 : ℕ) : ℤ) * (((j.val + 1 : ℕ) : ℤ) - i) * x j
      with ht
    have hsum : ∑ j, t j = 0 := by
      have : ∑ j, t j = ∑ j, ((j.val + 1 : ℕ) : ℤ) ^ (1 + 1) * x j -
          (i : ℤ) * ∑ j, ((j.val + 1 : ℕ) : ℤ) * x j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; simp only [ht]; ring
      rw [this, e1, e2]; ring
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ t j := by
      intro j _
      simp only [ht]
      rcases lt_trichotomy j.val j0.val with h | h | h
      · rw [hz j h]; simp
      · have : ((j.val + 1 : ℕ) : ℤ) - i = 0 := by simp [hi, h]
        rw [this]; simp
      · have h1 : (0 : ℤ) ≤ ((j.val + 1 : ℕ) : ℤ) * (((j.val + 1 : ℕ) : ℤ) - i) := by
          apply mul_nonneg (by positivity)
          simp only [hi]; push_cast; omega
        exact mul_nonneg h1 (hneg j)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
    have hzero : ∀ j : Fin Γ, j ≠ j0 → x j = 0 := by
      intro j hj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
      · exact hz j h
      · have := hall j (Finset.mem_univ j)
        simp only [ht] at this
        have hne : ((j.val + 1 : ℕ) : ℤ) * (((j.val + 1 : ℕ) : ℤ) - i) ≠ 0 := by
          apply mul_ne_zero (by positivity)
          simp only [hi]; push_cast; omega
        exact (mul_eq_zero.mp this).resolve_left hne
    rw [Finset.sum_eq_single j0 (fun j _ hj => by rw [hzero j hj, mul_zero])
      (by simp)] at e1
    have : (M : ℤ) = (i : ℤ) * x j0 := by rw [← e1]
    exact Int.natCast_dvd_natCast.mp ⟨_, this⟩
  have := hlow.trans hup
  rw [EReal.coe_le_coe_iff] at this
  have h3 : c * M / i ≤ c * M := div_le_self (by positivity) hi1
  nlinarith

theorem main (Γ : ℕ) (u : Fin Γ → ℝ) (f : SepConvexExt Γ)
    (hf : ∀ (j : Fin Γ) (x : ℝ), f.coord j x =
      if 0 ≤ x ∧ x ≤ u j then (((((Finset.Icc 1 Γ).lcm id : ℕ) : ℝ) ^ (Γ - 1 - j.val) * x : ℝ) : EReal) else ⊤)
    (hu : ∀ j, (((Finset.Icc 1 Γ).lcm id : ℕ) : ℝ) ≤ u j) (M : ℕ) (hM : 1 ≤ M)
    (hconv : ∀ Lline : AffineSubspace ℝ (Fin 2 → ℝ), Module.finrank ℝ Lline.direction = 1 →
      ConvexExtensibleOnExt
        (valueFn (Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) f 0 M)
        {z | castVec z ∈ Lline}) :
    (Finset.Icc 1 Γ).lcm id ≤ M := by
  have hLne : (Finset.Icc 1 Γ).lcm id ≠ 0 := by
    rw [Ne, Finset.lcm_eq_zero_iff]; simp
  have hL1 : (1 : ℝ) ≤ (((Finset.Icc 1 Γ).lcm id : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hLne
  by_contra hlt
  push Not at hlt
  have hlt' : (M : ℝ) < (((Finset.Icc 1 Γ).lcm id : ℕ) : ℝ) := by exact_mod_cast hlt
  have hd : (Finset.Icc 1 Γ).lcm id ∣ M := by
    apply Finset.lcm_dvd
    intro k hk
    rw [Finset.mem_Icc] at hk
    have := dvd_of_lt f _ hL1 u hf M hlt' (fun j => le_trans hlt'.le (hu j)) hconv ⟨k - 1, by omega⟩
    simp only [id]
    have hk' : k - 1 + 1 = k := by omega
    rwa [hk'] at this
  exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)

end IDPDilation.P23Box

open FourBlockIP.FPT in
theorem solution (Γ : ℕ) (u : Fin Γ → ℝ) (f : SepConvexExt Γ)
    (hf : ∀ (j : Fin Γ) (x : ℝ), f.coord j x =
      if 0 ≤ x ∧ x ≤ u j then (((((Finset.Icc 1 Γ).lcm id : ℕ) : ℝ) ^ (Γ - 1 - j.val) * x : ℝ) : EReal) else ⊤)
    (hu : ∀ j, (((Finset.Icc 1 Γ).lcm id : ℕ) : ℝ) ≤ u j) (M : ℕ) (hM : 1 ≤ M)
    (hconv : ∀ Lline : AffineSubspace ℝ (Fin 2 → ℝ), Module.finrank ℝ Lline.direction = 1 →
      ConvexExtensibleOnExt
        (valueFn (Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) f 0 M)
        {z | castVec z ∈ Lline}) :
    (Finset.Icc 1 Γ).lcm id ≤ M :=
  IDPDilation.P23Box.main Γ u f hf hu M hM hconv

