-- Prove2me | solution 1 for SubspaceTheorem.exponential_window_linear_dependence
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-27T11:40:48.902652+00:00
-- url     : https://prove2.me/submissions/f1c62ff2-be12-473c-9cbe-ef537599b875

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

private lemma prod_rpow_eq_rpow_sum {α : Type*} [DecidableEq α]
    (s : Finset α) {B : ℝ} (hB : 0 < B) (f : α → ℝ) :
    ∏ a ∈ s, B ^ f a = B ^ ∑ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Real.rpow_add hB]

private lemma padic_norm_sum_le_sup {α : Type*} (p : ℕ) [Fact p.Prime]
    (s : Finset α) (hs : s.Nonempty) (f : α → ℚ_[p]) :
    ‖∑ a ∈ s, f a‖ ≤ s.sup' hs (fun a => ‖f a‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hne : s.Nonempty
    · have h1 : ‖f a + ∑ b ∈ s, f b‖ ≤ max ‖f a‖ ‖∑ b ∈ s, f b‖ :=
        Padic.nonarchimedean _ _
      have h2 : max ‖f a‖ ‖∑ b ∈ s, f b‖ ≤ max ‖f a‖ (s.sup' hne (fun b => ‖f b‖)) :=
        max_le_max le_rfl (ih hne)
      refine h1.trans (h2.trans (max_le ?_ ?_))
      · exact Finset.le_sup' (fun b => ‖f b‖) (Finset.mem_insert_self a s)
      · exact Finset.sup'_le _ _ fun b hb =>
          Finset.le_sup' (fun c => ‖f c‖) (Finset.mem_insert_of_mem hb)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp

private lemma int_prod_arch_padic_ge_one (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (D : ℤ) (hD : D ≠ 0) :
    (1 : ℝ) ≤ |(D : ℝ)| * ∏ p : {p : ℕ // p ∈ S},
      (haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
       ‖(D : ℚ_[p.1])‖) := by
  classical
  have hmain : ∀ m : ℕ, ∀ D : ℤ, D.natAbs = m → D ≠ 0 →
      (1 : ℝ) ≤ |(D : ℝ)| * ∏ p : {p : ℕ // p ∈ S},
        (haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
         ‖(D : ℚ_[p.1])‖) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro D hm hD0
      by_cases hdiv : ∃ p ∈ S, p ∣ D.natAbs
      · obtain ⟨p, hpS, hp_dvd⟩ := hdiv
        have hp_prime : Nat.Prime p := hS p hpS
        have hp_pos : 0 < p := hp_prime.pos
        have hp_ge2 : 2 ≤ p := hp_prime.two_le
        have hzdvd : (p : ℤ) ∣ D := Int.natCast_dvd.mpr hp_dvd
        obtain ⟨D', hDeq⟩ := hzdvd
        have hD'0 : D' ≠ 0 := fun h => hD0 (by simp [hDeq, h])
        have hnat_eq : D.natAbs = p * D'.natAbs := by
          rw [hDeq, Int.natAbs_mul, Int.natAbs_natCast]
        have hlt : D'.natAbs < m := by
          rw [← hm, hnat_eq]
          have hD'pos : 0 < D'.natAbs := Int.natAbs_pos.mpr hD'0
          nlinarith
        have hIH := ih D'.natAbs hlt D' rfl hD'0
        have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
        have harch : |(D : ℝ)| = (p : ℝ) * |(D' : ℝ)| := by
          rw [hDeq, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hp_real_pos]
        let psub : {q : ℕ // q ∈ S} := ⟨p, hpS⟩
        have hsplit : ∀ f : {q : ℕ // q ∈ S} → ℝ,
            (∏ q : {q : ℕ // q ∈ S}, f q) = f psub * ∏ q ∈ Finset.univ.erase psub, f q := by
          intro f
          exact (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ psub)).symm
        have hp_norm : (haveI : Fact p.Prime := ⟨hp_prime⟩; ‖(D : ℚ_[p])‖) =
            (p : ℝ)⁻¹ * (haveI : Fact p.Prime := ⟨hp_prime⟩; ‖(D' : ℚ_[p])‖) := by
          have : Fact p.Prime := ⟨hp_prime⟩
          rw [hDeq, Int.cast_mul, Int.cast_natCast, norm_mul, Padic.norm_p]
        have hq_norm : ∀ q ∈ Finset.univ.erase psub,
            (haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩; ‖(D : ℚ_[q.1])‖) =
              (haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩; ‖(D' : ℚ_[q.1])‖) := by
          intro q hq
          have hqne : q ≠ psub := (Finset.mem_erase.mp hq).1
          have hq_prime : Nat.Prime q.1 := hS q.1 q.2
          have : Fact q.1.Prime := ⟨hq_prime⟩
          have hcop : q.1.Coprime p := by
            rw [hq_prime.coprime_iff_not_dvd]
            intro hd
            rcases (Nat.dvd_prime hp_prime).mp hd with h1 | heq
            · exact hq_prime.ne_one h1
            · exact hqne (Subtype.ext heq)
          have hnorm_p_one : ‖(p : ℚ_[q.1])‖ = 1 :=
            Padic.norm_natCast_eq_one_iff.mpr hcop
          rw [hDeq, Int.cast_mul, Int.cast_natCast, norm_mul, hnorm_p_one, one_mul]
        have hprod_eq : (∏ q : {q : ℕ // q ∈ S},
              (haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩; ‖(D : ℚ_[q.1])‖)) =
            (p : ℝ)⁻¹ * (∏ q : {q : ℕ // q ∈ S},
              (haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩; ‖(D' : ℚ_[q.1])‖)) := by
          rw [hsplit (fun q => haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩; ‖(D : ℚ_[q.1])‖)]
          rw [hsplit (fun q => haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩; ‖(D' : ℚ_[q.1])‖)]
          have h1 : (haveI : Fact psub.1.Prime := ⟨hS psub.1 psub.2⟩; ‖(D : ℚ_[psub.1])‖) =
              (p : ℝ)⁻¹ * (haveI : Fact psub.1.Prime := ⟨hS psub.1 psub.2⟩; ‖(D' : ℚ_[psub.1])‖) := hp_norm
          have h2 : (∏ q ∈ Finset.univ.erase psub,
                (haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩; ‖(D : ℚ_[q.1])‖)) =
              ∏ q ∈ Finset.univ.erase psub,
                (haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩; ‖(D' : ℚ_[q.1])‖) :=
            Finset.prod_congr rfl hq_norm
          rw [h1, h2]
          ring
        rw [harch, hprod_eq]
        have hcancel : (p : ℝ) * |(D' : ℝ)| * ((p : ℝ)⁻¹ * ∏ q : {q : ℕ // q ∈ S},
              (haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩; ‖(D' : ℚ_[q.1])‖)) =
            |(D' : ℝ)| * ∏ q : {q : ℕ // q ∈ S},
              (haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩; ‖(D' : ℚ_[q.1])‖) := by
          have hpne : (p : ℝ) ≠ 0 := hp_real_pos.ne'
          field_simp
        rw [hcancel]
        exact hIH
      · push Not at hdiv
        have harch1 : (1 : ℝ) ≤ |(D : ℝ)| := by
          have hpos : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD0
          have hcast : ((D.natAbs : ℕ) : ℝ) = |(D : ℝ)| := by
            cases D with
            | ofNat k => simp
            | negSucc k =>
              rw [Int.natAbs_negSucc, Int.cast_negSucc, abs_of_neg (neg_lt_zero.mpr (by positivity))]
              push_cast; ring
          rw [← hcast]
          exact_mod_cast hpos
        have hpadic1 : (∏ q : {q : ℕ // q ∈ S},
            (haveI : Fact q.1.Prime := ⟨hS q.1 q.2⟩; ‖(D : ℚ_[q.1])‖)) = 1 := by
          refine Finset.prod_eq_one fun q _ => ?_
          have hq_prime : Nat.Prime q.1 := hS q.1 q.2
          have : Fact q.1.Prime := ⟨hq_prime⟩
          have hndvd : ¬ q.1 ∣ D.natAbs := hdiv q.1 q.2
          have hzdvd : ¬ ((q.1 : ℤ) ∣ D) := fun hd => hndvd (Int.natCast_dvd.mp hd)
          have hnlt : ¬ ‖(D : ℚ_[q.1])‖ < 1 := by
            rw [Padic.norm_intCast_lt_one_iff]
            exact hzdvd
          exact le_antisymm (Padic.norm_int_le_one D) (not_lt.mp hnlt)
        rw [hpadic1, mul_one]
        exact harch1
  exact hmain D.natAbs D rfl hD

private lemma rpow_window_bound {Q M : ℝ} (hQ1 : 1 ≤ Q) (hQ_pos : 0 < Q)
    (hlo : Q ≤ M) {ε : ℝ} (hε : 0 ≤ ε) (hhi : M ≤ Q ^ (1 + ε)) (e : ℝ) :
    M ^ e ≤ Q ^ (e + ε * |e|) := by
  have hM_pos : 0 < M := lt_of_lt_of_le hQ_pos hlo
  by_cases he : 0 ≤ e
  · have h1 : M ^ e ≤ (Q ^ (1 + ε)) ^ e := Real.rpow_le_rpow hM_pos.le hhi he
    have h2 : (Q ^ (1 + ε)) ^ e = Q ^ ((1 + ε) * e) := (Real.rpow_mul hQ_pos.le (1 + ε) e).symm
    have h3 : (1 + ε) * e = e + ε * |e| := by rw [abs_of_nonneg he]; ring
    rw [h2, h3] at h1
    exact h1
  · push Not at he
    have h1 : M ^ e ≤ Q ^ e := Real.rpow_le_rpow_of_nonpos hQ_pos hlo he.le
    have h2 : Q ^ e ≤ Q ^ (e + ε * |e|) := by
      apply Real.rpow_le_rpow_of_exponent_le hQ1
      have : 0 ≤ ε * |e| := mul_nonneg hε (abs_nonneg e)
      linarith
    exact h1.trans h2

-- Target: SubspaceTheorem.exponential_window_linear_dependence
theorem solution
    (n : ℕ) (hn : 1 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℝ) (e_p : ℕ → Fin n → ℝ)
    (η : ℝ) (hη : 0 < η)
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (Q : ℕ) (hQ2 : 2 ≤ Q)
    (hQ_gap : (Nat.factorial n : ℝ) < (Q : ℝ) ^ (η / 2))
    (x : Fin n → Fin n → ℤ)
    (hx_lo : ∀ k : Fin n, (Q : ℝ) ≤ ((Finset.univ.sup (fun j => (x k j).natAbs) : ℕ) : ℝ))
    (hx_hi : ∀ k : Fin n, ((Finset.univ.sup (fun j => (x k j).natAbs) : ℕ) : ℝ) ≤
      (Q : ℝ) ^ (1 + η / (2 * (1 + ((∑ i : Fin n, |e_inf i|) + ∑ p ∈ S, ∑ i : Fin n, |e_p p i|)))))
    (hx_inf : ∀ k i : Fin n, |L_inf.mulVec (fun j => (x k j : ℝ)) i| ≤
      ((Finset.univ.sup (fun j => (x k j).natAbs) : ℕ) : ℝ) ^ (e_inf i))
    (hx_p : ∀ k : Fin n, ∀ (p : ℕ) (hp : p ∈ S),
      haveI : Fact p.Prime := ⟨hS p hp⟩
      ∀ i : Fin n, ‖(L_p p).mulVec (fun j => (x k j : ℚ_[p])) i‖ ≤
        ((Finset.univ.sup (fun j => (x k j).natAbs) : ℕ) : ℝ) ^ (e_p p i)) :
    Matrix.det (fun i j : Fin n => (x j i : ℚ)) = 0 := by
  have _ := hn
  let X : Matrix (Fin n) (Fin n) ℤ := fun i j => x j i
  let D : ℤ := X.det
  have hdetQ : Matrix.det (fun i j : Fin n => (x j i : ℚ)) = (D : ℚ) := by
    change (X.map (Int.castRingHom ℚ)).det = (Int.castRingHom ℚ) X.det
    exact (RingHom.map_det (Int.castRingHom ℚ) X).symm
  rw [hdetQ]
  by_contra hD_q
  have hD : D ≠ 0 := fun h => hD_q (by simp [h])
  have hlb := int_prod_arch_padic_ge_one S hS D hD
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  let E_abs : ℝ := (∑ i : Fin n, |e_inf i|) + ∑ p ∈ S, ∑ i : Fin n, |e_p p i|
  have hE_abs_nonneg : 0 ≤ E_abs := by positivity
  let ε : ℝ := η / (2 * (1 + E_abs))
  have hε_nonneg : 0 ≤ ε := by positivity
  -- Bound |(D : ℝ)|
  have hD_inf_ub : |(D : ℝ)| ≤ (Nat.factorial n : ℝ) *
      (Q : ℝ) ^ ((∑ i : Fin n, e_inf i) + ε * ∑ i : Fin n, |e_inf i|) := by
    let XR : Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix X
    have hD_eq : (D : ℝ) = (L_inf * XR).det := by
      have h1 : (D : ℝ) = XR.det := RingHom.map_det (Int.castRingHom ℝ) X
      rw [h1, Matrix.det_mul, hL_inf_det, one_mul]
    rw [hD_eq, Matrix.det_apply]
    have hperm_bd : ∀ σ : Equiv.Perm (Fin n),
        |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (L_inf * XR) (σ i) i| ≤
          (Q : ℝ) ^ ((∑ i : Fin n, e_inf i) + ε * ∑ i : Fin n, |e_inf i|) := by
      intro σ
      have hsign : |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (L_inf * XR) (σ i) i| =
          ∏ i : Fin n, |(L_inf * XR) (σ i) i| := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simp [h, Finset.abs_prod]
        · simp [h, abs_neg, Finset.abs_prod]
      rw [hsign]
      have hentry : ∀ i : Fin n, |(L_inf * XR) (σ i) i| ≤
          (Q : ℝ) ^ (e_inf (σ i) + ε * |e_inf (σ i)|) := by
        intro i
        have hmul_entry : (L_inf * XR) (σ i) i = L_inf.mulVec (fun j => (x i j : ℝ)) (σ i) := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
          congr 1
        rw [hmul_entry]
        exact (hx_inf i (σ i)).trans (rpow_window_bound hQ1 hQ_pos (hx_lo i) hε_nonneg (hx_hi i) (e_inf (σ i)))
      calc ∏ i : Fin n, |(L_inf * XR) (σ i) i|
          ≤ ∏ i : Fin n, (Q : ℝ) ^ (e_inf (σ i) + ε * |e_inf (σ i)|) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hentry i)
        _ = (Q : ℝ) ^ (∑ i : Fin n, (e_inf (σ i) + ε * |e_inf (σ i)|)) :=
            prod_rpow_eq_rpow_sum Finset.univ hQ_pos _
        _ = (Q : ℝ) ^ ((∑ i : Fin n, e_inf i) + ε * ∑ i : Fin n, |e_inf i|) := by
            congr 1
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [Equiv.sum_comp σ e_inf, Equiv.sum_comp σ (fun i => |e_inf i|)]
    calc |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (L_inf * XR) (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin n),
            |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (L_inf * XR) (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n),
            (Q : ℝ) ^ ((∑ i : Fin n, e_inf i) + ε * ∑ i : Fin n, |e_inf i|) :=
          Finset.sum_le_sum fun σ _ => hperm_bd σ
      _ = (Nat.factorial n : ℝ) *
            (Q : ℝ) ^ ((∑ i : Fin n, e_inf i) + ε * ∑ i : Fin n, |e_inf i|) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  -- Bound ‖(D : ℚ_[p])‖ for each p ∈ S
  have hD_p_ub : ∀ p : {p : ℕ // p ∈ S},
      (haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
       ‖(D : ℚ_[p.1])‖) ≤
        (Q : ℝ) ^ ((∑ i : Fin n, e_p p.1 i) + ε * ∑ i : Fin n, |e_p p.1 i|) := by
    rintro ⟨p, hp⟩
    have : Fact p.Prime := ⟨hS p hp⟩
    let Xp : Matrix (Fin n) (Fin n) ℚ_[p] := (Int.castRingHom ℚ_[p]).mapMatrix X
    have hD_eq : (D : ℚ_[p]) = (L_p p * Xp).det := by
      have h1 : (D : ℚ_[p]) = Xp.det := RingHom.map_det (Int.castRingHom ℚ_[p]) X
      rw [h1, Matrix.det_mul, hL_p_det p hp, one_mul]
    rw [hD_eq, Matrix.det_apply]
    have hperm_bd : ∀ σ : Equiv.Perm (Fin n),
        ‖(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (L_p p * Xp) (σ i) i‖ ≤
          (Q : ℝ) ^ ((∑ i : Fin n, e_p p i) + ε * ∑ i : Fin n, |e_p p i|) := by
      intro σ
      have hsign : ‖(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (L_p p * Xp) (σ i) i‖ =
          ∏ i : Fin n, ‖(L_p p * Xp) (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simp [h, norm_prod]
        · simp [h, norm_neg, norm_prod]
      rw [hsign]
      have hentry : ∀ i : Fin n, ‖(L_p p * Xp) (σ i) i‖ ≤
          (Q : ℝ) ^ (e_p p (σ i) + ε * |e_p p (σ i)|) := by
        intro i
        have hmul_entry : (L_p p * Xp) (σ i) i = (L_p p).mulVec (fun j => (x i j : ℚ_[p])) (σ i) := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
          congr 1
        rw [hmul_entry]
        exact (hx_p i p hp (σ i)).trans (rpow_window_bound hQ1 hQ_pos (hx_lo i) hε_nonneg (hx_hi i) (e_p p (σ i)))
      calc ∏ i : Fin n, ‖(L_p p * Xp) (σ i) i‖
          ≤ ∏ i : Fin n, (Q : ℝ) ^ (e_p p (σ i) + ε * |e_p p (σ i)|) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hentry i)
        _ = (Q : ℝ) ^ (∑ i : Fin n, (e_p p (σ i) + ε * |e_p p (σ i)|)) :=
            prod_rpow_eq_rpow_sum Finset.univ hQ_pos _
        _ = (Q : ℝ) ^ ((∑ i : Fin n, e_p p i) + ε * ∑ i : Fin n, |e_p p i|) := by
            congr 1
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [Equiv.sum_comp σ (e_p p), Equiv.sum_comp σ (fun i => |e_p p i|)]
    calc ‖∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (L_p p * Xp) (σ i) i‖
        ≤ Finset.univ.sup' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) =>
            ‖(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (L_p p * Xp) (σ i) i‖) :=
          padic_norm_sum_le_sup p Finset.univ Finset.univ_nonempty _
      _ ≤ (Q : ℝ) ^ ((∑ i : Fin n, e_p p i) + ε * ∑ i : Fin n, |e_p p i|) :=
          Finset.sup'_le _ _ fun σ _ => hperm_bd σ
  -- Combine archimedean and p-adic bounds
  have hprod_p_ub : (∏ p : {p : ℕ // p ∈ S},
        (haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩; ‖(D : ℚ_[p.1])‖)) ≤
      (Q : ℝ) ^ ((∑ p ∈ S, ∑ i : Fin n, e_p p i) + ε * ∑ p ∈ S, ∑ i : Fin n, |e_p p i|) := by
    calc ∏ p : {p : ℕ // p ∈ S},
          (haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩; ‖(D : ℚ_[p.1])‖)
        ≤ ∏ p : {p : ℕ // p ∈ S},
            (Q : ℝ) ^ ((∑ i : Fin n, e_p p.1 i) + ε * ∑ i : Fin n, |e_p p.1 i|) := by
          refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ => hD_p_ub p)
          have : Fact p.1.Prime := ⟨hS p.1 p.2⟩
          exact norm_nonneg _
      _ = (Q : ℝ) ^ (∑ p : {p : ℕ // p ∈ S},
            ((∑ i : Fin n, e_p p.1 i) + ε * ∑ i : Fin n, |e_p p.1 i|)) := by
          classical
          exact prod_rpow_eq_rpow_sum Finset.univ hQ_pos _
      _ = (Q : ℝ) ^ ((∑ p ∈ S, ∑ i : Fin n, e_p p i) + ε * ∑ p ∈ S, ∑ i : Fin n, |e_p p i|) := by
          congr 1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          · exact Finset.sum_coe_sort S (fun p => ∑ i : Fin n, e_p p i)
          · congr 1
            exact Finset.sum_coe_sort S (fun p => ∑ i : Fin n, |e_p p i|)
  have hcomb : |(D : ℝ)| * (∏ p : {p : ℕ // p ∈ S},
        (haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩; ‖(D : ℚ_[p.1])‖)) ≤
      (Nat.factorial n : ℝ) * (Q : ℝ) ^ (-(η / 2)) := by
    have hmul : |(D : ℝ)| * (∏ p : {p : ℕ // p ∈ S},
          (haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩; ‖(D : ℚ_[p.1])‖)) ≤
        ((Nat.factorial n : ℝ) * (Q : ℝ) ^ ((∑ i : Fin n, e_inf i) + ε * ∑ i : Fin n, |e_inf i|)) *
          (Q : ℝ) ^ ((∑ p ∈ S, ∑ i : Fin n, e_p p i) + ε * ∑ p ∈ S, ∑ i : Fin n, |e_p p i|) := by
      refine mul_le_mul hD_inf_ub hprod_p_ub ?_ (by positivity)
      refine Finset.prod_nonneg fun p _ => ?_
      have : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      exact norm_nonneg _
    have hpow_comb : ((Nat.factorial n : ℝ) * (Q : ℝ) ^ ((∑ i : Fin n, e_inf i) + ε * ∑ i : Fin n, |e_inf i|)) *
          (Q : ℝ) ^ ((∑ p ∈ S, ∑ i : Fin n, e_p p i) + ε * ∑ p ∈ S, ∑ i : Fin n, |e_p p i|) =
        (Nat.factorial n : ℝ) * (Q : ℝ) ^
          (((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i) + ε * E_abs) := by
      rw [mul_assoc, ← Real.rpow_add hQ_pos]
      congr 2
      dsimp [E_abs]
      ring
    have hexp_le : ((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i) + ε * E_abs ≤ -(η / 2) := by
      have hεE : ε * E_abs ≤ η / 2 := by
        dsimp [ε]
        have hden : 0 < 1 + E_abs := by linarith
        calc (η / (2 * (1 + E_abs))) * E_abs
            = (η / 2) * (E_abs / (1 + E_abs)) := by field_simp
          _ ≤ (η / 2) * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [div_le_one hden]
              linarith
          _ = η / 2 := mul_one _
      linarith
    exact hmul.trans (hpow_comb ▸ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ1 hexp_le) (by positivity))
  have hlt1 : (Nat.factorial n : ℝ) * (Q : ℝ) ^ (-(η / 2)) < 1 := by
    rw [Real.rpow_neg hQ_pos.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact hQ_gap
  linarith
