-- Prove2me | solution 1 for FTQLPhases.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:11:54.610596+00:00
-- url     : https://prove2.me/submissions/d5cc12e5-33dc-4503-b4c3-9e9067b38dbf

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer

open Matrix FTQLPhases

namespace L7F

variable {d : ℕ} [NeZero d]

lemma om_prim : IsPrimitiveRoot (omega d) d := by
  unfold omega
  exact Complex.isPrimitiveRoot_exp d (NeZero.ne d)

lemma om_pow_d : omega d ^ d = 1 := om_prim.pow_eq_one

lemma om_pow_mod (n : ℕ) : omega d ^ n = omega d ^ (n % d) := by
  conv_lhs => rw [← Nat.mod_add_div n d, pow_add, pow_mul, om_pow_d, one_pow, mul_one]

lemma om_val_add (a b : ZMod d) : omega d ^ (a + b).val = omega d ^ a.val * omega d ^ b.val := by
  rw [← pow_add, om_pow_mod (a.val + b.val), ZMod.val_add]

lemma om_val_mul (a b : ZMod d) : omega d ^ (a * b).val = (omega d ^ a.val) ^ b.val := by
  rw [← pow_mul, om_pow_mod (a.val * b.val), ZMod.val_mul]

lemma om_norm (n : ℕ) : ‖omega d ^ n‖ = 1 := by
  rw [norm_pow, om_prim.norm'_eq_one (NeZero.ne d), one_pow]

lemma om_star (a : ZMod d) : star (omega d ^ a.val) = omega d ^ (-a).val := by
  have h1 : omega d ^ a.val * omega d ^ (-a).val = 1 := by
    rw [← om_val_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hn : ‖omega d ^ a.val‖ = 1 := om_norm _
  have hne : omega d ^ a.val ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hs : star (omega d ^ a.val) * omega d ^ a.val = 1 := by
    rw [RCLike.star_def, mul_comm, RCLike.mul_conj, hn]; simp
  calc star (omega d ^ a.val) = star (omega d ^ a.val) * (omega d ^ a.val * omega d ^ (-a).val) := by
        rw [h1, mul_one]
    _ = omega d ^ (-a).val := by rw [← mul_assoc, hs, one_mul]

lemma om_ne_one (a : ZMod d) (ha : a ≠ 0) : omega d ^ a.val ≠ 1 := by
  intro h
  have := om_prim.dvd_of_pow_eq_one _ h
  have hlt := ZMod.val_lt a
  have h0 : a.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  exact h0 (Nat.eq_zero_of_dvd_of_lt this hlt)

/-- Character sum over `ZMod d`. -/
lemma char_sum (c : ZMod d) : ∑ t : ZMod d, omega d ^ (c * t).val = if c = 0 then (d : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [ZMod.card]
  · rw [if_neg hc]
    set S := ∑ t : ZMod d, omega d ^ (c * t).val with hS
    have hshift : S = omega d ^ c.val * S := by
      have e := Fintype.sum_equiv (Equiv.addRight (1 : ZMod d))
        (fun t => omega d ^ (c * (t + 1)).val) (fun t => omega d ^ (c * t).val) (fun t => rfl)
      have e2 : ∑ t : ZMod d, omega d ^ (c * (t + 1)).val = omega d ^ c.val * S := by
        rw [hS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_add, mul_one, om_val_add, mul_comm]
      rw [← e2, e]
    have : (1 - omega d ^ c.val) * S = 0 := by rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h).symm (om_ne_one c hc)
    · exact h

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The character `x ↦ ∏_q ω^{c_q x_q}`. -/
noncomputable def chi (c : V → ZMod d) (x : Cfg V d) : ℂ := ∏ q, omega d ^ (c q * x q).val

def xp (w : PauliVec V d) : V → ZMod d := fun q => (w q).1
def zp (w : PauliVec V d) : V → ZMod d := fun q => (w q).2

lemma pauli_entry (w : PauliVec V d) (a x : Cfg V d) :
    pauliOp w a x = if a = x + xp w then chi (zp w) x else 0 := by
  unfold pauliOp chi xp zp
  rw [Matrix.of_apply]
  by_cases h : a = x + fun q => (w q).1
  · rw [if_pos h]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [if_pos (by rw [h]; rfl)]
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, a q ≠ x q + (w q).1 := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma trace_pauli_mul (w : PauliVec V d) (K : Op V d) :
    ((pauliOp w)ᴴ * K).trace = ∑ x, star (chi (zp w) x) * K (x + xp w) x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (x + xp w)]
  · rw [pauli_entry, if_pos rfl]
  · intro a _ ha
    rw [pauli_entry, if_neg ha, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma chi_star_mul (c c' : V → ZMod d) (x : Cfg V d) :
    star (chi c x) * chi c' x = chi (c' - c) x := by
  unfold chi
  rw [star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [om_star, ← om_val_add]
  congr 2
  simp only [Pi.sub_apply]; ring

lemma sum_chi (c : V → ZMod d) :
    ∑ x : Cfg V d, chi c x = if c = 0 then (d : ℂ) ^ Fintype.card V else 0 := by
  unfold chi
  rw [← Fintype.prod_sum (fun q (t : ZMod d) => omega d ^ (c q * t).val)]
  simp_rw [char_sum]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [if_neg hc]
    obtain ⟨q, hq⟩ : ∃ q, c q ≠ 0 := by
      by_contra h; push_neg at h; exact hc (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma pv_ext (w v : PauliVec V d) (h1 : xp w = xp v) (h2 : zp w = zp v) : w = v := by
  funext q
  exact Prod.ext (congrFun h1 q) (congrFun h2 q)

lemma trace_pauli_pauli (w v : PauliVec V d) :
    ((pauliOp w)ᴴ * pauliOp v).trace = if w = v then (d : ℂ) ^ Fintype.card V else 0 := by
  rw [trace_pauli_mul]
  simp_rw [pauli_entry]
  by_cases h1 : xp w = xp v
  · simp only [h1, if_true, chi_star_mul]
    rw [sum_chi]
    by_cases h2 : zp w = zp v
    · rw [if_pos (by rw [h2, sub_self]), if_pos (pv_ext w v h1 h2)]
    · rw [if_neg (fun h => h2 (sub_eq_zero.mp h).symm), if_neg (fun h => h2 (by rw [h]))]
  · have : ∀ x : Cfg V d, ¬ (x + xp w = x + xp v) := fun x h => h1 (add_left_cancel h)
    simp only [this, if_false, mul_zero, Finset.sum_const_zero]
    rw [if_neg (fun h => h1 (by rw [h]))]

lemma chi_comm (c x : V → ZMod d) : chi c x = chi x c := by
  unfold chi
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [mul_comm]

/-- Pauli vectors as pairs (X-part, Z-part). -/
def pvEquiv : (V → ZMod d) × (V → ZMod d) ≃ PauliVec V d where
  toFun p := fun q => (p.1 q, p.2 q)
  invFun w := (xp w, zp w)
  left_inv p := rfl
  right_inv w := rfl

lemma fourier_parseval (g : Cfg V d → ℂ) :
    ∑ c : V → ZMod d, (Complex.normSq (∑ x, star (chi c x) * g x) : ℂ) =
      (d : ℂ) ^ Fintype.card V * ∑ x, (Complex.normSq (g x) : ℂ) := by
  simp_rw [Complex.normSq_eq_conj_mul_self, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  have e : ∀ (c : V → ZMod d) (x' x : Cfg V d),
      (starRingEnd ℂ) (star (chi c x')) * (starRingEnd ℂ) (g x') * (star (chi c x) * g x) =
        (star (chi x c) * chi x' c) * ((starRingEnd ℂ) (g x') * g x) := by
    intro c x' x
    rw [show (starRingEnd ℂ) (star (chi c x')) = chi c x' by
      rw [Complex.star_def, Complex.conj_conj], chi_comm c x', chi_comm c x]
    ring
  simp_rw [e]
  have step : ∀ x' x : Cfg V d,
      ∑ c : V → ZMod d, star (chi x c) * chi x' c * ((starRingEnd ℂ) (g x') * g x) =
        (if x' - x = 0 then (d : ℂ) ^ Fintype.card V else 0) * ((starRingEnd ℂ) (g x') * g x) := by
    intro x' x
    rw [← Finset.sum_mul]
    simp_rw [chi_star_mul]
    rw [sum_chi]
  calc ∑ c : V → ZMod d, ∑ x' : Cfg V d, ∑ x : Cfg V d,
        star (chi x c) * chi x' c * ((starRingEnd ℂ) (g x') * g x)
      = ∑ x' : Cfg V d, ∑ x : Cfg V d, ∑ c : V → ZMod d,
        star (chi x c) * chi x' c * ((starRingEnd ℂ) (g x') * g x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ x' : Cfg V d, ∑ x : Cfg V d,
        (if x' - x = 0 then (d : ℂ) ^ Fintype.card V else 0) * ((starRingEnd ℂ) (g x') * g x) := by
        simp_rw [step]
    _ = ∑ x' : Cfg V d, (d : ℂ) ^ Fintype.card V * ((starRingEnd ℂ) (g x') * g x') := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single x']
        · rw [if_pos (sub_self x')]
        · intro x _ hx
          rw [if_neg (fun h => hx (sub_eq_zero.mp h).symm), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h

lemma pauli_parseval (K : Op V d) :
    ∑ w : PauliVec V d, (Complex.normSq (((pauliOp w)ᴴ * K).trace) : ℂ) =
      (d : ℂ) ^ Fintype.card V * ∑ a, ∑ x, (Complex.normSq (K a x) : ℂ) := by
  rw [← Fintype.sum_equiv pvEquiv (fun p => (Complex.normSq (((pauliOp (pvEquiv p))ᴴ * K).trace) : ℂ))
    _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ w1 : V → ZMod d,
      ∑ w2 : V → ZMod d, (Complex.normSq (((pauliOp (pvEquiv (w1, w2)))ᴴ * K).trace) : ℂ) =
        (d : ℂ) ^ Fintype.card V * ∑ x, (Complex.normSq (K (x + w1) x) : ℂ) := by
    intro w1
    simp_rw [trace_pauli_mul]
    exact fourier_parseval (fun x => K (x + w1) x)
  simp_rw [h1]
  rw [← Finset.mul_sum]
  congr 1
  calc ∑ w1 : V → ZMod d, ∑ x : Cfg V d, (Complex.normSq (K (x + w1) x) : ℂ)
      = ∑ x : Cfg V d, ∑ w1 : V → ZMod d, (Complex.normSq (K (x + w1) x) : ℂ) := Finset.sum_comm
    _ = ∑ x : Cfg V d, ∑ a : Cfg V d, (Complex.normSq (K a x) : ℂ) :=
        Finset.sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
    _ = ∑ a : Cfg V d, ∑ x : Cfg V d, (Complex.normSq (K a x) : ℂ) := Finset.sum_comm

lemma frob (K : Op V d) : ∑ a, ∑ x, (Complex.normSq (K a x) : ℂ) = (Kᴴ * K).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]

lemma card_cfg : (Fintype.card (Cfg V d) : ℂ) = (d : ℂ) ^ Fintype.card V := by
  rw [Fintype.card_fun, ZMod.card]; push_cast; rfl

lemma tp_total {κ : Type} [Fintype κ] (Kf : κ → Op V d) (h : ∑ j, (Kf j)ᴴ * Kf j = 1) :
    ∑ w : PauliVec V d, ∑ j, (Complex.normSq (((pauliOp w)ᴴ * Kf j).trace) : ℂ) =
      (d : ℂ) ^ Fintype.card V * (d : ℂ) ^ Fintype.card V := by
  rw [Finset.sum_comm]
  simp_rw [pauli_parseval, frob]
  rw [← Finset.mul_sum, ← Matrix.trace_sum, h, Matrix.trace_one, card_cfg]

/-- Diagonal Choi-matrix (χ-matrix) functional. -/
noncomputable def Lf (Φ : SupOp (Cfg V d) (Cfg V d)) (w : PauliVec V d) : ℂ :=
  ∑ x, ∑ y, ∑ a, ∑ b, star (pauliOp w a x) * Φ (Matrix.single x y 1) a b * pauliOp w b y

lemma conj_single (K : Op V d) (x y a b : Cfg V d) :
    (K * (Matrix.single x y (1 : ℂ) : Op V d) * Kᴴ) a b = K a x * star (K b y) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro e _ he; simp [Ne.symm he]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [Finset.sum_eq_zero, zero_mul]
    intro e _
    simp [Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Lf_conj (K : Op V d) (w : PauliVec V d) :
    Lf (fun X => K * X * Kᴴ) w = (Complex.normSq (((pauliOp w)ᴴ * K).trace) : ℂ) := by
  unfold Lf
  simp_rw [conj_single]
  have hT : ((pauliOp w)ᴴ * K).trace = ∑ x, ∑ a, star (pauliOp w a x) * K a x := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hTc : (starRingEnd ℂ) (((pauliOp w)ᴴ * K).trace) =
      ∑ y, ∑ b, star (K b y) * pauliOp w b y := by
    rw [hT, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
  rw [Complex.normSq_eq_conj_mul_self, mul_comm, hTc, hT, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma sum5_comm {α β γ δ τ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype τ]
    (f : α → β → γ → δ → τ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ e, ∑ t, f a b c e t = ∑ t, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e t := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, ∑ t, f a b c e t = ∑ a, ∑ b, ∑ c, ∑ t, ∑ e, f a b c e t :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ t, ∑ c, ∑ e, f a b c e t :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ t, ∑ b, ∑ c, ∑ e, f a b c e t :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ t, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e t := Finset.sum_comm

lemma Lf_wsum {τ : Type} [Fintype τ] (c : τ → ℂ) (U : τ → Op V d) (w : PauliVec V d) :
    Lf (fun X => ∑ t, c t • (U t * X * (U t)ᴴ)) w =
      ∑ t, c t * (Complex.normSq (((pauliOp w)ᴴ * U t).trace) : ℂ) := by
  have : Lf (fun X => ∑ t, c t • (U t * X * (U t)ᴴ)) w =
      ∑ t, c t * Lf (fun X => U t * X * (U t)ᴴ) w := by
    unfold Lf
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [sum5_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [this]
  simp_rw [Lf_conj]

lemma chi_add_single (c : V → ZMod d) (x : Cfg V d) (q : V) :
    chi c (x + Pi.single q 1) = chi c x * omega d ^ (c q).val := by
  unfold chi
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
    ← Finset.mul_prod_erase Finset.univ (fun q' => omega d ^ (c q' * x q').val) (Finset.mem_univ q)]
  have hrest : ∏ q' ∈ Finset.univ.erase q,
      omega d ^ (c q' * (x + (Pi.single q 1 : Cfg V d)) q').val =
      ∏ q' ∈ Finset.univ.erase q, omega d ^ (c q' * x q').val := by
    refine Finset.prod_congr rfl fun q' hq' => ?_
    have hne : q' ≠ q := Finset.ne_of_mem_erase hq'
    simp [Pi.single_apply, hne]
  rw [hrest]
  simp only [Pi.add_apply, Pi.single_eq_same, mul_add, mul_one, om_val_add]
  ring

lemma trace_vanish (K : Op V d) (B : Finset V) (hK : OpSuppIn K B) (w : PauliVec V d) (q : V)
    (hqB : q ∉ B) (hwq : w q ≠ 0) : ((pauliOp w)ᴴ * K).trace = 0 := by
  rw [trace_pauli_mul]
  by_cases hA : ∃ q', q' ∉ B ∧ xp w q' ≠ 0
  · refine Finset.sum_eq_zero fun x _ => ?_
    obtain ⟨q', hq'B, hq'⟩ := hA
    rw [hK.1 _ _ ⟨q', hq'B, by simp [hq']⟩, mul_zero]
  · push_neg at hA
    have hx0 : (w q).1 = 0 := hA q hqB
    have hz0 : (w q).2 ≠ 0 := by
      intro h; apply hwq; exact Prod.ext hx0 h
    set e : Cfg V d := Pi.single q 1 with he
    set S := ∑ x, star (chi (zp w) x) * K (x + xp w) x with hS
    have hshift : S = star (omega d ^ (w q).2.val) * S := by
      have h1 := Fintype.sum_equiv (Equiv.addRight e)
        (fun x => star (chi (zp w) (x + e)) * K (x + e + xp w) (x + e))
        (fun x => star (chi (zp w) x) * K (x + xp w) x) (fun x => rfl)
      have e2 : ∑ x, star (chi (zp w) (x + e)) * K (x + e + xp w) (x + e) =
          star (omega d ^ (w q).2.val) * S := by
        rw [hS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hKe : K (x + e + xp w) (x + e) = K (x + xp w) x := by
          refine hK.2 _ _ _ _ ?_ ?_ ?_
          · intro q' hq'
            have hne : q' ≠ q := fun h => hqB (h ▸ hq')
            simp [he, Pi.single_apply, hne]
          · intro q' hq'
            simp [hA q' hq']
          · intro q' hq'
            simp [hA q' hq']
        rw [hKe, chi_add_single, star_mul]
        unfold zp
        ring
      rw [← e2, h1]
    have hne1 : star (omega d ^ (w q).2.val) ≠ 1 := by
      rw [om_star]; exact om_ne_one _ (neg_ne_zero.mpr hz0)
    have : (1 - star (omega d ^ (w q).2.val)) * S = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h).symm hne1
    · exact h

lemma normSq_om (n : ℕ) : Complex.normSq (omega d ^ n) = 1 := by
  rw [Complex.normSq_eq_norm_sq, om_norm, one_pow]

lemma normSq_trace_U (w v : PauliVec V d) (k : ZMod d) :
    Complex.normSq (((pauliOp w)ᴴ * (omega d ^ k.val • pauliOp v)).trace) =
      if w = v then ((d : ℝ) ^ Fintype.card V) ^ 2 else 0 := by
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.normSq_mul, normSq_om, one_mul,
    trace_pauli_pauli]
  split_ifs
  · rw [map_pow, Complex.normSq_natCast]; ring
  · simp

lemma Lf_eq_of {Φ Ψ : SupOp (Cfg V d) (Cfg V d)} (h : ∀ X, Φ X = Ψ X) (w : PauliVec V d) :
    Lf Φ w = Lf Ψ w := by
  rw [show Φ = Ψ from funext h]

lemma Lf_chan (Dc : KDecomp V d) (α : Dc.ι) (w : PauliVec V d) :
    Lf (Dc.chan α) w = ∑ j, (Complex.normSq (((pauliOp w)ᴴ * Dc.K α j).trace) : ℂ) := by
  have : Dc.chan α = fun X => ∑ j, (1 : ℂ) • (Dc.K α j * X * (Dc.K α j)ᴴ) := by
    funext X; unfold KDecomp.chan; simp
  rw [this, Lf_wsum]
  simp

lemma Lf_apply (Dc : KDecomp V d) (w : PauliVec V d) :
    Lf Dc.apply w = ∑ α, (Dc.pr α : ℂ) * Lf (Dc.chan α) w := by
  have : Dc.apply = fun X => ∑ p : (Σ α, Dc.κ α), (Dc.pr p.1 : ℂ) •
      (Dc.K p.1 p.2 * X * (Dc.K p.1 p.2)ᴴ) := by
    funext X
    unfold KDecomp.apply KDecomp.chan
    rw [Fintype.sum_sigma]
    simp_rw [Finset.smul_sum]
  rw [this, Lf_wsum]
  simp_rw [Lf_chan, Finset.mul_sum]
  rw [Fintype.sum_sigma]

lemma Lf_qchannel (N' : WildeQIT.QChannel (Cfg V d) (Cfg V d)) (w : PauliVec V d) :
    Lf N'.apply w = ∑ i, (Complex.normSq (((pauliOp w)ᴴ * N'.K i).trace) : ℂ) := by
  have : N'.apply = fun X => ∑ i, (1 : ℂ) • (N'.K i * X * (N'.K i)ᴴ) := by
    funext X; unfold WildeQIT.QChannel.apply; simp
  rw [this, Lf_wsum]
  simp

lemma ell_vanish (Dc : KDecomp V d) (α : Dc.ι) (A : Finset V)
    (hA : ¬ A ⊆ chanSupp (Dc.chan α)) (w : PauliVec V d) (hw : A ⊆ pvSupp w) :
    ∑ j, Complex.normSq (((pauliOp w)ᴴ * Dc.K α j).trace) = 0 := by
  classical
  obtain ⟨q, hqA, hq⟩ := Finset.not_subset.mp hA
  have hq' : ∃ B : Finset V, ChannelSuppIn (Dc.chan α) B ∧ q ∉ B := by
    unfold chanSupp at hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hq
    obtain ⟨B, hB, hqB⟩ := hq
    exact ⟨B, hB, hqB⟩
  obtain ⟨B, ⟨N', hN'eq, hN'supp⟩, hqB⟩ := hq'
  have hwq : w q ≠ 0 := by
    have := hw hqA
    unfold pvSupp at this
    simpa using this
  have h1 : Lf (Dc.chan α) w = Lf N'.apply w := Lf_eq_of (fun X => (hN'eq X).symm) w
  rw [Lf_chan, Lf_qchannel] at h1
  have h2 : ∑ i, (Complex.normSq (((pauliOp w)ᴴ * N'.K i).trace) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [trace_vanish (N'.K i) B (hN'supp i) w q hqB hwq]
    simp
  rw [h2] at h1
  exact_mod_cast h1

end L7F

open L7F in
theorem solution {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ι : Type} [Fintype ι] (pr : ι → ℝ) (P : ι → ZMod d × PauliVec V d)
    (hpr : ∀ i, 0 ≤ pr i) (hsum : ∑ i, pr i = 1) (N : SupOp (Cfg V d) (Cfg V d))
    (hN : ∀ X, N X = ∑ i, (pr i : ℂ) •
      ((omega d ^ (P i).1.val • pauliOp (P i).2) * X * (omega d ^ (P i).1.val • pauliOp (P i).2)ᴴ))
    (Dc : KDecomp V d) (hD : Dc.Represents N) :
    ∀ A : Finset V, (∑ i, if A ⊆ pvSupp (P i).2 then pr i else 0) ≤
      ∑ α, if A ⊆ chanSupp (Dc.chan α) then Dc.pr α else 0 := by
  classical
  intro A
  set D2 : ℝ := ((d : ℝ) ^ Fintype.card V) ^ 2 with hD2
  have hD2pos : 0 < D2 := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  set ℓ : Dc.ι → PauliVec V d → ℝ := fun α w =>
    ∑ j, Complex.normSq (((pauliOp w)ᴴ * Dc.K α j).trace) with hℓ
  have hℓ0 : ∀ α w, 0 ≤ ℓ α w := fun α w => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  -- the key identity
  have KI : ∀ w : PauliVec V d,
      (∑ i, pr i * (if w = (P i).2 then D2 else 0)) = ∑ α, Dc.pr α * ℓ α w := by
    intro w
    have ha : Lf N w = ∑ i, (pr i : ℂ) * ((if w = (P i).2 then D2 else 0 : ℝ) : ℂ) := by
      rw [Lf_eq_of hN w, Lf_wsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [normSq_trace_U]
    have hb : Lf N w = ∑ α, (Dc.pr α : ℂ) * (ℓ α w : ℂ) := by
      rw [Lf_eq_of (fun X => (hD.2 X).symm) w, Lf_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Lf_chan, hℓ]
      push_cast
      rfl
    have := ha.symm.trans hb
    exact_mod_cast this
  -- rewrite the left side
  have hL : D2 * (∑ i, if A ⊆ pvSupp (P i).2 then pr i else 0) =
      ∑ w : PauliVec V d, if A ⊆ pvSupp w then ∑ i, pr i * (if w = (P i).2 then D2 else 0) else 0 := by
    have e1 : ∀ w : PauliVec V d, (if A ⊆ pvSupp w then ∑ i, pr i * (if w = (P i).2 then D2 else 0)
        else 0) = ∑ i, (if A ⊆ pvSupp w then pr i * (if w = (P i).2 then D2 else 0) else 0) := by
      intro w
      split_ifs <;> simp
    simp_rw [e1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (P i).2]
    · rw [if_pos (rfl : (P i).2 = (P i).2)]
      split_ifs <;> ring
    · intro w _ hw
      split_ifs <;> simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- per-channel bound
  have hα : ∀ α, (∑ w : PauliVec V d, if A ⊆ pvSupp w then ℓ α w else 0) ≤
      D2 * (if A ⊆ chanSupp (Dc.chan α) then 1 else 0) := by
    intro α
    by_cases h : A ⊆ chanSupp (Dc.chan α)
    · rw [if_pos h, mul_one]
      have htot : ∑ w : PauliVec V d, ℓ α w = D2 := by
        have := tp_total (Dc.K α) (hD.1.2.2 α)
        have h' : ((∑ w : PauliVec V d, ℓ α w : ℝ) : ℂ) = ((D2 : ℝ) : ℂ) := by
          rw [hD2]
          simp only [hℓ]
          push_cast
          rw [this]
          ring
        exact_mod_cast h'
      rw [← htot]
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs
      · exact le_rfl
      · exact hℓ0 α w
    · rw [if_neg h, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun w _ => ?_)
      split_ifs with hw
      · exact ell_vanish Dc α A h w hw
      · rfl
  -- combine
  have hmain : D2 * (∑ i, if A ⊆ pvSupp (P i).2 then pr i else 0) ≤
      D2 * (∑ α, if A ⊆ chanSupp (Dc.chan α) then Dc.pr α else 0) := by
    rw [hL]
    simp_rw [KI]
    calc (∑ w : PauliVec V d, if A ⊆ pvSupp w then ∑ α, Dc.pr α * ℓ α w else 0)
        = ∑ w : PauliVec V d, ∑ α, (if A ⊆ pvSupp w then Dc.pr α * ℓ α w else 0) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs <;> simp
      _ = ∑ α, ∑ w : PauliVec V d, (if A ⊆ pvSupp w then Dc.pr α * ℓ α w else 0) :=
          Finset.sum_comm
      _ = ∑ α, Dc.pr α * (∑ w : PauliVec V d, if A ⊆ pvSupp w then ℓ α w else 0) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ α, Dc.pr α * (D2 * (if A ⊆ chanSupp (Dc.chan α) then 1 else 0)) :=
          Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hα α) (hD.1.1 α)
      _ = D2 * (∑ α, if A ⊆ chanSupp (Dc.chan α) then Dc.pr α else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          split_ifs <;> ring
  exact le_of_mul_le_mul_left hmain hD2pos
