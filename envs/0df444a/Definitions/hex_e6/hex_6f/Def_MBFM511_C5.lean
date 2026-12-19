-- Prove2me | Definitions.hex_e6.hex_6f.Def_MBFM511_C5
-- name    : MBFM511_C5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T05:39:17.762639+00:00
-- url     : https://prove2.me/theorems/e66f1a84-2d0e-5ddf-9d3c-0a9463570fb0
-- title:
--   Theorem 5.11 program library (C5)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 5.11 mechanism (Multidimensional Budget-Feasible Mechanism Design, Sections 5 and 8). It contains the modified XOS-Gen mechanism with an approximate $V_1$ (universal budget feasibility and the value bound), the $(2+\varepsilon)$-approximation of $V^*(A)$ for superadditive costs and monotone XOS valuations (enumeration of small sets plus a constrained-demand sweep), the high-level program realizing the mixture, and the correctness, work bounds and output law of each program stage. It builds on the Theorem 4.7 library `MBFM47_C7` and is consumed by the proof of `MultidimBFM.theorem_5_11_v3_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Neogi–Pashkovich–Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.11 and Section 8.1 (polynomial-time implementation)

import Definitions.hex_14.hex_ad.Def_MBFM511_C4

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47

theorem PTB_bQ_nat (m : ℕ) : bitSizeQ (m : ℚ) = Nat.size m + 1 := by
  simp [bitSizeQ]

theorem PTB_size_le (m : ℕ) : Nat.size m ≤ m := Nat.size_le.2 (Nat.lt_two_pow_self)

theorem PTB_bQ_nat_le (m : ℕ) : bitSizeQ (m : ℚ) ≤ m + 1 := by
  rw [PTB_bQ_nat]; have := PTB_size_le m; omega

theorem PTB_bQ0 : bitSizeQ 0 = 1 := by simp [bitSizeQ]
theorem PTB_bQ1 : bitSizeQ 1 = 2 := by simp [bitSizeQ]

theorem PTB_ixOf_nat (m : ℕ) : ixOf (m : ℚ) = some m := by
  simp [ixOf]

theorem PTB_bQ_frac (a b : ℤ) (hb : b ≠ 0) (A B : ℕ) (ha : a.natAbs < 2 ^ A)
    (hbB : b.natAbs < 2 ^ B) : bitSizeQ ((a : ℚ) / b) ≤ A + B := by
  have hq : ((a : ℚ) / b) = Rat.divInt a b := by rw [Rat.intCast_div_eq_divInt]
  unfold bitSizeQ
  rw [hq]
  have h1 : Nat.size (Rat.divInt a b).num.natAbs ≤ A := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · apply Nat.size_le.2
      exact lt_of_le_of_lt (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a hb) ha0) ha
  have h2 : Nat.size (Rat.divInt a b).den ≤ B := by
    apply Nat.size_le.2
    have hd := Rat.den_dvd a b
    have : ((Rat.divInt a b).den : ℤ).natAbs ≤ b.natAbs := Int.natAbs_le_of_dvd_ne_zero hd hb
    simp at this
    omega
  omega

theorem PTB_bQ_pos (x : ℚ) : 1 ≤ bitSizeQ x := by
  unfold bitSizeQ
  have : 1 ≤ Nat.size x.den := by
    rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]; exact x.den_nz
  omega

theorem PTB_num_lt (x : ℚ) : x.num.natAbs < 2 ^ Nat.size x.num.natAbs := Nat.lt_size_self _
theorem PTB_den_lt (x : ℚ) : x.den < 2 ^ Nat.size x.den := Nat.lt_size_self _

theorem PTB_bQ_mul (x y : ℚ) : bitSizeQ (x * y) ≤ bitSizeQ x + bitSizeQ y := by
  have e : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℤ) := by
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    rw [eq_div_iff (by positivity)]; push_cast; rw [hx, hy]; ring
  rw [e]
  have := PTB_bQ_frac (x.num * y.num) ((x.den * y.den : ℕ) : ℤ) (by positivity)
    (Nat.size x.num.natAbs + Nat.size y.num.natAbs) (Nat.size x.den + Nat.size y.den)
    (by rw [Int.natAbs_mul, pow_add]; exact Nat.mul_lt_mul'' (PTB_num_lt x) (PTB_num_lt y))
    (by rw [Int.natAbs_natCast, pow_add]; exact Nat.mul_lt_mul'' (PTB_den_lt x) (PTB_den_lt y))
  unfold bitSizeQ at this ⊢; omega

theorem PTB_bQ_neg (x : ℚ) : bitSizeQ (-x) = bitSizeQ x := by
  simp [bitSizeQ]

theorem PTB_bQ_add (x y : ℚ) : bitSizeQ (x + y) ≤ 2 * (bitSizeQ x + bitSizeQ y) + 1 := by
  have e : x + y = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℤ) := by
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    rw [eq_div_iff (by positivity)]; push_cast; rw [hx, hy]; ring
  rw [e]
  set S := bitSizeQ x + bitSizeQ y
  have hS : Nat.size x.num.natAbs + Nat.size y.den ≤ S ∧ Nat.size y.num.natAbs + Nat.size x.den ≤ S := by
    unfold S bitSizeQ; omega
  have := PTB_bQ_frac (x.num * y.den + y.num * x.den) ((x.den * y.den : ℕ) : ℤ) (by positivity)
    (S + 1) (Nat.size x.den + Nat.size y.den)
    (by
      have h1 : (x.num * y.den).natAbs < 2 ^ S := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc x.num.natAbs * y.den < 2 ^ Nat.size x.num.natAbs * 2 ^ Nat.size y.den :=
              Nat.mul_lt_mul'' (PTB_num_lt x) (PTB_den_lt y)
          _ = 2 ^ (Nat.size x.num.natAbs + Nat.size y.den) := by rw [pow_add]
          _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS.1
      have h2 : (y.num * x.den).natAbs < 2 ^ S := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc y.num.natAbs * x.den < 2 ^ Nat.size y.num.natAbs * 2 ^ Nat.size x.den :=
              Nat.mul_lt_mul'' (PTB_num_lt y) (PTB_den_lt x)
          _ = 2 ^ (Nat.size y.num.natAbs + Nat.size x.den) := by rw [pow_add]
          _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS.2
      have := Int.natAbs_add_le (x.num * y.den) (y.num * x.den)
      rw [pow_succ]; omega)
    (by rw [Int.natAbs_natCast, pow_add]; exact Nat.mul_lt_mul'' (PTB_den_lt x) (PTB_den_lt y))
  have hb : Nat.size x.den + Nat.size y.den ≤ S := by unfold S bitSizeQ; omega
  omega

theorem PTB_bQ_sub (x y : ℚ) : bitSizeQ (x - y) ≤ 2 * (bitSizeQ x + bitSizeQ y) + 1 := by
  rw [sub_eq_add_neg]; have := PTB_bQ_add x (-y); rwa [PTB_bQ_neg] at this

theorem PTB_bQ_div (x y : ℚ) : bitSizeQ (x / y) ≤ bitSizeQ x + bitSizeQ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [div_zero]; have := PTB_bQ_pos x; have : bitSizeQ 0 = 1 := by simp [bitSizeQ]
    omega
  have hyn : y.num ≠ 0 := Rat.num_ne_zero.2 hy
  have e : x / y = ((x.num * y.den : ℤ) : ℚ) / ((x.den : ℤ) * y.num : ℤ) := by
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have : (y.num : ℚ) ≠ 0 := by exact_mod_cast hyn
    have hd : ((x.den : ℤ) * y.num : ℤ) ≠ (0 : ℚ) := by push_cast; positivity
    rw [eq_div_iff hd]; push_cast; rw [hy] at this ⊢; rw [hx]
    have hyd : (y.den : ℚ) ≠ 0 := by positivity
    field_simp
  rw [e]
  have := PTB_bQ_frac (x.num * y.den) ((x.den : ℤ) * y.num) (by positivity)
    (Nat.size x.num.natAbs + Nat.size y.den) (Nat.size x.den + Nat.size y.num.natAbs)
    (by rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
        exact Nat.mul_lt_mul'' (PTB_num_lt x) (PTB_den_lt y))
    (by rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
        exact Nat.mul_lt_mul'' (PTB_den_lt x) (PTB_num_lt y))
  unfold bitSizeQ at this ⊢; omega

theorem PTB_bQ_ind (P : Prop) [Decidable P] : bitSizeQ (if P then (1 : ℚ) else 0) ≤ 2 := by
  split_ifs <;> simp [bitSizeQ]

theorem PTB_X4 (M : ℕ) : 100 * M + 1020 ≤ (M + 1000) ^ 4 := by
  have h1 : M + 1000 ≤ (M + 1000) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h2 : 1000 * (M + 1000) ≤ (M + 1000) ^ 2 := by nlinarith
  have h3 : (M + 1000) ^ 2 ≤ (M + 1000) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem PTB_cheap {M CW a b c : ℕ} (hCW : CW ≤ 100 * M + 1000) (ha : a ≤ (M + 1000) ^ 4)
    (hb : b ≤ (M + 1000) ^ 4) (hc : c ≤ (M + 1000) ^ 4) :
    2 * (CW + 20 + a + b + c) ≤ (M + 1000) ^ 5 := by
  have h4 := PTB_X4 M
  have e : (M + 1000) ^ 5 = (M + 1000) * (M + 1000) ^ 4 := by ring
  have : 1000 * (M + 1000) ^ 4 ≤ (M + 1000) * (M + 1000) ^ 4 :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem PTB_pow_mono (M : ℕ) {a b : ℕ} (h : a ≤ b) : (M + 1000) ^ a ≤ (M + 1000) ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem PTB_absorb (M : ℕ) {c : ℕ} (a : ℕ) (hc : c ≤ 1000) :
    c * (M + 1000) ^ a ≤ (M + 1000) ^ (a + 1) := by
  rw [pow_succ]
  rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

theorem PTB_absorbN (M : ℕ) {m : ℕ} (a : ℕ) (hm : m ≤ M) :
    (m + 1) * (M + 1000) ^ a ≤ (M + 1000) ^ (a + 1) := by
  rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

def PTB_Sp (L : Lay) (O : Oracle) (S : St) (h : HS) (Q : HS → Prop) : Prop :=
  ∃ h', Runs L O S h h' ∧ Q h'

section Rules
variable {L : Lay} {O : Oracle} {M : ℕ}

theorem PTB_Sp.mono {S h Q Q'} (H : PTB_Sp L O S h Q) (hQ : ∀ h', Q h' → Q' h') :
    PTB_Sp L O S h Q' := by
  obtain ⟨h', r, q⟩ := H; exact ⟨h', r, hQ _ q⟩

theorem PTB_Sp.seq {s t h Q} (H : PTB_Sp L O s h (fun h1 => PTB_Sp L O t h1 Q)) :
    PTB_Sp L O (.seq s t) h Q := by
  obtain ⟨h1, r1, h2, r2, q⟩ := H; exact ⟨h2, Runs.seq r1 r2, q⟩

theorem PTB_Sp.skip {h Q} (H : Q h) : PTB_Sp L O .skip h Q := ⟨h, Runs.skip, H⟩

theorem PTB_Sp.call {S h Q} (P : HS → Prop) (H : ∃ h', Runs L O S h h' ∧ P h')
    (K : ∀ h', P h' → Q h') : PTB_Sp L O S h Q := by
  obtain ⟨h', r, p⟩ := H; exact ⟨h', r, K _ p⟩

theorem PTB_Sp.const {x q h Q} (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32)
    (hb : bitSizeQ q ≤ (M + 1000) ^ 4)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 → Q { h with sc := P47.upd h.sc x q, w := w' }) :
    PTB_Sp L O (.const x q) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, if_true]⟩, H (h.w + (20 + bitSizeQ q)) (by
    have := PTB_cheap (a := bitSizeQ q) (b := 0) (c := 0) hCW hb (Nat.zero_le _) (Nat.zero_le _)
    omega)⟩

theorem PTB_Sp.arith {x y z h Q} (r : ℚ) (op : ℕ → ℕ → ℕ → St)
    (hop : ∀ f : ℕ, exe L O (f + 1) (op x y z) h = arith x y z r h)
    (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (b1 : bitSizeQ (h.sc y) ≤ (M + 1000) ^ 4) (b2 : bitSizeQ (h.sc z) ≤ (M + 1000) ^ 4)
    (b3 : bitSizeQ r ≤ (M + 1000) ^ 4)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 → Q { h with sc := P47.upd h.sc x r, w := w' }) :
    PTB_Sp L O (op x y z) h Q :=
  ⟨_, ⟨1, by rw [hop]; simp only [P47.arith, hx, hy, hz, and_self, if_true]⟩,
    H (h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ r)) (by
    have := PTB_cheap hCW b1 b2 b3
    omega)⟩

theorem PTB_Sp.add {x y z h Q} (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32) (hy : y < 32)
    (hz : z < 32) (b1 : bitSizeQ (h.sc y) ≤ (M + 1000) ^ 4) (b2 : bitSizeQ (h.sc z) ≤ (M + 1000) ^ 4)
    (b3 : bitSizeQ (h.sc y + h.sc z) ≤ (M + 1000) ^ 4)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 →
      Q { h with sc := P47.upd h.sc x (h.sc y + h.sc z), w := w' }) :
    PTB_Sp L O (.add x y z) h Q :=
  PTB_Sp.arith _ St.add (fun _ => rfl) hCW hx hy hz b1 b2 b3 H

theorem PTB_Sp.sub {x y z h Q} (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32) (hy : y < 32)
    (hz : z < 32) (b1 : bitSizeQ (h.sc y) ≤ (M + 1000) ^ 4) (b2 : bitSizeQ (h.sc z) ≤ (M + 1000) ^ 4)
    (b3 : bitSizeQ (h.sc y - h.sc z) ≤ (M + 1000) ^ 4)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 →
      Q { h with sc := P47.upd h.sc x (h.sc y - h.sc z), w := w' }) :
    PTB_Sp L O (.sub x y z) h Q :=
  PTB_Sp.arith _ St.sub (fun _ => rfl) hCW hx hy hz b1 b2 b3 H

theorem PTB_Sp.mul {x y z h Q} (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32) (hy : y < 32)
    (hz : z < 32) (b1 : bitSizeQ (h.sc y) ≤ (M + 1000) ^ 4) (b2 : bitSizeQ (h.sc z) ≤ (M + 1000) ^ 4)
    (b3 : bitSizeQ (h.sc y * h.sc z) ≤ (M + 1000) ^ 4)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 →
      Q { h with sc := P47.upd h.sc x (h.sc y * h.sc z), w := w' }) :
    PTB_Sp L O (.mul x y z) h Q :=
  PTB_Sp.arith _ St.mul (fun _ => rfl) hCW hx hy hz b1 b2 b3 H

theorem PTB_Sp.div {x y z h Q} (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32) (hy : y < 32)
    (hz : z < 32) (b1 : bitSizeQ (h.sc y) ≤ (M + 1000) ^ 4) (b2 : bitSizeQ (h.sc z) ≤ (M + 1000) ^ 4)
    (b3 : bitSizeQ (h.sc y / h.sc z) ≤ (M + 1000) ^ 4)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 →
      Q { h with sc := P47.upd h.sc x (h.sc y / h.sc z), w := w' }) :
    PTB_Sp L O (.div x y z) h Q :=
  PTB_Sp.arith _ St.div (fun _ => rfl) hCW hx hy hz b1 b2 b3 H

theorem PTB_Sp.ld {x o i h Q} (j : ℕ) (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32) (ho : o < 16)
    (hi : i < 32) (hj : h.sc i = (j : ℚ)) (hjN : j < L.N)
    (hb : bitSizeQ (h.ar o j) ≤ (M + 1000) ^ 4)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 → Q { h with sc := P47.upd h.sc x (h.ar o j), w := w' }) :
    PTB_Sp L O (.ld x o i) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, ho, hi, and_self, if_true, hj, PTB_ixOf_nat, hjN]⟩,
    H (h.w + (L.CW + bitSizeQ (h.ar o j))) (by
    have := PTB_cheap (a := bitSizeQ (h.ar o j)) (b := 0) (c := 0) hCW hb (Nat.zero_le _)
      (Nat.zero_le _)
    omega)⟩

theorem PTB_Sp.st {o i x h Q} (j : ℕ) (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32) (ho : o < 16)
    (hi : i < 32) (hj : h.sc i = (j : ℚ)) (hjN : j < L.N)
    (hb : bitSizeQ (h.sc x) ≤ (M + 1000) ^ 4)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 → Q { h with ar := upd2 h.ar o j (h.sc x), w := w' }) :
    PTB_Sp L O (.st o i x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, ho, hi, and_self, if_true, hj, PTB_ixOf_nat, hjN]⟩,
    H (h.w + (L.CW + bitSizeQ (h.sc x))) (by
    have := PTB_cheap (a := bitSizeQ (h.sc x)) (b := 0) (c := 0) hCW hb (Nat.zero_le _)
      (Nat.zero_le _)
    omega)⟩

theorem PTB_Sp.ite_t {x y s t h Q} (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32) (hy : y < 32)
    (b1 : bitSizeQ (h.sc x) ≤ (M + 1000) ^ 4) (b2 : bitSizeQ (h.sc y) ≤ (M + 1000) ^ 4)
    (hc : h.sc x < h.sc y)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 → PTB_Sp L O s { h with w := w' } Q) :
    PTB_Sp L O (.ite x y s t) h Q := by
  obtain ⟨h', r, q⟩ := H (testW L h x y).w (by
    have := PTB_cheap (c := 0) hCW b1 b2 (Nat.zero_le _); simp only [testW]; omega)
  exact ⟨h', Runs.ite_t hx hy hc r, q⟩

theorem PTB_Sp.ite_f {x y s t h Q} (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32) (hy : y < 32)
    (b1 : bitSizeQ (h.sc x) ≤ (M + 1000) ^ 4) (b2 : bitSizeQ (h.sc y) ≤ (M + 1000) ^ 4)
    (hc : ¬ h.sc x < h.sc y)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 → PTB_Sp L O t { h with w := w' } Q) :
    PTB_Sp L O (.ite x y s t) h Q := by
  obtain ⟨h', r, q⟩ := H (testW L h x y).w (by
    have := PTB_cheap (c := 0) hCW b1 b2 (Nat.zero_le _); simp only [testW]; omega)
  exact ⟨h', Runs.ite_f hx hy hc r, q⟩

theorem PTB_Sp.ifEq_eq {x y s t h Q} (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32) (hy : y < 32)
    (b1 : bitSizeQ (h.sc x) ≤ (M + 1000) ^ 4) (b2 : bitSizeQ (h.sc y) ≤ (M + 1000) ^ 4)
    (he : h.sc x = h.sc y)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 → PTB_Sp L O s { h with w := w' } Q) :
    PTB_Sp L O (ifEq x y s t) h Q := by
  unfold ifEq
  obtain ⟨h', r, q⟩ := H (testW L (testW L h x y) y x).w (by
    have := PTB_cheap (c := 0) hCW b1 b2 (Nat.zero_le _); simp only [testW]; omega)
  refine ⟨h', Runs.ite_f hx hy (by rw [he]; exact lt_irrefl _)
    (Runs.ite_f hy hx (by simp [testW, he]) r), q⟩

theorem PTB_Sp.ifEq_ne {x y s t h Q} (hCW : L.CW ≤ 100 * M + 1000) (hx : x < 32) (hy : y < 32)
    (b1 : bitSizeQ (h.sc x) ≤ (M + 1000) ^ 4) (b2 : bitSizeQ (h.sc y) ≤ (M + 1000) ^ 4)
    (he : h.sc x ≠ h.sc y)
    (H : ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 → PTB_Sp L O t { h with w := w' } Q) :
    PTB_Sp L O (ifEq x y s t) h Q := by
  unfold ifEq
  have hb := PTB_cheap (c := 0) hCW b1 b2 (Nat.zero_le _)
  rcases lt_or_gt_of_ne he with hl | hl
  · obtain ⟨h', r, q⟩ := H (testW L h x y).w (by simp only [testW]; omega)
    exact ⟨h', Runs.ite_t hx hy hl r, q⟩
  · obtain ⟨h', r, q⟩ := H (testW L (testW L h x y) y x).w (by simp only [testW]; omega)
    exact ⟨h', Runs.ite_f hx hy (not_lt.mpr hl.le) (Runs.ite_t hy hx (by simpa [testW] using hl) r), q⟩

theorem PTB_Sp.loopUp {i bnd body h0 Q} (N : ℕ) (hCW : L.CW ≤ 100 * M + 1000) (hNM : N ≤ M)
    (hi : i < 32) (hb : bnd < 32)
    (I : ℕ → HS → Prop) (hI0 : I 0 h0) (h0i : h0.sc i = 0) (h0b : h0.sc bnd = (N : ℚ))
    (hstep : ∀ j < N, ∀ h, I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 →
      PTB_Sp L O body { h with w := w' } (fun h1 => h1.sc i = (j : ℚ) + 1 ∧
        h1.sc bnd = (N : ℚ) ∧ I (j + 1) h1))
    (hQ : ∀ h, I N h → h.sc i = (N : ℚ) → h.sc bnd = (N : ℚ) →
      ∀ w' : ℕ, w' ≤ h.w + (M + 1000) ^ 5 → Q { h with w := w' }) :
    PTB_Sp L O (.loop i bnd body) h0 Q := by
  have hbits : ∀ j ≤ N, bitSizeQ (j : ℚ) ≤ (M + 1000) ^ 4 := by
    intro j hj; have := PTB_bQ_nat_le j; have := PTB_X4 M; omega
  have key : ∀ m j h, j + m = N → I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      PTB_Sp L O (.loop i bnd body) h Q := by
    intro m
    induction m with
    | zero =>
      intro j h hj hI hi' hb'
      simp only [Nat.add_zero] at hj; subst hj
      have hc := PTB_cheap (c := 0) hCW (hbits j le_rfl) (hbits j le_rfl) (Nat.zero_le _)
      exact ⟨_, Runs.loop_exit hi hb (by rw [hi', hb']; exact lt_irrefl _),
        hQ h hI hi' hb' (testW L h i bnd).w (by simp only [testW]; rw [hi', hb']; omega)⟩
    | succ m ih =>
      intro j h hj hI hi' hb'
      have hjN : j < N := by omega
      have hc : h.sc i < h.sc bnd := by rw [hi', hb']; exact_mod_cast hjN
      have hcc := PTB_cheap (c := 0) hCW (hbits j hjN.le) (hbits N le_rfl) (Nat.zero_le _)
      obtain ⟨h1, r1, hi1, hb1, hI1⟩ := hstep j hjN h hI hi' hb' (testW L h i bnd).w
        (by simp only [testW]; rw [hi', hb']; omega)
      obtain ⟨hf, rf, qf⟩ := ih (j + 1) h1 (by omega) hI1 (by rw [hi1]; push_cast; ring) hb1
      exact ⟨hf, Runs.loop_step hi hb hc r1 rf, qf⟩
  exact key N 0 h0 (by omega) hI0 (by simp [h0i]) h0b

end Rules

theorem PTB_Fr_refl (h : HS) (rs as : List ℕ) : Frame h h rs as :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem PTB_Fr_trans {h1 h2 h3 : HS} {rs as rs' as' : List ℕ} (H1 : Frame h1 h2 rs as)
    (H2 : Frame h2 h3 rs' as') (hr : ∀ x ∈ rs', x ∈ rs) (ha : ∀ o ∈ as', o ∈ as) :
    Frame h1 h3 rs as :=
  ⟨fun j hj => by rw [H2.1 j (fun h => hj (hr j h)), H1.1 j hj],
   fun o ho => by rw [H2.2.1 o (fun h => ho (ha o h)), H1.2.1 o ho],
   H2.2.2.1.trans H1.2.2.1, H2.2.2.2.trans H1.2.2.2⟩

theorem PTB_Fr_sc {h1 h2 : HS} {rs as : List ℕ} (H : Frame h1 h2 rs as) (x : ℕ) (hx : x ∈ rs)
    (q : ℚ) (w' : ℕ) : Frame h1 { h2 with sc := P47.upd h2.sc x q, w := w' } rs as :=
  ⟨fun j hj => by
    have : j ≠ x := fun e => hj (e ▸ hx)
    simp only [P47.upd, this, if_false]; exact H.1 j hj, H.2.1, H.2.2.1, H.2.2.2⟩

theorem PTB_Fr_w {h1 h2 : HS} {rs as : List ℕ} (H : Frame h1 h2 rs as) (w' : ℕ) :
    Frame h1 { h2 with w := w' } rs as := H

theorem PTB_Fr_ar {h1 h2 : HS} {rs as : List ℕ} (H : Frame h1 h2 rs as) (o : ℕ) (ho : o ∈ as)
    (j : ℕ) (q : ℚ) (w' : ℕ) : Frame h1 { h2 with ar := upd2 h2.ar o j q, w := w' } rs as :=
  ⟨H.1, fun o' ho' => by
    have : o' ≠ o := fun e => ho' (e ▸ ho)
    funext i; simp only [upd2, this, false_and, if_false]; exact congrFun (H.2.1 o' ho') i,
   H.2.2.1, H.2.2.2⟩

theorem PTB_Fs {h1 h2 : HS} {rs as : List ℕ} {x : ℕ} {q : ℚ} {w' : ℕ} (hx : x ∈ rs)
    (H : Frame h1 h2 rs as) : Frame h1 { h2 with sc := P47.upd h2.sc x q, w := w' } rs as :=
  PTB_Fr_sc H x hx q w'

theorem PTB_Fa {h1 h2 : HS} {rs as : List ℕ} {o j : ℕ} {q : ℚ} {w' : ℕ} (ho : o ∈ as)
    (H : Frame h1 h2 rs as) : Frame h1 { h2 with ar := upd2 h2.ar o j q, w := w' } rs as :=
  PTB_Fr_ar H o ho j q w'

theorem PTB_Fw {h1 h2 : HS} {rs as : List ℕ} {w' : ℕ}
    (H : Frame h1 h2 rs as) : Frame h1 { h2 with w := w' } rs as := H

theorem PTB_absorbN' (M : ℕ) {m : ℕ} (c a : ℕ) (hm : m ≤ M) :
    m * (c * (M + 1000) ^ a) ≤ c * (M + 1000) ^ (a + 1) := by
  have := PTB_absorbN M (m := m) a hm
  have e : m * (c * (M + 1000) ^ a) = c * (m * (M + 1000) ^ a) := by ring
  rw [e]; apply Nat.mul_le_mul_left
  calc m * (M + 1000) ^ a ≤ (m + 1) * (M + 1000) ^ a := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := this

theorem PTB_Fr_sc_eq {h1 h2 : HS} {rs as : List ℕ} (H : Frame h1 h2 rs as) {x : ℕ} (hx : x ∉ rs) :
    h2.sc x = h1.sc x := H.1 x hx

theorem PTB_Fr_ar_eq {h1 h2 : HS} {rs as : List ℕ} (H : Frame h1 h2 rs as) {o : ℕ} (ho : o ∉ as) :
    h2.ar o = h1.ar o := H.2.1 o ho

theorem PTB_Ctx_of {L : Lay} {n : ℕ} {h g : HS} {rs as : List ℕ} (hc : Ctx L n h)
    (H : Frame h g rs as) (h0 : rN ∉ rs) (h1 : rONE ∉ rs) (h2 : rZERO ∉ rs) : Ctx L n g :=
  ⟨by rw [H.1 _ h0]; exact hc.hn, by rw [H.1 _ h1]; exact hc.h1, by rw [H.1 _ h2]; exact hc.h0,
   hc.hN⟩

theorem PTB_Own_of {n k : ℕ} {owner : Fin n → Fin k} {h g : HS} {rs as : List ℕ}
    (hown : OwnArr h owner) (H : Frame h g rs as) (ho : aOWN ∉ as) : OwnArr g owner :=
  fun e => by rw [H.2.1 _ ho]; exact hown e

theorem PTB_memG {n k : ℕ} (owner : Fin n → Fin k) (i : Fin k) (e : Fin n) :
    e ∈ G owner i ↔ owner e = i := by simp [G]

theorem PTB_own_eq {k : ℕ} (a b : Fin k) : (((a : ℕ) : ℚ) = ((b : ℕ) : ℚ)) ↔ a = b := by
  rw [Nat.cast_inj, Fin.val_inj]

theorem PTB_bQ_small (M : ℕ) {q : ℚ} {c : ℕ} (h : bitSizeQ q ≤ c) (hc : c ≤ M + 1000) :
    bitSizeQ q ≤ (M + 1000) ^ 4 := by
  have := PTB_X4 M; omega

theorem PTB_setG (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (i : Fin k) (hi : h.sc qT3 = ((i : ℕ) : ℚ))
    (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (hib : bitSizeQ (((i : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O setG h h' ∧ SetArr h' bU (G owner i) ∧ Frame h h' [rE, rT1, rT2] [bU] ∧
      h'.w ≤ h.w + (M + 1000) ^ 7 := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  show PTB_Sp L O setG h _
  unfold setG forUp
  apply PTB_Sp.seq
  apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega)
  intro w0 hw0
  apply PTB_Sp.loopUp n hCW hM (by decide) (by decide)
    (fun m g => Frame h g [rE, rT1, rT2] [bU] ∧
      (∀ e : Fin n, (e : ℕ) < m → g.ar bU e = if e ∈ G owner i then 1 else 0) ∧
      g.w ≤ h.w + (M + 1000) ^ 5 + m * (8 * (M + 1000) ^ 5))
    ⟨PTB_Fr_sc (PTB_Fr_refl h _ _) rE (by decide) 0 w0, fun e he => absurd he (by omega),
      by simp only; omega⟩ (by simp [P47.upd]) (by simp [P47.upd]; exact hc.hn)
  · intro j hj g ⟨fr, hset, hw⟩ hgj hgn w1 hw1
    have g1 : g.sc rONE = 1 := by rw [fr.1 _ (by decide)]; exact hc.h1
    have g3 : g.sc qT3 = ((i : ℕ) : ℚ) := by rw [fr.1 _ (by decide)]; exact hi
    have gown : g.ar aOWN j = ((owner ⟨j, hj⟩ : ℕ) : ℚ) := by
      rw [fr.2.1 _ (by decide)]; exact hown ⟨j, hj⟩
    have bj : bitSizeQ ((j : ℚ)) ≤ M + 1 := by have := PTB_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := PTB_bQ_nat_le (j + 1); push_cast at this; omega
    apply PTB_Sp.seq
    simp only [seqs]
    apply PTB_Sp.seq
    apply PTB_Sp.ld j hCW (by decide) (by decide) (by decide) (by simpa using hgj) (by omega)
      (by simp only; rw [gown]; exact PTB_bQ_small M (hownb _) (by omega))
    intro w2 hw2
    apply PTB_Sp.seq
    apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega)
    intro w3 hw3
    apply PTB_Sp.seq
    by_cases hoi : owner ⟨j, hj⟩ = i
    · apply PTB_Sp.ifEq_eq hCW (by decide) (by decide)
        (by simp [P47.upd]; rw [gown]; exact PTB_bQ_small M (hownb _) (by omega))
        (by simp [P47.upd]; rw [g3]; exact PTB_bQ_small M hib (by omega))
        (by simp [P47.upd]; rw [gown, g3, hoi])
      intro w4 hw4
      apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ1]; omega)
      intro w5 hw5
      apply PTB_Sp.st j hCW (by decide) (by decide) (by decide) (by simp [P47.upd, hgj]) (by omega)
        (by simp [P47.upd, PTB_bQ1]; omega)
      intro w6 hw6
      apply PTB_Sp.add hCW (by decide) (by decide) (by decide)
        (by simp [P47.upd, hgj]; omega) (by simp [P47.upd, g1, PTB_bQ1]; omega)
        (by simp [P47.upd, hgj, g1]; omega)
      intro w7 hw7
      refine ⟨by simp [P47.upd, hgj, g1], by simp [P47.upd, hgn], ?_, ?_, ?_⟩
      · repeat (first | exact fr | apply PTB_Fs (by decide) | apply PTB_Fa (by decide) | apply PTB_Fw)
      · intro e he
        simp only [upd2, P47.upd]
        by_cases hej : (e : ℕ) = j
        · have : e = ⟨j, hj⟩ := Fin.ext hej
          subst this
          simp [PTB_memG, hoi]
        · simp only [hej, and_false, if_false]
          exact hset e (by omega)
      · simp only at *
        have e1 : (j + 1) * (8 * (M + 1000) ^ 5) = j * (8 * (M + 1000) ^ 5) + 8 * (M + 1000) ^ 5 := by
          ring
        omega
    · apply PTB_Sp.ifEq_ne hCW (by decide) (by decide)
        (by simp [P47.upd]; rw [gown]; exact PTB_bQ_small M (hownb _) (by omega))
        (by simp [P47.upd]; rw [g3]; exact PTB_bQ_small M hib (by omega))
        (by simp [P47.upd]; rw [gown, g3, PTB_own_eq]; exact hoi)
      intro w4 hw4
      apply PTB_Sp.skip
      apply PTB_Sp.st j hCW (by decide) (by decide) (by decide) (by simp [P47.upd, hgj]) (by omega)
        (by simp [P47.upd, PTB_bQ0]; omega)
      intro w6 hw6
      apply PTB_Sp.add hCW (by decide) (by decide) (by decide)
        (by simp [P47.upd, hgj]; omega) (by simp [P47.upd, g1, PTB_bQ1]; omega)
        (by simp [P47.upd, hgj, g1]; omega)
      intro w7 hw7
      refine ⟨by simp [P47.upd, hgj, g1], by simp [P47.upd, hgn], ?_, ?_, ?_⟩
      · repeat (first | exact fr | apply PTB_Fs (by decide) | apply PTB_Fa (by decide) | apply PTB_Fw)
      · intro e he
        simp only [upd2, P47.upd]
        by_cases hej : (e : ℕ) = j
        · have : e = ⟨j, hj⟩ := Fin.ext hej
          subst this
          simp [PTB_memG, hoi]
        · simp only [hej, and_false, if_false]
          exact hset e (by omega)
      · simp only at *
        have e1 : (j + 1) * (8 * (M + 1000) ^ 5) = j * (8 * (M + 1000) ^ 5) + 8 * (M + 1000) ^ 5 := by
          ring
        omega
  · intro g ⟨fr, hset, hw⟩ hgn _ w' hw'
    refine ⟨fun e => hset e e.2, fr, ?_⟩
    simp only
    have : n * (8 * (M + 1000) ^ 5) ≤ 8 * (M + 1000) ^ 6 := PTB_absorbN' M 8 5 hM
    have h56 : (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := PTB_pow_mono M (by norm_num)
    have h6 : 10 * (M + 1000) ^ 6 ≤ (M + 1000) ^ 7 := PTB_absorb M (c := 10) 6 (by norm_num)
    omega

theorem PTB_encSet_getD {n : ℕ} (S : Finset (Fin n)) (m : ℕ) (hm : m < n) :
    (encSet S).getD m 0 = if (⟨m, hm⟩ : Fin n) ∈ S then 1 else 0 := by
  unfold encSet
  rw [List.getD_eq_getElem _ _ (by simpa using hm)]
  simp

theorem PTB_ansCD {n : ℕ} (O : Oracle) (κ V : ℚ) (A D : Finset (Fin n))
    (hD : O (3 :: κ :: V :: encSet A) = encSet D) : ansCD O κ V A = D := by
  ext e
  simp only [ansCD, mem_filter, mem_univ, true_and, hD]
  rw [PTB_encSet_getD D e e.2]
  by_cases h : e ∈ D <;> simp [h]

theorem PTB_valQ {n : ℕ} {O : Oracle} (S : Finset (Fin n)) {r : ℚ}
    (hr : O (1 :: encSet S) = [r]) : valQ O S = r := by
  simp [valQ, hr]

theorem PTB_Fr_wk {h g : HS} {rs as rs' as' : List ℕ} (H : Frame h g rs as)
    (hr : ∀ x ∈ rs, x ∈ rs') (ha : ∀ o ∈ as, o ∈ as') : Frame h g rs' as' :=
  PTB_Fr_trans (PTB_Fr_refl h rs' as') H hr ha

theorem PTB_Sp.pre {L : Lay} {O : Oracle} {S : St} {h : HS} {Q : HS → Prop} (P : HS → Prop)
    (hP : P h) (H : ∀ h', P h' → PTB_Sp L O S h' Q) : PTB_Sp L O S h Q := H h hP

theorem PTB_bQ2 : bitSizeQ (2 : ℚ) = 3 := by
  have := PTB_bQ_nat 2; simp only [Nat.cast_ofNat] at this; rw [this]; norm_num [Nat.size]
  decide

theorem PTB_bQ_lit (m : ℕ) (hm : m ≤ 8) : bitSizeQ (m : ℚ) ≤ 9 := by
  have := PTB_bQ_nat_le m; omega

def PTB_mRegs : List ℕ := [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 15, 16, 18, 22, 23, 28, 30, 31]

def PTB_MjPost {n : ℕ} (h h' : HS) (r : Bool × Finset (Fin n) × ℚ) (i : ℕ) : Prop :=
  if r.1 then h'.sc qT6 = 1 ∧ h'.sc qT7 = (i : ℚ) ∧ SetArr h' bX2 r.2.1 ∧ h'.ar bSV 2 = r.2.2
  else h'.sc qT6 = h.sc qT6 ∧ h'.sc qT7 = h.sc qT7 ∧ h'.ar bX2 = h.ar bX2 ∧
    h'.ar bSV 2 = h.ar bSV 2

set_option maxHeartbeats 4000000 in
theorem PTB_m1 (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (B : ℚ) (hB : 0 < B) (hBr : h.sc rB = B)
    (i : Fin k) (hi : h.sc qT3 = ((i : ℕ) : ℚ)) (V : ℚ) (hV : h.sc qT5 = V) (hV0 : 0 < V)
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M)
    (hVb : bitSizeQ V ≤ M + 1) (hO : OK O owner σ) (hcd : CDok n O)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (hib : bitSizeQ (((i : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O m1St h h' ∧ PTB_MjPost h h' (mjR O owner B false i V) (i : ℕ) ∧
      Frame h h' PTB_mRegs [bU, bDD, bSS, bX2, bSV] ∧
      (∀ t, t ≠ 2 → h'.ar bSV t = h.ar bSV t) ∧ h'.w ≤ h.w + (M + 1000) ^ 8 := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  have X56 : (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := PTB_pow_mono M (by norm_num)
  have X67 : (M + 1000) ^ 6 ≤ (M + 1000) ^ 7 := PTB_pow_mono M (by norm_num)
  have X37 : (M + 1000) ^ 3 ≤ (M + 1000) ^ 7 := PTB_pow_mono M (by norm_num)
  have X78 : 100 * (M + 1000) ^ 7 ≤ (M + 1000) ^ 8 := PTB_absorb M (c := 100) 7 (by norm_num)
  have X34 : (M + 1000) ^ 3 + 10 * M + 100 ≤ (M + 1000) ^ 4 := by
    have : 1000 * (M + 1000) ^ 3 ≤ (M + 1000) ^ 4 := PTB_absorb M (c := 1000) 3 (by norm_num)
    have : M + 1000 ≤ (M + 1000) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have bB2 : bitSizeQ (B + B) ≤ 4 * M + 1 := by have := PTB_bQ_add B B; omega
  have bκ : bitSizeQ (V / (B + B)) ≤ 5 * M + 2 := by have := PTB_bQ_div V (B + B); omega
  have bV2 : bitSizeQ (V / 2) ≤ M + 4 := by have := PTB_bQ_div V 2; rw [PTB_bQ2] at this; omega
  have b8 : bitSizeQ ((8 : ℕ) : ℚ) ≤ 9 := PTB_bQ_lit 8 (by norm_num)
  have b4 : bitSizeQ ((4 : ℕ) : ℚ) ≤ 9 := PTB_bQ_lit 4 (by norm_num)
  have b8' : bitSizeQ (8 : ℚ) ≤ 9 := by simpa using b8
  have b4' : bitSizeQ (4 : ℚ) ≤ 9 := by simpa using b4
  have bV8 : bitSizeQ (V / 8) ≤ M + 10 := by have := PTB_bQ_div V 8; omega
  have bB4 : bitSizeQ (B / 4) ≤ M + 9 := by have := PTB_bQ_div B 4; omega
  obtain ⟨g1, r1, s1, f1, w1⟩ := PTB_setG L O owner h hc hown i hi M hM hCW hownb hib
  have g1B : g1.sc rB = B := by rw [f1.1 _ (by decide)]; exact hBr
  have g1V : g1.sc qT5 = V := by rw [f1.1 _ (by decide)]; exact hV
  show PTB_Sp L O m1St h _
  unfold m1St; simp only [seqs]
  apply PTB_Sp.seq
  refine ⟨g1, r1, ?_⟩
  apply PTB_Sp.seq
  apply PTB_Sp.add hCW (by decide) (by decide) (by decide) (by rw [g1B]; omega)
    (by rw [g1B]; omega) (by rw [g1B]; omega)
  intro wa hwa
  apply PTB_Sp.seq
  apply PTB_Sp.div hCW (by decide) (by decide) (by decide) (by simp [P47.upd, g1V]; omega)
    (by simp [P47.upd, g1B]; omega) (by simp [P47.upd, g1B, g1V]; omega)
  intro wb hwb
  apply PTB_Sp.seq
  apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ2]; omega)
  intro wc hwc
  apply PTB_Sp.seq
  apply PTB_Sp.div hCW (by decide) (by decide) (by decide) (by simp [P47.upd, g1V]; omega)
    (by simp [P47.upd, PTB_bQ2] <;> omega) (by simp [P47.upd, g1V]; omega)
  intro wd hwd

  refine PTB_Sp.pre (fun g2 => Frame h g2 [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 22, 23] [bU] ∧
      SetArr g2 bU (G owner i) ∧ g2.sc qKAP = V / (B + B) ∧ g2.sc qVAL = V / 2 ∧
      g2.w ≤ h.w + (M + 1000) ^ 7 + 4 * (M + 1000) ^ 5) ?_ ?_
  · exact ⟨by
      have f1' := PTB_Fr_wk (rs' := [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 22, 23]) (as' := [bU]) f1
        (by decide) (by decide)
      repeat (first | exact f1' | apply PTB_Fs (by decide) | apply PTB_Fa (by decide) | apply PTB_Fw),
     s1, by simp [P47.upd, g1B, g1V], by simp [P47.upd, g1V], by simp only at *; omega⟩
  rintro g2 ⟨f2, s2, κ2, v2, w2⟩
  have c2 : Ctx L n g2 := PTB_Ctx_of hc f2 (by decide) (by decide) (by decide)
  have own2 : OwnArr g2 owner := PTB_Own_of hown f2 (by decide)
  obtain ⟨D, hDA, hD⟩ := hcd (V / (B + B)) (V / 2) (G owner i) (by positivity) (by positivity)
  obtain ⟨g3, r3, s3, f3, w3⟩ := cdq_spec L O g2 c2 (G owner i) s2 _ _ κ2 v2 D hD M hM hCW
    (by omega) (by omega)
  apply PTB_Sp.seq
  refine ⟨g3, r3, ?_⟩
  have c3 : Ctx L n g3 := PTB_Ctx_of c2 f3 (by decide) (by decide) (by decide)
  obtain ⟨rv, hrv, hrvb⟩ := hO.val D
  obtain ⟨g4, r4, v4, f4, w4⟩ := evalV_spec L O g3 c3 bDD (by decide) D s3 rv hrv M hM hCW
    (by omega)
  apply PTB_Sp.seq
  refine ⟨g4, r4, ?_⟩
  have c4 : Ctx L n g4 := PTB_Ctx_of c3 f4 (by decide) (by decide) (by decide)
  have own4 : OwnArr g4 owner :=
    PTB_Own_of (PTB_Own_of own2 f3 (by decide)) f4 (by decide)
  have s4 : SetArr g4 bDD D := fun e => by rw [f4.2.1 _ (by decide)]; exact s3 e
  obtain ⟨g5, r5, c5v, f5, b5, w5⟩ := evalC_spec L O owner g4 c4 own4 bDD (by decide) (by decide) D
    s4 M hM hCW (fun i' S => by
      obtain ⟨r, h1, h2⟩ := hO.cost i' S; exact ⟨r, h1, by omega⟩) hownb
  apply PTB_Sp.seq
  refine ⟨g5, r5, ?_⟩
  have F25 : Frame g2 g5 [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD] [bDD] :=
    PTB_Fr_trans (PTB_Fr_trans (PTB_Fr_wk f3 (by decide) (by decide)) f4 (by decide) (by decide))
      f5 (by decide) (by decide)
  have Fh5 : Frame h g5 [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 22, 23] [bU, bDD] :=
    PTB_Fr_trans (PTB_Fr_wk f2 (by decide) (by decide)) F25 (by decide) (by decide)
  have g5κ : g5.sc qKAP = V / (B + B) := by rw [F25.1 _ (by decide)]; exact κ2
  have g5V : g5.sc qT5 = V := by rw [Fh5.1 _ (by decide)]; exact hV
  have g5B : g5.sc rB = B := by rw [Fh5.1 _ (by decide)]; exact hBr
  have g5v : g5.sc rVD = rv := by rw [f5.1 _ (by decide)]; exact v4
  have g5D : SetArr g5 bDD D := fun e => by rw [f5.2.1 _ (by decide)]; exact s4 e
  have g53 : g5.sc qT3 = ((i : ℕ) : ℚ) := by rw [Fh5.1 _ (by decide)]; exact hi
  have g50 : g5.sc rZERO = 0 := by rw [Fh5.1 _ (by decide)]; exact hc.h0
  have bkc : bitSizeQ (V / (B + B) * costTot O owner D) ≤ (M + 1000) ^ 3 + 5 * M + 2 := by
    have := PTB_bQ_mul (V / (B + B)) (costTot O owner D); rw [c5v] at b5; omega
  have bobj : bitSizeQ (rv - V / (B + B) * costTot O owner D) ≤ (M + 1000) ^ 4 := by
    have := PTB_bQ_sub rv (V / (B + B) * costTot O owner D)
    have : 7 * (M + 1000) ^ 3 ≤ (M + 1000) ^ 4 := by
      have := PTB_absorb M (c := 7) 3 (by norm_num); simpa using this
    omega
  have m1D : m1R O owner B i V = D := PTB_ansCD O _ _ (G owner i) D hD
  have vD : valQ O D = rv := PTB_valQ D hrv
  apply PTB_Sp.seq
  apply PTB_Sp.mul hCW (by decide) (by decide) (by decide) (by rw [g5κ]; omega)
    (by rw [c5v]; rw [c5v] at b5; omega) (by rw [g5κ, c5v]; omega)
  intro we hwe
  apply PTB_Sp.seq
  apply PTB_Sp.sub hCW (by decide) (by decide) (by decide) (by simp [P47.upd, g5v]; omega)
    (by simp [P47.upd, g5κ, c5v]; omega) (by simp [P47.upd, g5v, g5κ, c5v]; exact bobj)
  intro wf hwf
  apply PTB_Sp.seq
  apply PTB_Sp.const hCW (by decide) (by omega)
  intro wg hwg
  apply PTB_Sp.seq
  apply PTB_Sp.div hCW (by decide) (by decide) (by decide) (by simp [P47.upd, g5V]; omega)
    (by simp [P47.upd]; omega) (by simp [P47.upd, g5V]; omega)
  intro wh hwh
  refine PTB_Sp.pre (fun g6 => Frame h g6 [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 22, 23] [bU, bDD] ∧
      g6.sc rT1 = objQ O owner (V / (B + B)) (m1R O owner B i V) ∧ g6.sc rT2 = V / 8 ∧
      g6.sc rVD = rv ∧ SetArr g6 bDD D ∧
      g6.w ≤ h.w + 4 * (M + 1000) ^ 7 + 8 * (M + 1000) ^ 5) ?_ ?_
  · exact ⟨by
      repeat (first | exact Fh5 | apply PTB_Fs (by decide) | apply PTB_Fa (by decide) | apply PTB_Fw),
     by simp [P47.upd, g5v, g5κ, c5v, objQ, m1D, vD],
     by simp [P47.upd, g5V],
     by simp [P47.upd, g5v],
     g5D,
     by simp only at *; omega⟩
  rintro g6 ⟨f6, t16, t26, v6, s6, w6⟩
  have bt1 : bitSizeQ (g6.sc rT1) ≤ (M + 1000) ^ 4 := by
    rw [t16, objQ, m1D, vD, c5v.symm.trans c5v]; simpa [c5v] using bobj
  have bt2 : bitSizeQ (g6.sc rT2) ≤ (M + 1000) ^ 4 := by rw [t26]; omega
  by_cases hfl : objQ O owner (V / (B + B)) (m1R O owner B i V) < V / 8
  ·
    have hmj : mjR O owner B false i V = (false, ∅, 0) := by
      simp only [mjR, Bool.false_eq_true, if_false]; rw [if_pos hfl]
    apply PTB_Sp.ite_t hCW (by decide) (by decide) bt1 bt2 (by rw [t16, t26]; exact hfl)
    intro wi hwi
    apply PTB_Sp.skip
    refine ⟨?_, ?_, fun t _ => ?_, ?_⟩
    · rw [hmj]; simp only [PTB_MjPost, Bool.false_eq_true, if_false]
      exact ⟨f6.1 _ (by decide), f6.1 _ (by decide), f6.2.1 _ (by decide),
        by rw [f6.2.1 _ (by decide)]⟩
    · exact PTB_Fw (PTB_Fr_wk f6 (by decide) (by decide))
    · show g6.ar bSV t = h.ar bSV t; rw [f6.2.1 _ (by decide)]
    · simp only; omega
  ·
    have hmj : mjR O owner B false i V = (true, D, (B + B) / V * rv - B / 4) := by
      simp only [mjR, Bool.false_eq_true, if_false]; rw [if_neg hfl, m1D, vD]
    have g6B : g6.sc rB = B := by rw [f6.1 _ (by decide)]; exact hBr
    have g6V : g6.sc qT5 = V := by rw [f6.1 _ (by decide)]; exact hV
    have g63 : g6.sc qT3 = ((i : ℕ) : ℚ) := by rw [f6.1 _ (by decide)]; exact hi
    have g60 : g6.sc rZERO = 0 := by rw [f6.1 _ (by decide)]; exact hc.h0
    have bBV : bitSizeQ ((B + B) / V) ≤ 5 * M + 2 := by have := PTB_bQ_div (B + B) V; omega
    have bpv : bitSizeQ ((B + B) / V * rv) ≤ 6 * M + 2 := by
      have := PTB_bQ_mul ((B + B) / V) rv; omega
    have bpay : bitSizeQ ((B + B) / V * rv - B / 4) ≤ 14 * M + 25 := by
      have := PTB_bQ_sub ((B + B) / V * rv) (B / 4); omega
    apply PTB_Sp.ite_f hCW (by decide) (by decide) bt1 bt2 (by rw [t16, t26]; exact hfl)
    intro wi hwi
    apply PTB_Sp.seq
    apply PTB_Sp.add hCW (by decide) (by decide) (by decide) (by simp only; rw [g6B]; omega)
      (by simp only; rw [g6B]; omega) (by simp only; rw [g6B]; omega)
    intro wj hwj
    apply PTB_Sp.seq
    apply PTB_Sp.div hCW (by decide) (by decide) (by decide) (by simp [P47.upd, g6B]; omega)
      (by simp [P47.upd, g6V]; omega) (by simp [P47.upd, g6B, g6V]; omega)
    intro wk hwk
    apply PTB_Sp.seq
    apply PTB_Sp.mul hCW (by decide) (by decide) (by decide) (by simp [P47.upd, g6B, g6V]; omega)
      (by simp [P47.upd, v6]; omega) (by simp [P47.upd, g6B, g6V, v6]; omega)
    intro wl hwl
    apply PTB_Sp.seq
    apply PTB_Sp.const hCW (by decide) (by omega)
    intro wm hwm
    apply PTB_Sp.seq
    apply PTB_Sp.div hCW (by decide) (by decide) (by decide) (by simp [P47.upd, g6B]; omega)
      (by simp [P47.upd]; omega) (by simp [P47.upd, g6B]; omega)
    intro wn hwn
    apply PTB_Sp.seq
    apply PTB_Sp.sub hCW (by decide) (by decide) (by decide)
      (by simp [P47.upd, g6B, g6V, v6]; omega) (by simp [P47.upd, g6B]; omega)
      (by simp [P47.upd, g6B, g6V, v6]; omega)
    intro wo hwo
    apply PTB_Sp.seq
    apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ1]; omega)
    intro wp hwp
    apply PTB_Sp.seq
    apply PTB_Sp.add hCW (by decide) (by decide) (by decide)
      (by simp [P47.upd, g63]; omega) (by simp [P47.upd, g60, PTB_bQ0]; omega)
      (by simp [P47.upd, g63, g60]; omega)
    intro wq hwq
    refine PTB_Sp.pre (fun g7 => Frame h g7 [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 22, 23, 28, 30, 31]
        [bU, bDD] ∧ g7.sc qT4 = (B + B) / V * rv - B / 4 ∧ g7.sc qT6 = 1 ∧
        g7.sc qT7 = ((i : ℕ) : ℚ) ∧ SetArr g7 bDD D ∧
        g7.w ≤ h.w + 4 * (M + 1000) ^ 7 + 20 * (M + 1000) ^ 5) ?_ ?_
    · exact ⟨by
        have f6' := PTB_Fr_wk (rs' := [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 22, 23, 28, 30, 31])
          (as' := [bU, bDD]) f6 (by decide) (by decide)
        repeat (first | exact f6' | apply PTB_Fs (by decide) | apply PTB_Fa (by decide) |
          apply PTB_Fw),
       by simp [P47.upd, g6B, g6V, v6],
       by simp [P47.upd],
       by simp [P47.upd, g63, g60],
       s6,
       by simp only at *; omega⟩
    rintro g7 ⟨f7, p7, t67, t77, s7, w7⟩
    have c7 : Ctx L n g7 := PTB_Ctx_of hc f7 (by decide) (by decide) (by decide)
    obtain ⟨g8, r8, s8, f8, -, -, w8⟩ := copyArr_spec L O g7 c7 bDD bX2 (by decide) (by decide) D s7
      M hM hCW
    apply PTB_Sp.seq
    refine ⟨g8, r8, ?_⟩
    have p8 : g8.sc qT4 = (B + B) / V * rv - B / 4 := by rw [f8.1 _ (by decide)]; exact p7
    apply PTB_Sp.seq
    apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ2]; omega)
    intro wr hwr
    apply PTB_Sp.st 2 hCW (by decide) (by decide) (by decide) (by simp [P47.upd]) (by omega)
      (by simp [P47.upd, p8]; omega)
    intro ws hws
    have F8 : Frame h g8 [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 22, 23, 28, 30, 31] [bU, bDD, bX2] :=
      PTB_Fr_trans (PTB_Fr_wk f7 (by decide) (by decide)) f8 (by decide) (by decide)
    refine ⟨?_, ?_, fun t ht => ?_, ?_⟩
    · rw [hmj]; simp only [PTB_MjPost, if_true]
      refine ⟨?_, ?_, fun e => ?_, ?_⟩
      · simp only [P47.upd]; rw [f8.1 _ (by decide)]; exact t67
      · simp only [P47.upd]; rw [f8.1 _ (by decide)]; exact t77
      · simp only [upd2, show bX2 ≠ bSV by decide, false_and, if_false]; exact s8 e
      · simp [upd2, P47.upd, p8]
    · have F8' := PTB_Fr_wk (rs' := PTB_mRegs) (as' := [bU, bDD, bSS, bX2, bSV]) F8 (by decide)
        (by decide)
      repeat (first | exact F8' | apply PTB_Fs (by decide) | apply PTB_Fa (by decide) |
          apply PTB_Fw)
    · simp only [upd2, P47.upd, ht, and_false, if_false]
      rw [F8.2.1 _ (by decide)]
    · simp only at *
      have X57 : (M + 1000) ^ 5 ≤ (M + 1000) ^ 7 := PTB_pow_mono M (by norm_num)
      omega

theorem PTB_fold_take {α : Type} {n : ℕ} (f : α → Fin n → α) (a : α) (j : ℕ) (hj : j < n) :
    ((List.finRange n).take (j + 1)).foldl f a = f (((List.finRange n).take j).foldl f a) ⟨j, hj⟩ := by
  rw [List.take_add_one, List.foldl_append]
  simp [hj]

theorem PTB_fold_all {α : Type} {n : ℕ} (f : α → Fin n → α) (a : α) :
    ((List.finRange n).take n).foldl f a = (List.finRange n).foldl f a := by
  rw [List.take_of_length_le (by simp)]

def PTB_m2upd {n : ℕ} (st : Option (Fin n × ℚ)) (f : Fin n) (c : ℚ) : Option (Fin n × ℚ) :=
  match st with
  | none => some (f, c)
  | some (g, x) => if c < x then some (f, c) else some (g, x)

def PTB_m2step {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (i : Fin k) (V : ℚ)
    (st : Option (Fin n × ℚ)) (f : Fin n) : Option (Fin n × ℚ) :=
  if owner f = i ∧ ¬ valQ O {f} < V / 8 then PTB_m2upd st f (costTot O owner {f}) else st

theorem PTB_m2R_eq {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (i : Fin k) (V : ℚ) :
    m2R O owner i V = (List.finRange n).foldl (PTB_m2step O owner i V) none := by
  unfold m2R
  congr 1

def PTB_M2Rel {n : ℕ} (M : ℕ) (g : HS) (st : Option (Fin n × ℚ)) : Prop :=
  match st with
  | none => g.sc qT4 = 0 ∧ g.sc qX = 0 ∧ g.sc qD = 0
  | some (f, x) => g.sc qT4 = 1 ∧ g.sc qX = x ∧ g.sc qD = ((f : ℕ) : ℚ) ∧
      bitSizeQ x ≤ (M + 1000) ^ 3

theorem PTB_M2Rel_bits {n : ℕ} {M : ℕ} {g : HS} {st : Option (Fin n × ℚ)} (H : PTB_M2Rel M g st)
    (hn : n ≤ M) :
    bitSizeQ (g.sc qT4) ≤ 2 ∧ bitSizeQ (g.sc qX) ≤ (M + 1000) ^ 3 ∧ bitSizeQ (g.sc qD) ≤ M + 1 := by
  have X3 : 1 ≤ (M + 1000) ^ 3 := Nat.one_le_pow _ _ (by omega)
  rcases st with _ | ⟨f, x⟩
  · obtain ⟨a, b, c⟩ := H
    rw [a, b, c, PTB_bQ0]; omega
  · obtain ⟨a, b, c, d⟩ := H
    rw [a, b, c, PTB_bQ1]
    have := PTB_bQ_nat_le f; have := f.2
    exact ⟨le_rfl, d, by omega⟩

theorem PTB_M2Rel_congr {n : ℕ} {M : ℕ} {g g' : HS} {st : Option (Fin n × ℚ)}
    (H : PTB_M2Rel M g st) (h4 : g'.sc qT4 = g.sc qT4) (hX : g'.sc qX = g.sc qX)
    (hD : g'.sc qD = g.sc qD) : PTB_M2Rel M g' st := by
  rcases st with _ | ⟨f, x⟩
  · obtain ⟨a, b, c⟩ := H; exact ⟨h4.trans a, hX.trans b, hD.trans c⟩
  · obtain ⟨a, b, c, d⟩ := H; exact ⟨h4.trans a, hX.trans b, hD.trans c, d⟩

def PTB_m2rep : St := seqs [.add qX rCD rZERO, .add qD qC rZERO, .const qT4 1]

def PTB_m2cmp : St := seqs [evalC bSS, .ite rCD qX PTB_m2rep (ifEq qT4 rZERO PTB_m2rep .skip)]

def PTB_m2hit : St := seqs [zeroArr bSS, .st bSS qC rONE, evalV bSS, .const rT2 8,
  .div rT2 qT5 rT2, .ite rVD rT2 .skip PTB_m2cmp]

def PTB_m2body : St := seqs [.ld rT1 aOWN qC, ifEq rT1 qT3 PTB_m2hit .skip, .add qC qC rONE]

def PTB_m2flag : St := seqs [.const qT6 1, .add qT7 qT3 rZERO, zeroArr bX2, .st bX2 qD rONE,
  .const rT2 2, .st bSV rT2 rB]

def PTB_m2fin : St := ifEq qT4 rONE (.ite rB qX .skip PTB_m2flag) .skip

theorem PTB_m2_eq : m2St = seqs [.const qT4 0, .const qX 0, .const qD 0, .const qC 0,
    .loop qC rN PTB_m2body, PTB_m2fin] := rfl

theorem PTB_m2rep_spec (L : Lay) (O : Oracle) (M : ℕ) (hCW : L.CW ≤ 100 * M + 1000) (g : HS)
    (c : ℚ) (hcg : g.sc rCD = c) (hcb : bitSizeQ c ≤ (M + 1000) ^ 3) (j : ℕ) (hjM : j ≤ M)
    (hj : g.sc qC = (j : ℚ)) (h0 : g.sc rZERO = 0) :
    PTB_Sp L O PTB_m2rep g (fun g' => Frame g g' [16, 18, 28] [] ∧ g'.sc qX = c ∧
      g'.sc qD = (j : ℚ) ∧ g'.sc qT4 = 1 ∧ g'.sc rCD = g.sc rCD ∧ g'.w ≤ g.w + 3 * (M + 1000) ^ 5) := by
  have X4 := PTB_X4 M
  have X34 : (M + 1000) ^ 3 * 3 + 10 ≤ (M + 1000) ^ 4 := by
    have : 1000 * (M + 1000) ^ 3 ≤ (M + 1000) ^ 4 := PTB_absorb M (c := 1000) 3 (by norm_num)
    have : 1 ≤ (M + 1000) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have bj : bitSizeQ (j : ℚ) ≤ M + 1 := PTB_bQ_nat_le j |>.trans (by omega)
  unfold PTB_m2rep; simp only [seqs]
  apply PTB_Sp.seq
  apply PTB_Sp.add hCW (by decide) (by decide) (by decide) (by rw [hcg]; omega)
    (by rw [h0, PTB_bQ0]; omega) (by rw [hcg, h0, add_zero]; omega)
  intro wa hwa
  apply PTB_Sp.seq
  apply PTB_Sp.add hCW (by decide) (by decide) (by decide) (by simp [P47.upd, hj]; omega)
    (by simp [P47.upd, h0, PTB_bQ0]; omega) (by simp [P47.upd, hj, h0]; omega)
  intro wb hwb
  apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ1]; omega)
  intro wc hwc
  refine ⟨?_, by simp [P47.upd, hcg, h0], by simp [P47.upd, hj, h0], by simp [P47.upd], by simp [P47.upd],
    by simp only at *; omega⟩
  repeat (first | exact PTB_Fr_refl g _ _ | apply PTB_Fs (by decide) | apply PTB_Fw)

set_option maxHeartbeats 2000000 in
theorem PTB_m2cmp_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (g : HS)
    (hc : Ctx L n g) (hown : OwnArr g owner) (e : Fin n) (hS : SetArr g bSS {e})
    (hqC : g.sc qC = ((e : ℕ) : ℚ)) (st : Option (Fin n × ℚ))
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hO : OK O owner σ)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) (hR : PTB_M2Rel M g st) :
    PTB_Sp L O PTB_m2cmp g (fun g' => Frame g g' [rE, rF, rT1, rT2, rCD, rPI, rFL, 16, 18, 28] [] ∧
      PTB_M2Rel M g' (PTB_m2upd st e (costTot O owner {e})) ∧
      g'.w ≤ g.w + 2 * (M + 1000) ^ 6) := by
  have X4 := PTB_X4 M
  have X34 : (M + 1000) ^ 3 ≤ (M + 1000) ^ 4 := PTB_pow_mono M (by norm_num)
  have X56 : 10 * (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := PTB_absorb M (c := 10) 5 (by norm_num)
  have he : (e : ℕ) ≤ M := by have := e.2; omega
  obtain ⟨g1, r1, c1, f1, b1, w1⟩ := evalC_spec L O owner g hc hown bSS (by decide) (by decide) {e}
    hS M hM hCW (fun i' S => by
      obtain ⟨r, h1, h2⟩ := hO.cost i' S; exact ⟨r, h1, by omega⟩) hownb
  rw [c1] at b1
  obtain ⟨rb4, rbX, rbD⟩ := PTB_M2Rel_bits hR hM
  have R1 : PTB_M2Rel M g1 st :=
    PTB_M2Rel_congr hR (f1.1 _ (by decide)) (f1.1 _ (by decide)) (f1.1 _ (by decide))
  obtain ⟨sb4, sbX, sbD⟩ := PTB_M2Rel_bits R1 hM
  have q1 : g1.sc qC = ((e : ℕ) : ℚ) := by rw [f1.1 _ (by decide)]; exact hqC
  have z1 : g1.sc rZERO = 0 := by rw [f1.1 _ (by decide)]; exact hc.h0
  unfold PTB_m2cmp; simp only [seqs]
  apply PTB_Sp.seq
  refine ⟨g1, r1, ?_⟩

  have REP : ∀ w2 : ℕ, w2 ≤ g1.w + 2 * (M + 1000) ^ 5 →
      PTB_Sp L O PTB_m2rep { g1 with w := w2 } (fun g' =>
        Frame g g' [rE, rF, rT1, rT2, rCD, rPI, rFL, 16, 18, 28] [] ∧
        PTB_M2Rel M g' (some (e, costTot O owner {e})) ∧ g'.w ≤ g.w + 2 * (M + 1000) ^ 6) := by
    intro w2 hw2
    refine (PTB_m2rep_spec L O M hCW { g1 with w := w2 } _ c1 b1 e he q1 z1).mono ?_
    rintro g' ⟨f', x', d', t', -, w'⟩
    refine ⟨PTB_Fr_trans (PTB_Fr_wk f1 (by decide) (by decide)) f' (by decide) (by decide),
      ⟨t', x', d', b1⟩, ?_⟩
    simp only at w'; omega
  rcases st with _ | ⟨f, x⟩
  · obtain ⟨a4, aX, aD⟩ := R1
    by_cases hlt : costTot O owner {e} < 0
    · apply PTB_Sp.ite_t hCW (by decide) (by decide) (by rw [c1]; omega) (by omega)
        (by rw [c1, aX]; exact hlt)
      intro w2 hw2
      exact (REP w2 (by omega)).mono fun g' H => by simpa [PTB_m2upd] using H
    · apply PTB_Sp.ite_f hCW (by decide) (by decide) (by rw [c1]; omega) (by omega)
        (by rw [c1, aX]; exact hlt)
      intro w2 hw2
      apply PTB_Sp.ifEq_eq hCW (by decide) (by decide) (by simp only; omega)
        (by simp only; rw [z1, PTB_bQ0]; omega) (by simp only; rw [a4, z1])
      intro w3 hw3
      exact (REP w3 (by simp only at hw3; omega)).mono fun g' H => by simpa [PTB_m2upd] using H
  · obtain ⟨a4, aX, aD, ab⟩ := R1
    by_cases hlt : costTot O owner {e} < x
    · apply PTB_Sp.ite_t hCW (by decide) (by decide) (by rw [c1]; omega) (by omega)
        (by rw [c1, aX]; exact hlt)
      intro w2 hw2
      exact (REP w2 (by omega)).mono fun g' H => by simpa [PTB_m2upd, hlt] using H
    · apply PTB_Sp.ite_f hCW (by decide) (by decide) (by rw [c1]; omega) (by omega)
        (by rw [c1, aX]; exact hlt)
      intro w2 hw2
      apply PTB_Sp.ifEq_ne hCW (by decide) (by decide) (by simp only; omega)
        (by simp only; rw [z1, PTB_bQ0]; omega) (by simp only; rw [a4, z1]; norm_num)
      intro w3 hw3
      apply PTB_Sp.skip
      refine ⟨PTB_Fw (PTB_Fr_wk f1 (by decide) (by decide)), ?_, by simp only at *; omega⟩
      simp only [PTB_m2upd, hlt, if_false]
      exact ⟨a4, aX, aD, ab⟩

theorem PTB_Ctx_w {L : Lay} {n : ℕ} {g : HS} (hc : Ctx L n g) (w' : ℕ) : Ctx L n { g with w := w' } :=
  ⟨hc.hn, hc.h1, hc.h0, hc.hN⟩

theorem PTB_single {n : ℕ} (A : ℕ → ℕ → ℚ) (o : ℕ) (hz : ∀ f : Fin n, A o f = 0) (e : Fin n) (v : ℚ)
    (hv : v = 1) : ∀ f : Fin n, upd2 A o e v o f = if f ∈ ({e} : Finset (Fin n)) then 1 else 0 := by
  intro f
  simp only [upd2, true_and, Finset.mem_singleton]
  by_cases hf : f = e
  · subst hf; simp [hv]
  · have : (f : ℕ) ≠ e := fun h => hf (Fin.ext h)
    simp [this, hf, hz f]

set_option maxHeartbeats 2000000 in
theorem PTB_m2hit_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (g : HS)
    (hc : Ctx L n g) (hown : OwnArr g owner) (e : Fin n)
    (hqC : g.sc qC = ((e : ℕ) : ℚ)) (V : ℚ) (hV : g.sc qT5 = V) (st : Option (Fin n × ℚ))
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hO : OK O owner σ)
    (hVb : bitSizeQ V ≤ M + 1)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) (hR : PTB_M2Rel M g st) :
    PTB_Sp L O PTB_m2hit g (fun g' =>
      Frame g g' [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 16, 18, 28] [bSS] ∧
      PTB_M2Rel M g' (if ¬ valQ O {e} < V / 8 then PTB_m2upd st e (costTot O owner {e}) else st) ∧
      g'.w ≤ g.w + 3 * (M + 1000) ^ 6) := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  have X34 : (M + 1000) ^ 3 ≤ (M + 1000) ^ 5 := PTB_pow_mono M (by norm_num)
  have X56 : 10 * (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := PTB_absorb M (c := 10) 5 (by norm_num)
  have b8 : bitSizeQ ((8 : ℕ) : ℚ) ≤ 9 := PTB_bQ_lit 8 (by norm_num)
  have b8' : bitSizeQ (8 : ℚ) ≤ 9 := by simpa using b8
  have bV8 : bitSizeQ (V / 8) ≤ M + 10 := by have := PTB_bQ_div V 8; omega
  obtain ⟨g1, r1, z1, f1, -, -, w1⟩ := zeroArr_spec L O g hc bSS (by decide) M hM hCW
  have c1 : Ctx L n g1 := PTB_Ctx_of hc f1 (by decide) (by decide) (by decide)
  have q1 : g1.sc qC = ((e : ℕ) : ℚ) := by rw [f1.1 _ (by decide)]; exact hqC
  unfold PTB_m2hit; simp only [seqs]
  apply PTB_Sp.seq
  refine ⟨g1, r1, ?_⟩
  apply PTB_Sp.seq
  apply PTB_Sp.st (e : ℕ) hCW (by decide) (by decide) (by decide) q1 (by have := e.2; omega)
    (by rw [c1.h1, PTB_bQ1]; omega)
  intro wa hwa
  have s2 := PTB_single g1.ar bSS (fun f => by rw [z1 f]; simp) e (g1.sc rONE) c1.h1
  obtain ⟨rv, hrv, hrvb⟩ := hO.val {e}
  obtain ⟨g3, r3, v3, f3, w3⟩ := evalV_spec L O { g1 with ar := upd2 g1.ar bSS (e : ℕ) (g1.sc rONE), w := wa }
    ⟨c1.hn, c1.h1, c1.h0, c1.hN⟩ bSS (by decide) {e} s2 rv hrv M hM hCW (by omega)
  apply PTB_Sp.seq
  refine ⟨g3, r3, ?_⟩
  have vv : valQ O {e} = rv := PTB_valQ {e} hrv
  have g3V : g3.sc qT5 = V := by rw [f3.1 _ (by decide)]; simp only; rw [f1.1 _ (by decide)]; exact hV
  apply PTB_Sp.seq
  apply PTB_Sp.const hCW (by decide) (by omega)
  intro wb hwb
  apply PTB_Sp.seq
  apply PTB_Sp.div hCW (by decide) (by decide) (by decide) (by simp [P47.upd, g3V]; omega)
    (by simp [P47.upd]; omega) (by simp [P47.upd, g3V]; omega)
  intro wc hwc
  refine PTB_Sp.pre (fun g4 => Frame g g4 [rE, rT1, rT2, rVD] [bSS] ∧ SetArr g4 bSS {e} ∧
      g4.sc rVD = rv ∧ g4.sc rT2 = V / 8 ∧ g4.w ≤ g.w + (M + 1000) ^ 3 + 2 * (M + 1000) ^ 3 +
        4 * (M + 1000) ^ 5) ?_ ?_
  · refine ⟨?_, fun f => by simp only; rw [f3.2.1 _ (by decide)]; exact s2 f,
      by simp [P47.upd, v3], by simp [P47.upd, g3V], by simp only at *; omega⟩
    have F : Frame g g3 [rE, rT1, rT2, rVD] [bSS] := by
      have Fa : Frame g1 { g1 with ar := upd2 g1.ar bSS (e : ℕ) (g1.sc rONE), w := wa }
          [rE, rT1, rT2, rVD] [bSS] := PTB_Fa (by decide) (PTB_Fr_refl g1 _ _)
      have F1 : Frame g g1 [rE, rT1, rT2, rVD] [bSS] := PTB_Fr_wk f1 (by decide) (by decide)
      exact PTB_Fr_trans (PTB_Fr_trans F1 Fa (by decide) (by decide)) f3 (by decide) (by decide)
    repeat (first | exact F | apply PTB_Fs (by decide) | apply PTB_Fw)
  rintro g4 ⟨f4, s4, v4, t4, w4⟩
  have c4 : Ctx L n g4 := PTB_Ctx_of hc f4 (by decide) (by decide) (by decide)
  have own4 : OwnArr g4 owner := PTB_Own_of hown f4 (by decide)
  have R4 : PTB_M2Rel M g4 st :=
    PTB_M2Rel_congr hR (f4.1 _ (by decide)) (f4.1 _ (by decide)) (f4.1 _ (by decide))
  have q4 : g4.sc qC = ((e : ℕ) : ℚ) := by rw [f4.1 _ (by decide)]; exact hqC
  by_cases hlt : valQ O {e} < V / 8
  · apply PTB_Sp.ite_t hCW (by decide) (by decide) (by rw [v4]; omega) (by rw [t4]; omega)
      (by rw [v4, t4, ← vv]; exact hlt)
    intro wd hwd
    apply PTB_Sp.skip
    refine ⟨PTB_Fw (PTB_Fr_wk f4 (by decide) (by decide)), ?_, by simp only; omega⟩
    rw [if_neg (not_not.mpr hlt)]
    exact PTB_M2Rel_congr R4 rfl rfl rfl
  · apply PTB_Sp.ite_f hCW (by decide) (by decide) (by rw [v4]; omega) (by rw [t4]; omega)
      (by rw [v4, t4, ← vv]; exact hlt)
    intro wd hwd
    refine (PTB_m2cmp_spec L O owner { g4 with w := wd } (PTB_Ctx_w c4 wd) own4 e s4 q4 st M σ hσ hM
      hCW hO hownb (PTB_M2Rel_congr R4 rfl rfl rfl)).mono ?_
    rintro g5 ⟨f5, R5, w5⟩
    refine ⟨PTB_Fr_trans (PTB_Fr_wk f4 (by decide) (by decide)) f5 (by decide) (by decide), ?_, ?_⟩
    · rw [if_pos hlt]; exact R5
    · simp only at w5; omega

set_option maxHeartbeats 4000000 in
theorem PTB_m2 (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (B : ℚ) (hBr : h.sc rB = B)
    (i : Fin k) (hi : h.sc qT3 = ((i : ℕ) : ℚ)) (V : ℚ) (hV : h.sc qT5 = V)
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M)
    (hVb : bitSizeQ V ≤ M + 1) (hO : OK O owner σ)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (hib : bitSizeQ (((i : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O m2St h h' ∧ PTB_MjPost h h' (mjR O owner B true i V) (i : ℕ) ∧
      Frame h h' PTB_mRegs [bU, bDD, bSS, bX2, bSV] ∧
      (∀ t, t ≠ 2 → h'.ar bSV t = h.ar bSV t) ∧ h'.w ≤ h.w + (M + 1000) ^ 8 := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  have X34 : (M + 1000) ^ 3 ≤ (M + 1000) ^ 5 := PTB_pow_mono M (by norm_num)
  have X56 : 10 * (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := PTB_absorb M (c := 10) 5 (by norm_num)
  have X67 : 10 * (M + 1000) ^ 6 ≤ (M + 1000) ^ 7 := PTB_absorb M (c := 10) 6 (by norm_num)
  have X78 : 10 * (M + 1000) ^ 7 ≤ (M + 1000) ^ 8 := PTB_absorb M (c := 10) 7 (by norm_num)
  have X3 : (M + 1000) ^ 3 ≤ (M + 1000) ^ 4 := PTB_pow_mono M (by norm_num)
  show PTB_Sp L O m2St h _
  rw [PTB_m2_eq]; simp only [seqs]
  apply PTB_Sp.seq; apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega); intro wa hwa
  apply PTB_Sp.seq; apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega); intro wb hwb
  apply PTB_Sp.seq; apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega); intro wc hwc
  apply PTB_Sp.seq; apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega); intro wd hwd
  apply PTB_Sp.seq
  apply PTB_Sp.loopUp n hCW hM (by decide) (by decide)
    (fun m g => Frame h g [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 15, 16, 18, 28] [bSS] ∧
      PTB_M2Rel M g (((List.finRange n).take m).foldl (PTB_m2step O owner i V) none) ∧
      g.w ≤ h.w + 4 * (M + 1000) ^ 5 + m * (4 * (M + 1000) ^ 6))
    ⟨by
      repeat (first | exact PTB_Fr_refl h _ _ | apply PTB_Fs (by decide) | apply PTB_Fw),
     by simp [PTB_M2Rel, P47.upd],
     by simp only at *; omega⟩ (by simp [P47.upd]) (by simp [P47.upd]; exact hc.hn)
  · intro j hj g ⟨fg, Rg, wg⟩ hgj hgn w1 hw1
    set e : Fin n := ⟨j, hj⟩ with he
    have cg : Ctx L n g := PTB_Ctx_of hc fg (by decide) (by decide) (by decide)
    have owng : OwnArr g owner := PTB_Own_of hown fg (by decide)
    have g3 : g.sc qT3 = ((i : ℕ) : ℚ) := by rw [fg.1 _ (by decide)]; exact hi
    have g5 : g.sc qT5 = V := by rw [fg.1 _ (by decide)]; exact hV
    have bj : bitSizeQ ((j : ℚ)) ≤ M + 1 := by have := PTB_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := PTB_bQ_nat_le (j + 1); push_cast at this; omega
    have hoe : g.ar aOWN j = ((owner e : ℕ) : ℚ) := owng e
    unfold PTB_m2body; simp only [seqs]
    apply PTB_Sp.seq
    apply PTB_Sp.ld j hCW (by decide) (by decide) (by decide) (by simpa using hgj) (by omega)
      (by simp only; rw [hoe]; exact PTB_bQ_small M (hownb _) (by omega))
    intro w2 hw2
    refine PTB_Sp.pre (fun g1 => Frame g g1 [rT1] [] ∧ g1.sc rT1 = ((owner e : ℕ) : ℚ) ∧
        g1.w ≤ g.w + 2 * (M + 1000) ^ 5) ?_ ?_
    · refine ⟨?_, by simp [P47.upd, hoe], by simp only at *; omega⟩
      repeat (first | exact PTB_Fr_refl g _ _ | apply PTB_Fs (by decide) | apply PTB_Fw)
    rintro g1 ⟨f1, t1, w1'⟩
    have F1 : Frame h g1 [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 15, 16, 18, 28] [bSS] :=
      PTB_Fr_trans fg f1 (by decide) (by decide)
    have c1 : Ctx L n g1 := PTB_Ctx_of hc F1 (by decide) (by decide) (by decide)
    have own1 : OwnArr g1 owner := PTB_Own_of hown F1 (by decide)
    have h13 : g1.sc qT3 = ((i : ℕ) : ℚ) := by rw [F1.1 _ (by decide)]; exact hi
    have h15 : g1.sc qT5 = V := by rw [F1.1 _ (by decide)]; exact hV
    have h1C : g1.sc qC = ((e : ℕ) : ℚ) := by rw [f1.1 _ (by decide)]; exact hgj
    have R1 : PTB_M2Rel M g1 (((List.finRange n).take j).foldl (PTB_m2step O owner i V) none) :=
      PTB_M2Rel_congr Rg (f1.1 _ (by decide)) (f1.1 _ (by decide)) (f1.1 _ (by decide))
    have hstep : ((List.finRange n).take (j + 1)).foldl (PTB_m2step O owner i V) none =
        PTB_m2step O owner i V (((List.finRange n).take j).foldl (PTB_m2step O owner i V) none) e :=
      PTB_fold_take _ _ j hj
    apply PTB_Sp.seq
    by_cases hoi : owner e = i
    · apply PTB_Sp.ifEq_eq hCW (by decide) (by decide)
        (by rw [t1]; exact PTB_bQ_small M (hownb _) (by omega))
        (by rw [h13]; exact PTB_bQ_small M hib (by omega)) (by rw [t1, h13, hoi])
      intro w3 hw3
      refine (PTB_m2hit_spec L O owner { g1 with w := w3 } (PTB_Ctx_w c1 w3) own1 e h1C V h15 _ M σ hσ hM
        hCW hO hVb hownb (PTB_M2Rel_congr R1 rfl rfl rfl)).mono ?_
      rintro g2 ⟨f2, R2, w2'⟩
      have h2C : g2.sc qC = (j : ℚ) := by rw [f2.1 _ (by decide)]; exact h1C
      have h21 : g2.sc rONE = 1 := by rw [f2.1 _ (by decide)]; exact c1.h1
      apply PTB_Sp.add hCW (by decide) (by decide) (by decide) (by rw [h2C]; omega)
        (by rw [h21, PTB_bQ1]; omega) (by rw [h2C, h21]; omega)
      intro w4 hw4
      refine ⟨by simp [P47.upd, h2C, h21], ?_, ?_, ?_, ?_⟩
      · simp only [P47.upd, if_neg (show rN ≠ qC by decide)]
        rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact hgn
      · have F2 : Frame h g2 [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 15, 16, 18, 28] [bSS] :=
          PTB_Fr_trans F1 f2 (by decide) (by decide)
        repeat (first | exact F2 | apply PTB_Fs (by decide) | apply PTB_Fw)
      · rw [hstep]
        simp only [PTB_m2step, hoi, true_and]
        exact PTB_M2Rel_congr R2 (by simp [P47.upd]) (by simp [P47.upd]) (by simp [P47.upd])
      · simp only at *
        have e1 : (j + 1) * (4 * (M + 1000) ^ 6) = j * (4 * (M + 1000) ^ 6) + 4 * (M + 1000) ^ 6 := by
          ring
        omega
    · apply PTB_Sp.ifEq_ne hCW (by decide) (by decide)
        (by rw [t1]; exact PTB_bQ_small M (hownb _) (by omega))
        (by rw [h13]; exact PTB_bQ_small M hib (by omega))
        (by rw [t1, h13, Ne, PTB_own_eq]; exact hoi)
      intro w3 hw3
      apply PTB_Sp.skip
      have h2C : g1.sc qC = (j : ℚ) := h1C
      have h21 : g1.sc rONE = 1 := c1.h1
      apply PTB_Sp.add hCW (by decide) (by decide) (by decide) (by simp only; rw [h2C]; omega)
        (by simp only; rw [h21, PTB_bQ1]; omega) (by simp only; rw [h2C, h21]; omega)
      intro w4 hw4
      refine ⟨by simp [P47.upd, h2C, h21], ?_, ?_, ?_, ?_⟩
      · simp only [P47.upd, if_neg (show rN ≠ qC by decide)]
        rw [f1.1 _ (by decide)]; exact hgn
      · repeat (first | exact F1 | apply PTB_Fs (by decide) | apply PTB_Fw)
      · rw [hstep]
        simp only [PTB_m2step, hoi, false_and, if_false]
        exact PTB_M2Rel_congr R1 (by simp [P47.upd]) (by simp [P47.upd]) (by simp [P47.upd])
      · simp only at *
        have e1 : (j + 1) * (4 * (M + 1000) ^ 6) = j * (4 * (M + 1000) ^ 6) + 4 * (M + 1000) ^ 6 := by
          ring
        omega
  · intro g ⟨fg, Rg, wg⟩ hgj hgn w1 hw1
    have Rm : PTB_M2Rel M g (m2R O owner i V) := by rw [PTB_m2R_eq, ← PTB_fold_all]; exact Rg
    have cg : Ctx L n g := PTB_Ctx_of hc fg (by decide) (by decide) (by decide)
    have gB : g.sc rB = B := by rw [fg.1 _ (by decide)]; exact hBr
    have g3 : g.sc qT3 = ((i : ℕ) : ℚ) := by rw [fg.1 _ (by decide)]; exact hi
    have hnw : n * (4 * (M + 1000) ^ 6) ≤ 4 * (M + 1000) ^ 7 := PTB_absorbN' M 4 6 hM
    have FW : Frame h g PTB_mRegs [bU, bDD, bSS, bX2, bSV] := PTB_Fr_wk fg (by decide) (by decide)
    unfold PTB_m2fin
    rcases hm : m2R O owner i V with _ | ⟨f, x⟩
    · rw [hm] at Rm
      obtain ⟨a4, aX, aD⟩ := Rm
      have hmj : mjR O owner B true i V = (false, ∅, 0) := by simp [mjR, hm]
      apply PTB_Sp.ifEq_ne hCW (by decide) (by decide) (by simp only; rw [a4, PTB_bQ0]; omega)
        (by simp only; rw [cg.h1, PTB_bQ1]; omega) (by simp only; rw [a4, cg.h1]; norm_num)
      intro w2 hw2
      apply PTB_Sp.skip
      refine ⟨?_, PTB_Fw (PTB_Fw FW), fun t _ => ?_, ?_⟩
      · rw [hmj]; simp only [PTB_MjPost, Bool.false_eq_true, if_false]
        exact ⟨fg.1 _ (by decide), fg.1 _ (by decide), fg.2.1 _ (by decide),
          congrFun (fg.2.1 _ (by decide)) 2⟩
      · exact congrFun (fg.2.1 _ (by decide)) t
      · simp only at *; omega
    · rw [hm] at Rm
      obtain ⟨a4, aX, aD, ab⟩ := Rm
      apply PTB_Sp.ifEq_eq hCW (by decide) (by decide) (by simp only; rw [a4, PTB_bQ1]; omega)
        (by simp only; rw [cg.h1, PTB_bQ1]; omega) (by simp only; rw [a4, cg.h1])
      intro w2 hw2
      by_cases hBx : B < x
      · have hmj : mjR O owner B true i V = (false, ∅, 0) := by simp [mjR, hm, hBx]
        apply PTB_Sp.ite_t hCW (by decide) (by decide) (by simp only; rw [gB]; omega)
          (by simp only; rw [aX]; omega) (by simp only; rw [gB, aX]; exact hBx)
        intro w3 hw3
        apply PTB_Sp.skip
        refine ⟨?_, PTB_Fw (PTB_Fw (PTB_Fw FW)), fun t _ => ?_, ?_⟩
        · rw [hmj]; simp only [PTB_MjPost, Bool.false_eq_true, if_false]
          exact ⟨fg.1 _ (by decide), fg.1 _ (by decide), fg.2.1 _ (by decide),
            congrFun (fg.2.1 _ (by decide)) 2⟩
        · exact congrFun (fg.2.1 _ (by decide)) t
        · simp only at *; omega
      · have hmj : mjR O owner B true i V = (true, {f}, B) := by simp [mjR, hm, hBx]
        apply PTB_Sp.ite_f hCW (by decide) (by decide) (by simp only; rw [gB]; omega)
          (by simp only; rw [aX]; omega) (by simp only; rw [gB, aX]; exact hBx)
        intro w3 hw3
        unfold PTB_m2flag; simp only [seqs]
        apply PTB_Sp.seq; apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ1]; omega)
        intro w4 hw4
        apply PTB_Sp.seq
        apply PTB_Sp.add hCW (by decide) (by decide) (by decide)
          (by simp [P47.upd, g3]; omega) (by simp [P47.upd, cg.h0, PTB_bQ0]; omega)
          (by simp [P47.upd, g3, cg.h0]; omega)
        intro w5 hw5
        refine PTB_Sp.pre (fun g5 => Frame h g5 PTB_mRegs [bU, bDD, bSS, bX2, bSV] ∧
            g5.sc qT6 = 1 ∧ g5.sc qT7 = ((i : ℕ) : ℚ) ∧ g5.sc qD = ((f : ℕ) : ℚ) ∧ g5.ar bSV = h.ar bSV ∧
            g5.w ≤ h.w + 4 * (M + 1000) ^ 7 + 10 * (M + 1000) ^ 5) ?_ ?_
        · refine ⟨?_, by simp [P47.upd], by simp [P47.upd, g3, cg.h0], by simp [P47.upd, aD],
            by simp only; rw [fg.2.1 _ (by decide)], by simp only at *; omega⟩
          repeat (first | exact FW | apply PTB_Fs (by decide) | apply PTB_Fw)
        rintro g5 ⟨f5, t65, t75, d5, sv5, w5'⟩
        have c5 : Ctx L n g5 := PTB_Ctx_of hc f5 (by decide) (by decide) (by decide)
        obtain ⟨g6, r6, z6, f6, -, -, w6⟩ := zeroArr_spec L O g5 c5 bX2 (by decide) M hM hCW
        apply PTB_Sp.seq
        refine ⟨g6, r6, ?_⟩
        have c6 : Ctx L n g6 := PTB_Ctx_of c5 f6 (by decide) (by decide) (by decide)
        have d6 : g6.sc qD = ((f : ℕ) : ℚ) := by rw [f6.1 _ (by decide)]; exact d5
        have B6 : g6.sc rB = B := by rw [f6.1 _ (by decide), f5.1 _ (by decide)]; exact hBr
        apply PTB_Sp.seq
        apply PTB_Sp.st (f : ℕ) hCW (by decide) (by decide) (by decide) d6 (by have := f.2; omega)
          (by rw [c6.h1, PTB_bQ1]; omega)
        intro w7 hw7
        have s7 := PTB_single g6.ar bX2 (fun f' => by rw [z6 f']; simp) f (g6.sc rONE) c6.h1
        apply PTB_Sp.seq
        apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ2]; omega)
        intro w8 hw8
        apply PTB_Sp.st 2 hCW (by decide) (by decide) (by decide) (by simp [P47.upd]) (by omega)
          (by simp [P47.upd, B6]; omega)
        intro w9 hw9
        have F6 : Frame h g6 PTB_mRegs [bU, bDD, bSS, bX2, bSV] :=
          PTB_Fr_trans f5 f6 (by decide) (by decide)
        refine ⟨?_, ?_, fun t ht => ?_, ?_⟩
        · rw [hmj]; simp only [PTB_MjPost, if_true]
          refine ⟨?_, ?_, fun e' => ?_, ?_⟩
          · simp only [P47.upd]; rw [f6.1 _ (by decide)]; exact t65
          · simp only [P47.upd]; rw [f6.1 _ (by decide)]; exact t75
          · simpa [upd2] using s7 e'
          · simp [upd2, P47.upd, B6]
        · repeat (first | exact F6 | apply PTB_Fs (by decide) | apply PTB_Fa (by decide) |
            apply PTB_Fw)
        · simp only [upd2, P47.upd, ht, and_false, if_false, show bSV ≠ bX2 by decide, false_and]
          rw [f6.2.1 _ (by decide), sv5]
        · simp only at *
          omega

theorem PTB_bQ01 (b : Bool) : bitSizeQ (if b then (1 : ℚ) else 0) ≤ 2 := by
  cases b <;> simp [PTB_bQ0, PTB_bQ1]

theorem PTB_leader_eq_iff {n k : ℕ} (owner : Fin n → Fin k) (e : Fin n) :
    ((((leader owner e : ℕ)) : ℚ) = ((e : ℕ) : ℚ)) ↔ leader owner e = e := by
  rw [Nat.cast_inj, Fin.val_inj]

set_option maxHeartbeats 2000000 in
theorem PTB_skel (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (ω : Split k)
    (inner : St) (g : HS) (hc : Ctx L n g) (hld : LeadArr g owner) (hW : SplitArr g bW2 owner ω)
    (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (j : ℕ) (hj : j < n) (hgj : g.sc qJ = (j : ℚ)) (rX : ℕ) (hrX : rX = rZERO ∨ rX = rONE)
    (cv : Bool) (hcv : g.sc rX = if cv then 1 else 0) (P : HS → Prop)
    (hskip : ¬ (leader owner ⟨j, hj⟩ = ⟨j, hj⟩ ∧ ω (owner ⟨j, hj⟩) = cv) → ∀ g',
      Frame g g' [rT1] [] → g'.w ≤ g.w + 4 * (M + 1000) ^ 5 → P g')
    (hin : leader owner ⟨j, hj⟩ = ⟨j, hj⟩ → ω (owner ⟨j, hj⟩) = cv → ∀ g1,
      Frame g g1 [rT1] [] → g1.w ≤ g.w + 4 * (M + 1000) ^ 5 → PTB_Sp L O inner g1 P) :
    PTB_Sp L O (.ld rT1 aLD qJ) g (fun g1 => PTB_Sp L O
      (ifEq rT1 qJ (seqs [.ld rT1 bW2 qJ, ifEq rT1 rX inner .skip]) .skip) g1 P) := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  set e : Fin n := ⟨j, hj⟩ with he
  have bj : bitSizeQ ((j : ℚ)) ≤ M + 1 := by have := PTB_bQ_nat_le j; omega
  have bl : bitSizeQ (((leader owner e : ℕ)) : ℚ) ≤ M + 1 := by
    have := PTB_bQ_nat_le (leader owner e : ℕ); have := (leader owner e).2; omega
  have hle : g.ar aLD j = ((leader owner e : ℕ) : ℚ) := hld e
  have hwe : g.ar bW2 j = if ω (owner e) then 1 else 0 := hW e
  have hrX' : rX < 32 := by rcases hrX with rfl | rfl <;> decide
  have hrX1 : rX ≠ rT1 := by rcases hrX with rfl | rfl <;> decide
  apply PTB_Sp.ld j hCW (by decide) (by decide) (by decide) hgj (by omega)
    (by rw [hle]; omega)
  intro w1 hw1
  by_cases hl : leader owner e = e
  · apply PTB_Sp.ifEq_eq hCW (by decide) (by decide) (by simp [P47.upd, hle]; omega)
      (by simp [P47.upd, hgj]; omega)
      (by simp only [P47.upd, if_true, show qJ ≠ rT1 by decide, if_false]; rw [hle, hgj, hl])
    intro w2 hw2
    simp only [seqs]
    apply PTB_Sp.seq
    apply PTB_Sp.ld j hCW (by decide) (by decide) (by decide) (by simp [P47.upd, hgj]) (by omega)
      (by simp only; rw [hwe]; have := PTB_bQ01 (ω (owner e)); omega)
    intro w3 hw3
    by_cases hw : ω (owner e) = cv
    · apply PTB_Sp.ifEq_eq hCW (by decide) hrX'
        (by simp [P47.upd, hwe]; have := PTB_bQ01 (ω (owner e)); omega)
        (by simp only [P47.upd, if_neg hrX1]; rw [hcv]
            have := PTB_bQ01 cv; omega)
        (by simp only [P47.upd, if_true, if_neg hrX1]; rw [hwe, hcv, hw])
      intro w4 hw4
      refine hin hl hw _ ?_ (by simp only at *; omega)
      repeat (first | exact PTB_Fr_refl g _ _ | apply PTB_Fs (by decide) | apply PTB_Fw)
    · apply PTB_Sp.ifEq_ne hCW (by decide) hrX'
        (by simp [P47.upd, hwe]; have := PTB_bQ01 (ω (owner e)); omega)
        (by simp only [P47.upd, if_neg hrX1]; rw [hcv]; have := PTB_bQ01 cv; omega)
        (by simp only [P47.upd, if_true, if_neg hrX1]; rw [hwe, hcv]
            cases h1 : ω (owner e) <;> cases h2 : cv <;> simp_all)
      intro w4 hw4
      apply PTB_Sp.skip
      refine hskip (fun h => hw h.2) _ ?_ (by simp only at *; omega)
      repeat (first | exact PTB_Fr_refl g _ _ | apply PTB_Fs (by decide) | apply PTB_Fw)
  · apply PTB_Sp.ifEq_ne hCW (by decide) (by decide) (by simp [P47.upd, hle]; omega)
      (by simp [P47.upd, hgj]; omega)
      (by simp only [P47.upd, if_true, show qJ ≠ rT1 by decide, if_false]; rw [hle, hgj]
          intro h; exact hl (Fin.ext (by exact_mod_cast h)))
    intro w2 hw2
    apply PTB_Sp.skip
    refine hskip (fun h => hl h.1) _ ?_ (by simp only at *; omega)
    repeat (first | exact PTB_Fr_refl g _ _ | apply PTB_Fs (by decide) | apply PTB_Fw)

def PTB_vstep {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k)
    (q : ℚ) (e : Fin n) : ℚ :=
  if leader owner e = e ∧ ω (owner e) = false ∧ q < apxR O owner B R Dd (owner e)
  then apxR O owner B R Dd (owner e) else q

theorem PTB_ValB_eq {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ)
    (ω : Split k) :
    ValB O owner B R Dd ω = (List.finRange n).foldl (PTB_vstep O owner B R Dd ω) 0 := rfl

def PTB_B1in (R Dd : ℕ) : St :=
  seqs [.ld qT3 aOWN qJ, setG, knapSt R Dd, .ite qT5 qQ (.add qT5 qQ rZERO) .skip]

def PTB_B1 (R Dd : ℕ) : St := seqs [.ld rT1 aLD qJ,
  ifEq rT1 qJ (seqs [.ld rT1 bW2 qJ, ifEq rT1 rZERO (PTB_B1in R Dd) .skip]) .skip, .add qJ qJ rONE]

def PTB_B2run : St := seqs [.const rT1 3, .ld rT2 bSV rT1, ifEq rT2 rZERO m1St m2St]

def PTB_B2in : St := seqs [.ld qT3 aOWN qJ, .const qT4 1,
  ifEq qT6 rONE (.ite qT3 qT7 .skip (.const qT4 0)) .skip, ifEq qT4 rONE PTB_B2run .skip]

def PTB_B2 : St := seqs [.ld rT1 aLD qJ,
  ifEq rT1 qJ (seqs [.ld rT1 bW2 qJ, ifEq rT1 rONE PTB_B2in .skip]) .skip, .add qJ qJ rONE]

theorem PTB_partB_eq (R Dd : ℕ) : partB R Dd = seqs [.const qT5 0, .const qJ 0,
    .loop qJ rN (PTB_B1 R Dd), .const qT6 0, .const qT7 0, zeroArr bX2,
    .ite rZERO qT5 (seqs [.const qJ 0, .loop qJ rN PTB_B2]) .skip,
    .const rT1 4, .st bSV rT1 qT6, .const rT1 5, .st bSV rT1 qT7] := rfl

def PTB_k0Regs : List ℕ :=
  [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27]

def PTB_k1Regs : List ℕ :=
  [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29]

set_option maxHeartbeats 2000000 in
theorem PTB_B1in_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (g : HS)
    (hc : Ctx L n g) (hown : OwnArr g owner) (B : ℚ) (hB : 0 < B) (hBr : g.sc rB = B)
    (R Dd : ℕ) (hDd : 0 < Dd) (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hR : R ≤ M) (hD : Dd ≤ M)
    (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M) (hO : OK O owner σ) (hcd : CDok n O)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (e : Fin n) (hgj : g.sc qJ = ((e : ℕ) : ℚ)) (q : ℚ) (hq : g.sc qT5 = q)
    (hqb : bitSizeQ q ≤ M + 1) :
    PTB_Sp L O (PTB_B1in R Dd) g (fun g' => Frame g g' PTB_k1Regs [bU, bSS, bDD] ∧
      g'.sc qT5 = (if q < apxR O owner B R Dd (owner e) then apxR O owner B R Dd (owner e) else q) ∧
      bitSizeQ (g'.sc qT5) ≤ M + 1 ∧
      g'.w ≤ g.w + (M + 1000) ^ (R + 12) + (M + 1000) ^ 7 + 3 * (M + 1000) ^ 5) := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  have hoe : g.ar aOWN e = ((owner e : ℕ) : ℚ) := hown e
  unfold PTB_B1in; simp only [seqs]
  apply PTB_Sp.seq
  apply PTB_Sp.ld e hCW (by decide) (by decide) (by decide) hgj (by have := e.2; omega)
    (by rw [hoe]; exact PTB_bQ_small M (hownb e) (by omega))
  intro w1 hw1
  refine PTB_Sp.pre (fun g1 => Frame g g1 [27] [] ∧ g1.sc qT3 = ((owner e : ℕ) : ℚ) ∧
      g1.w ≤ g.w + (M + 1000) ^ 5) ?_ ?_
  · refine ⟨?_, by simp [P47.upd, hoe], by simp only; omega⟩
    repeat (first | exact PTB_Fr_refl g _ _ | apply PTB_Fs (by decide) | apply PTB_Fw)
  rintro g1 ⟨f1, t1, w1'⟩
  have c1 : Ctx L n g1 := PTB_Ctx_of hc f1 (by decide) (by decide) (by decide)
  have own1 : OwnArr g1 owner := PTB_Own_of hown f1 (by decide)
  obtain ⟨g2, r2, s2, f2, w2⟩ := PTB_setG L O owner g1 c1 own1 (owner e) t1 M hM hCW hownb (hownb e)
  apply PTB_Sp.seq
  refine ⟨g2, r2, ?_⟩
  have c2 : Ctx L n g2 := PTB_Ctx_of c1 f2 (by decide) (by decide) (by decide)
  have own2 : OwnArr g2 owner := PTB_Own_of own1 f2 (by decide)
  have B2 : g2.sc rB = B := by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact hBr
  obtain ⟨g3, r3, k3, f3, b3, w3⟩ := knap_spec L O owner g2 c2 own2 (G owner (owner e)) s2 B hB B2
    R Dd hDd M σ hσ hM hR hD hCW hBb hO hcd hownb
  apply PTB_Sp.seq
  refine ⟨g3, r3, ?_⟩
  have F3' : Frame g g3 PTB_k0Regs [bU, bSS, bDD] :=
    PTB_Fr_trans (PTB_Fr_trans (PTB_Fr_wk f1 (by decide) (by decide)) f2 (by decide) (by decide)) f3
      (by decide) (by decide)
  have F3 : Frame g g3 PTB_k1Regs [bU, bSS, bDD] := PTB_Fr_wk F3' (by decide) (by decide)
  have q3 : g3.sc qT5 = q := by rw [F3'.1 _ (by decide)]; exact hq
  have z3 : g3.sc rZERO = 0 := by rw [F3'.1 _ (by decide)]; exact hc.h0
  have ka : knapR O owner B R Dd (G owner (owner e)) = apxR O owner B R Dd (owner e) := rfl
  rw [ka] at k3
  have X5 : (M + 1000) ^ 5 ≤ (M + 1000) ^ 7 := PTB_pow_mono M (by norm_num)
  by_cases hlt : q < apxR O owner B R Dd (owner e)
  · apply PTB_Sp.ite_t hCW (by decide) (by decide) (by rw [q3]; omega) (by omega)
      (by rw [q3, k3]; exact hlt)
    intro w4 hw4
    apply PTB_Sp.add hCW (by decide) (by decide) (by decide) (by simp only; omega)
      (by simp only; rw [z3, PTB_bQ0]; omega) (by simp only; rw [z3, add_zero]; omega)
    intro w5 hw5
    refine ⟨?_, by simp [P47.upd, k3, z3, hlt], by simp [P47.upd, z3]; omega,
      by simp only at *; omega⟩
    repeat (first | exact F3 | apply PTB_Fs (by decide) | apply PTB_Fw)
  · apply PTB_Sp.ite_f hCW (by decide) (by decide) (by rw [q3]; omega) (by omega)
      (by rw [q3, k3]; exact hlt)
    intro w4 hw4
    apply PTB_Sp.skip
    refine ⟨PTB_Fw F3, by simp only; rw [q3, if_neg hlt], by simp only; rw [q3]; exact hqb,
      by simp only at *; omega⟩

def PTB_L1Regs : List ℕ :=
  [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
   29]

set_option maxHeartbeats 4000000 in
theorem PTB_loop1 (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (g0 : HS)
    (hc : Ctx L n g0) (hown : OwnArr g0 owner) (hld : LeadArr g0 owner) (ω : Split k)
    (hW : SplitArr g0 bW2 owner ω) (B : ℚ) (hB : 0 < B) (hBr : g0.sc rB = B)
    (R Dd : ℕ) (hDd : 0 < Dd) (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hR : R ≤ M) (hD : Dd ≤ M)
    (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M) (hO : OK O owner σ) (hcd : CDok n O)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (hJ : g0.sc qJ = 0) (hq : g0.sc qT5 = 0) :
    PTB_Sp L O (.loop qJ rN (PTB_B1 R Dd)) g0 (fun g' => Frame g0 g' PTB_L1Regs [bU, bSS, bDD] ∧
      g'.sc qT5 = ValB O owner B R Dd ω ∧ bitSizeQ (g'.sc qT5) ≤ M + 1 ∧
      g'.w ≤ g0.w + (M + 1000) ^ (R + 14)) := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  have X57 : (M + 1000) ^ 5 ≤ (M + 1000) ^ 7 := PTB_pow_mono M (by norm_num)
  have X78 : 10 * (M + 1000) ^ 7 ≤ (M + 1000) ^ 8 := PTB_absorb M (c := 10) 7 (by norm_num)
  have X8R : (M + 1000) ^ 8 ≤ (M + 1000) ^ (R + 12) := PTB_pow_mono M (by omega)
  apply PTB_Sp.loopUp n hCW hM (by decide) (by decide)
    (fun m g => Frame g0 g PTB_L1Regs [bU, bSS, bDD] ∧
      g.sc qT5 = ((List.finRange n).take m).foldl (PTB_vstep O owner B R Dd ω) 0 ∧
      bitSizeQ (g.sc qT5) ≤ M + 1 ∧ g.w ≤ g0.w + m * (2 * (M + 1000) ^ (R + 12)))
    ⟨PTB_Fr_refl g0 _ _, by simp [hq], by rw [hq, PTB_bQ0]; omega, by simp⟩ hJ hc.hn
  · intro j hj g ⟨fg, qg, bg, wg⟩ hgj hgn w1 hw1
    set e : Fin n := ⟨j, hj⟩ with he
    have cg : Ctx L n g := PTB_Ctx_of hc fg (by decide) (by decide) (by decide)
    have ldg : LeadArr g owner := fun e' => by rw [fg.2.1 _ (by decide)]; exact hld e'
    have Wg : SplitArr g bW2 owner ω := fun e' => by rw [fg.2.1 _ (by decide)]; exact hW e'
    have owng : OwnArr g owner := PTB_Own_of hown fg (by decide)
    have Bg : g.sc rB = B := by rw [fg.1 _ (by decide)]; exact hBr
    have hstep : ((List.finRange n).take (j + 1)).foldl (PTB_vstep O owner B R Dd ω) 0 =
        PTB_vstep O owner B R Dd ω (((List.finRange n).take j).foldl (PTB_vstep O owner B R Dd ω) 0) e :=
      PTB_fold_take _ _ j hj
    set q := ((List.finRange n).take j).foldl (PTB_vstep O owner B R Dd ω) 0 with hqdef
    unfold PTB_B1; simp only [seqs]
    apply PTB_Sp.seq
    refine (PTB_skel L O owner ω (PTB_B1in R Dd) { g with w := w1 } (PTB_Ctx_w cg w1)
      (fun e' => ldg e') (fun e' => Wg e') M hM hCW j hj hgj rZERO (Or.inl rfl) false
      (by simp only; rw [cg.h0]; simp)
      (fun g2 => Frame g g2 PTB_k1Regs [bU, bSS, bDD] ∧ g2.sc qT5 = PTB_vstep O owner B R Dd ω q e ∧
        bitSizeQ (g2.sc qT5) ≤ M + 1 ∧
        g2.w ≤ g.w + (M + 1000) ^ (R + 12) + (M + 1000) ^ 7 + 8 * (M + 1000) ^ 5) ?_ ?_).mono ?_
    · intro hn g' f' w'
      refine ⟨PTB_Fr_wk f' (by decide) (by decide), ?_, ?_, by simp only at w'; omega⟩
      · rw [f'.1 _ (by decide)]; simp only
        rw [PTB_vstep, if_neg (fun h => hn ⟨h.1, h.2.1⟩)]; exact qg
      · rw [f'.1 _ (by decide)]; exact bg
    · intro hl hw g1 f1 w1'
      have c1 : Ctx L n g1 := PTB_Ctx_of cg f1 (by decide) (by decide) (by decide)
      have own1 : OwnArr g1 owner := PTB_Own_of owng f1 (by decide)
      have B1 : g1.sc rB = B := by rw [f1.1 _ (by decide)]; exact Bg
      have J1 : g1.sc qJ = ((e : ℕ) : ℚ) := by rw [f1.1 _ (by decide)]; exact hgj
      have q1 : g1.sc qT5 = q := by rw [f1.1 _ (by decide)]; exact qg
      have b1 : bitSizeQ q ≤ M + 1 := by rw [← qg]; exact bg
      refine (PTB_B1in_spec L O owner g1 c1 own1 B hB B1 R Dd hDd M σ hσ hM hR hD hCW hBb hO hcd hownb
        e J1 q q1 b1).mono ?_
      rintro g2 ⟨f2, q2, b2, w2⟩
      refine ⟨PTB_Fr_trans (PTB_Fr_wk f1 (by decide) (by decide)) f2 (by decide) (by decide), ?_, b2,
        by simp only at w1'; omega⟩
      rw [q2]; unfold PTB_vstep
      by_cases hq' : q < apxR O owner B R Dd (owner e)
      · rw [if_pos hq', if_pos ⟨hl, hw, hq'⟩]
      · rw [if_neg hq', if_neg (fun h => hq' h.2.2)]
    · intro g1 H1
      apply PTB_Sp.seq
      refine H1.mono ?_
      rintro g2 ⟨f2, q2, b2, w2⟩
      have J2 : g2.sc qJ = (j : ℚ) := by rw [f2.1 _ (by decide)]; exact hgj
      have O2 : g2.sc rONE = 1 := by rw [f2.1 _ (by decide)]; exact cg.h1
      have bj : bitSizeQ ((j : ℚ)) ≤ M + 1 := by have := PTB_bQ_nat_le j; omega
      have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
        have := PTB_bQ_nat_le (j + 1); push_cast at this; omega
      apply PTB_Sp.add hCW (by decide) (by decide) (by decide) (by rw [J2]; omega)
        (by rw [O2, PTB_bQ1]; omega) (by rw [J2, O2]; omega)
      intro w3 hw3
      refine ⟨by simp [P47.upd, J2, O2], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [P47.upd, if_neg (show rN ≠ qJ by decide)]
        rw [f2.1 _ (by decide)]; exact hgn
      · have F2 : Frame g0 g2 PTB_L1Regs [bU, bSS, bDD] :=
          PTB_Fr_trans fg f2 (by decide) (by decide)
        repeat (first | exact F2 | apply PTB_Fs (by decide) | apply PTB_Fw)
      · simp only [P47.upd, if_neg (show qT5 ≠ qJ by decide)]; rw [q2, hstep]
      · simp only [P47.upd, if_neg (show qT5 ≠ qJ by decide)]; exact b2
      · simp only at *
        have e1 : (j + 1) * (2 * (M + 1000) ^ (R + 12)) =
            j * (2 * (M + 1000) ^ (R + 12)) + 2 * (M + 1000) ^ (R + 12) := by ring
        omega
  · intro g ⟨fg, qg, bg, wg⟩ hgj hgn w1 hw1
    refine ⟨fg, by simp only; rw [PTB_ValB_eq, ← PTB_fold_all]; exact qg, bg, ?_⟩
    have : n * (2 * (M + 1000) ^ (R + 12)) ≤ 2 * (M + 1000) ^ (R + 13) := PTB_absorbN' M 2 (R + 12) hM
    have h3 : 3 * (M + 1000) ^ (R + 13) ≤ (M + 1000) ^ (R + 14) := PTB_absorb M (c := 3) (R + 13) (by norm_num)
    have h5 : (M + 1000) ^ 5 ≤ (M + 1000) ^ (R + 13) := PTB_pow_mono M (by omega)
    simp only at *
    omega

def PTB_wstep {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (j : Bool) (ω : Split k)
    (V : ℚ) (st : Option (Fin k × Finset (Fin n) × ℚ)) (e : Fin n) :
    Option (Fin k × Finset (Fin n) × ℚ) :=
  if leader owner e = e ∧ ω (owner e) = true ∧
      st.elim true (fun x => decide (owner e < x.1)) = true then
    (if (mjR O owner B j (owner e) V).1 then
      some (owner e, (mjR O owner B j (owner e) V).2.1, (mjR O owner B j (owner e) V).2.2)
     else st)
  else st

theorem PTB_winR_eq {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (j : Bool)
    (ω : Split k) (V : ℚ) :
    winR O owner B j ω V = (List.finRange n).foldl (PTB_wstep O owner B j ω V) none := rfl

def PTB_WinRel {n k : ℕ} (M : ℕ) (g : HS) (st : Option (Fin k × Finset (Fin n) × ℚ)) : Prop :=
  match st with
  | none => g.sc qT6 = 0 ∧ g.sc qT7 = 0 ∧ SetArr g bX2 (∅ : Finset (Fin n))
  | some (w, S, q) => g.sc qT6 = 1 ∧ g.sc qT7 = ((w : ℕ) : ℚ) ∧ SetArr g bX2 S ∧ g.ar bSV 2 = q ∧
      bitSizeQ (((w : ℕ)) : ℚ) ≤ M

theorem PTB_WinRel_congr {n k : ℕ} {M : ℕ} {g g' : HS} {st : Option (Fin k × Finset (Fin n) × ℚ)}
    (H : PTB_WinRel M g st) (h6 : g'.sc qT6 = g.sc qT6) (h7 : g'.sc qT7 = g.sc qT7)
    (hX : g'.ar bX2 = g.ar bX2) (hS : g'.ar bSV 2 = g.ar bSV 2) : PTB_WinRel M g' st := by
  rcases st with _ | ⟨w, S, q⟩
  · obtain ⟨a, b, c⟩ := H
    exact ⟨h6.trans a, h7.trans b, fun e => by rw [hX]; exact c e⟩
  · obtain ⟨a, b, c, d, f⟩ := H
    exact ⟨h6.trans a, h7.trans b, fun e => by rw [hX]; exact c e, hS.trans d, f⟩

theorem PTB_WinRel_bits {n k : ℕ} {M : ℕ} {g : HS} {st : Option (Fin k × Finset (Fin n) × ℚ)}
    (H : PTB_WinRel M g st) : bitSizeQ (g.sc qT6) ≤ 2 ∧ bitSizeQ (g.sc qT7) ≤ M + 1 := by
  rcases st with _ | ⟨w, S, q⟩
  · obtain ⟨a, b, c⟩ := H
    rw [a, b, PTB_bQ0]; omega
  · obtain ⟨a, b, c, d, f⟩ := H
    rw [a, b, PTB_bQ1]; omega

theorem PTB_MjPost_congr {n : ℕ} {h h1 g : HS} {r : Bool × Finset (Fin n) × ℚ} {i : ℕ}
    (H : PTB_MjPost h1 g r i) (h6 : h1.sc qT6 = h.sc qT6) (h7 : h1.sc qT7 = h.sc qT7)
    (har : h1.ar = h.ar) : PTB_MjPost h g r i := by
  unfold PTB_MjPost at H ⊢
  split_ifs at H ⊢ with hr
  · exact H
  · obtain ⟨a, b, c, d⟩ := H
    exact ⟨a.trans h6, b.trans h7, c.trans (by rw [har]), d.trans (by rw [har])⟩

def PTB_B2Regs : List ℕ := [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 15, 16, 18, 22, 23, 27, 28, 30, 31]

set_option maxHeartbeats 4000000 in
theorem PTB_B2run_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (g : HS)
    (hc : Ctx L n g) (hown : OwnArr g owner) (B : ℚ) (hB : 0 < B) (hBr : g.sc rB = B)
    (j : Bool) (hj : g.ar bSV 3 = if j then 1 else 0)
    (i : Fin k) (hi : g.sc qT3 = ((i : ℕ) : ℚ)) (V : ℚ) (hV : g.sc qT5 = V) (hV0 : 0 < V)
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M)
    (hVb : bitSizeQ V ≤ M + 1) (hO : OK O owner σ) (hcd : CDok n O)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (hib : bitSizeQ (((i : ℕ) : ℚ)) ≤ M) :
    PTB_Sp L O PTB_B2run g (fun g' => PTB_MjPost g g' (mjR O owner B j i V) (i : ℕ) ∧
      Frame g g' PTB_mRegs [bU, bDD, bSS, bX2, bSV] ∧
      (∀ t, t ≠ 2 → g'.ar bSV t = g.ar bSV t) ∧ g'.w ≤ g.w + (M + 1000) ^ 8 + 3 * (M + 1000) ^ 5) := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  unfold PTB_B2run; simp only [seqs]
  apply PTB_Sp.seq
  apply PTB_Sp.const hCW (by decide) (by have := PTB_bQ_lit 3 (by norm_num); simp at this; omega)
  intro w1 hw1
  apply PTB_Sp.seq
  apply PTB_Sp.ld 3 hCW (by decide) (by decide) (by decide) (by simp [P47.upd]) (by omega)
    (by simp only; rw [hj]; have := PTB_bQ01 j; omega)
  intro w2 hw2
  refine PTB_Sp.pre (fun g1 => Frame g g1 [rT1, rT2] [] ∧ g1.sc rT2 = (if j then 1 else 0) ∧
      g1.w ≤ g.w + 2 * (M + 1000) ^ 5) ?_ ?_
  · refine ⟨?_, by simp [P47.upd, hj], by simp only at *; omega⟩
    repeat (first | exact PTB_Fr_refl g _ _ | apply PTB_Fs (by decide) | apply PTB_Fw)
  rintro g1 ⟨f1, t1, w1'⟩
  have c1 : Ctx L n g1 := PTB_Ctx_of hc f1 (by decide) (by decide) (by decide)
  have own1 : OwnArr g1 owner := PTB_Own_of hown f1 (by decide)
  have B1 : g1.sc rB = B := by rw [f1.1 _ (by decide)]; exact hBr
  have i1 : g1.sc qT3 = ((i : ℕ) : ℚ) := by rw [f1.1 _ (by decide)]; exact hi
  have V1 : g1.sc qT5 = V := by rw [f1.1 _ (by decide)]; exact hV
  have bt : bitSizeQ (g1.sc rT2) ≤ (M + 1000) ^ 4 := by rw [t1]; have := PTB_bQ01 j; omega
  have bz : bitSizeQ (g1.sc rZERO) ≤ (M + 1000) ^ 4 := by rw [c1.h0, PTB_bQ0]; omega
  have fin : ∀ (r : Bool × Finset (Fin n) × ℚ) (g2 : HS) (w' : ℕ), w' ≤ g1.w + (M + 1000) ^ 5 →
      PTB_MjPost { g1 with w := w' } g2 r (i : ℕ) →
      Frame { g1 with w := w' } g2 PTB_mRegs [bU, bDD, bSS, bX2, bSV] →
      (∀ t, t ≠ 2 → g2.ar bSV t = g1.ar bSV t) → g2.w ≤ w' + (M + 1000) ^ 8 →
      PTB_MjPost g g2 r (i : ℕ) ∧ Frame g g2 PTB_mRegs [bU, bDD, bSS, bX2, bSV] ∧
      (∀ t, t ≠ 2 → g2.ar bSV t = g.ar bSV t) ∧ g2.w ≤ g.w + (M + 1000) ^ 8 + 3 * (M + 1000) ^ 5 := by
    intro r g2 w' hw' P2 F2 S2 W2
    refine ⟨PTB_MjPost_congr P2 (f1.1 _ (by decide)) (f1.1 _ (by decide)) ?_,
      PTB_Fr_trans (PTB_Fr_wk f1 (by decide) (by decide)) F2 (by decide) (by decide),
      fun t ht => by rw [S2 t ht, f1.2.1 _ (by decide)], by omega⟩
    funext o; exact f1.2.1 o (by simp)
  cases j
  · apply PTB_Sp.ifEq_eq hCW (by decide) (by decide) bt bz (by rw [t1, c1.h0]; simp)
    intro w3 hw3
    obtain ⟨g2, r2, P2, F2, S2, W2⟩ := PTB_m1 L O owner { g1 with w := w3 } (PTB_Ctx_w c1 w3) own1 B hB
      B1 i i1 V V1 hV0 M σ hσ hM hCW hBb hVb hO hcd hownb hib
    exact ⟨g2, r2, fin _ g2 w3 hw3 P2 F2 S2 W2⟩
  · apply PTB_Sp.ifEq_ne hCW (by decide) (by decide) bt bz (by rw [t1, c1.h0]; simp)
    intro w3 hw3
    obtain ⟨g2, r2, P2, F2, S2, W2⟩ := PTB_m2 L O owner { g1 with w := w3 } (PTB_Ctx_w c1 w3) own1 B
      B1 i i1 V V1 M σ hσ hM hCW hBb hVb hO hownb hib
    exact ⟨g2, r2, fin _ g2 w3 hw3 P2 F2 S2 W2⟩

set_option maxHeartbeats 4000000 in
theorem PTB_B2in_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (g : HS)
    (hc : Ctx L n g) (hown : OwnArr g owner) (B : ℚ) (hB : 0 < B) (hBr : g.sc rB = B)
    (j : Bool) (hj : g.ar bSV 3 = if j then 1 else 0)
    (V : ℚ) (hV : g.sc qT5 = V) (hV0 : 0 < V)
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M)
    (hVb : bitSizeQ V ≤ M + 1) (hO : OK O owner σ) (hcd : CDok n O)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (e : Fin n) (hgj : g.sc qJ = ((e : ℕ) : ℚ)) (st : Option (Fin k × Finset (Fin n) × ℚ))
    (hR : PTB_WinRel M g st) :
    PTB_Sp L O PTB_B2in g (fun g' => Frame g g' PTB_B2Regs [bU, bDD, bSS, bX2, bSV] ∧
      (∀ t, t ≠ 2 → g'.ar bSV t = g.ar bSV t) ∧
      PTB_WinRel M g' (if st.elim true (fun x => decide (owner e < x.1)) = true then
        (if (mjR O owner B j (owner e) V).1 then
          some (owner e, (mjR O owner B j (owner e) V).2.1, (mjR O owner B j (owner e) V).2.2)
         else st) else st) ∧
      g'.w ≤ g.w + (M + 1000) ^ 8 + 10 * (M + 1000) ^ 5) := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  have hoe : g.ar aOWN e = ((owner e : ℕ) : ℚ) := hown e
  obtain ⟨b6, b7⟩ := PTB_WinRel_bits hR
  unfold PTB_B2in; simp only [seqs]
  apply PTB_Sp.seq
  apply PTB_Sp.ld e hCW (by decide) (by decide) (by decide) hgj (by have := e.2; omega)
    (by rw [hoe]; exact PTB_bQ_small M (hownb e) (by omega))
  intro w1 hw1
  apply PTB_Sp.seq
  apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ1]; omega)
  intro w2 hw2
  refine PTB_Sp.pre (fun g1 => Frame g g1 [27, 28] [] ∧ g1.sc qT3 = ((owner e : ℕ) : ℚ) ∧
      g1.sc qT4 = 1 ∧ g1.w ≤ g.w + 2 * (M + 1000) ^ 5) ?_ ?_
  · refine ⟨?_, by simp [P47.upd, hoe], by simp [P47.upd], by simp only at *; omega⟩
    repeat (first | exact PTB_Fr_refl g _ _ | apply PTB_Fs (by decide) | apply PTB_Fw)
  rintro g1 ⟨f1, t31, t41, w1'⟩
  set A : Prop := st.elim true (fun x => decide (owner e < x.1)) = true with hA
  have g16 : g1.sc qT6 = g.sc qT6 := f1.1 _ (by decide)
  have g17 : g1.sc qT7 = g.sc qT7 := f1.1 _ (by decide)
  have g1O : g1.sc rONE = 1 := by rw [f1.1 _ (by decide)]; exact hc.h1
  have LAST : ∀ g2 : HS, Frame g1 g2 [28] [] → g2.sc qT4 = (if A then 1 else 0) →
      g2.w ≤ g1.w + 3 * (M + 1000) ^ 5 →
      PTB_Sp L O (ifEq qT4 rONE PTB_B2run .skip) g2 (fun g' =>
        Frame g g' PTB_B2Regs [bU, bDD, bSS, bX2, bSV] ∧
        (∀ t, t ≠ 2 → g'.ar bSV t = g.ar bSV t) ∧
        PTB_WinRel M g' (if A then
          (if (mjR O owner B j (owner e) V).1 then
            some (owner e, (mjR O owner B j (owner e) V).2.1, (mjR O owner B j (owner e) V).2.2)
           else st) else st) ∧
        g'.w ≤ g.w + (M + 1000) ^ 8 + 10 * (M + 1000) ^ 5) := by
    intro g2 f2 t42 w2'
    have F2 : Frame g g2 [27, 28] [] := PTB_Fr_trans f1 f2 (by decide) (by decide)
    have c2 : Ctx L n g2 := PTB_Ctx_of hc F2 (by decide) (by decide) (by decide)
    have own2 : OwnArr g2 owner := PTB_Own_of hown F2 (by decide)
    have B2 : g2.sc rB = B := by rw [F2.1 _ (by decide)]; exact hBr
    have j2 : g2.ar bSV 3 = if j then 1 else 0 := by rw [F2.2.1 _ (by decide)]; exact hj
    have i2 : g2.sc qT3 = ((owner e : ℕ) : ℚ) := by rw [f2.1 _ (by decide)]; exact t31
    have V2 : g2.sc qT5 = V := by rw [F2.1 _ (by decide)]; exact hV
    have R2 : PTB_WinRel M g2 st := PTB_WinRel_congr hR (F2.1 _ (by decide)) (F2.1 _ (by decide))
      (F2.2.1 _ (by decide)) (by rw [F2.2.1 _ (by decide)])
    have b42 : bitSizeQ (g2.sc qT4) ≤ (M + 1000) ^ 4 := by
      rw [t42]; have := PTB_bQ_ind A; omega
    have bO2 : bitSizeQ (g2.sc rONE) ≤ (M + 1000) ^ 4 := by rw [c2.h1, PTB_bQ1]; omega
    by_cases hAA : A
    · apply PTB_Sp.ifEq_eq hCW (by decide) (by decide) b42 bO2 (by rw [t42, c2.h1, if_pos hAA])
      intro w3 hw3
      refine (PTB_B2run_spec L O owner { g2 with w := w3 } (PTB_Ctx_w c2 w3) own2 B hB B2 j j2 (owner e)
        i2 V V2 hV0 M σ hσ hM hCW hBb hVb hO hcd hownb (hownb e)).mono ?_
      rintro g3 ⟨P3, F3, S3, W3⟩
      refine ⟨PTB_Fr_trans (PTB_Fr_wk F2 (by decide) (by decide)) F3 (by decide) (by decide),
        fun t ht => by rw [S3 t ht]; simp only; rw [F2.2.1 _ (by decide)], ?_,
        by simp only at *; omega⟩
      rw [if_pos hAA]
      unfold PTB_MjPost at P3
      by_cases hf : (mjR O owner B j (owner e) V).1 = true
      · rw [if_pos hf] at P3 ⊢
        exact ⟨P3.1, P3.2.1, P3.2.2.1, P3.2.2.2, hownb e⟩
      · rw [if_neg hf] at P3 ⊢
        exact PTB_WinRel_congr R2 P3.1 P3.2.1 P3.2.2.1 P3.2.2.2
    · apply PTB_Sp.ifEq_ne hCW (by decide) (by decide) b42 bO2
        (by rw [t42, c2.h1, if_neg hAA]; norm_num)
      intro w3 hw3
      apply PTB_Sp.skip
      refine ⟨PTB_Fw (PTB_Fr_wk F2 (by decide) (by decide)),
        fun t _ => by simp only; rw [F2.2.1 _ (by decide)], ?_, by simp only at *; omega⟩
      rw [if_neg hAA]
      exact PTB_WinRel_congr R2 rfl rfl rfl rfl
  apply PTB_Sp.seq
  rcases st with _ | ⟨w, S, q⟩
  · obtain ⟨a6, a7, aX⟩ := hR
    apply PTB_Sp.ifEq_ne hCW (by decide) (by decide) (by rw [g16]; omega)
      (by rw [g1O, PTB_bQ1]; omega) (by rw [g16, a6, g1O]; norm_num)
    intro w3 hw3
    apply PTB_Sp.skip
    exact LAST _ (PTB_Fw (PTB_Fr_refl g1 _ _)) (by simp only; rw [t41, if_pos (by simp [hA])])
      (by simp only; omega)
  · obtain ⟨a6, a7, aX, aS, ab⟩ := hR
    apply PTB_Sp.ifEq_eq hCW (by decide) (by decide) (by rw [g16]; omega)
      (by rw [g1O, PTB_bQ1]; omega) (by rw [g16, a6, g1O])
    intro w3 hw3
    by_cases hlt : owner e < w
    · apply PTB_Sp.ite_t hCW (by decide) (by decide)
        (by simp only; rw [t31]; exact PTB_bQ_small M (hownb e) (by omega))
        (by simp only; rw [g17]; omega)
        (by simp only; rw [t31, g17, a7]; exact_mod_cast hlt)
      intro w4 hw4
      apply PTB_Sp.skip
      exact LAST _ (PTB_Fw (PTB_Fr_refl g1 _ _))
        (by simp only; rw [t41, if_pos (by simp [hA, hlt])]) (by simp only at *; omega)
    · apply PTB_Sp.ite_f hCW (by decide) (by decide)
        (by simp only; rw [t31]; exact PTB_bQ_small M (hownb e) (by omega))
        (by simp only; rw [g17]; omega)
        (by simp only; rw [t31, g17, a7]; exact_mod_cast hlt)
      intro w4 hw4
      apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega)
      intro w5 hw5
      exact LAST _ (PTB_Fs (by decide) (PTB_Fw (PTB_Fr_refl g1 _ _)))
        (by simp only [P47.upd, if_true]; rw [if_neg (by simp [hA, hlt])])
        (by simp only at *; omega)

def PTB_L2Regs : List ℕ :=
  [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 15, 16, 18, 22, 23, 26, 27, 28, 30, 31]

set_option maxHeartbeats 4000000 in
theorem PTB_loop2 (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (g0 : HS)
    (hc : Ctx L n g0) (hown : OwnArr g0 owner) (hld : LeadArr g0 owner) (ω : Split k)
    (hW : SplitArr g0 bW2 owner ω) (j : Bool) (hj : g0.ar bSV 3 = if j then 1 else 0)
    (B : ℚ) (hB : 0 < B) (hBr : g0.sc rB = B) (V : ℚ) (hV : g0.sc qT5 = V) (hV0 : 0 < V)
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M)
    (hVb : bitSizeQ V ≤ M + 1) (hO : OK O owner σ) (hcd : CDok n O)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (hJ : g0.sc qJ = 0) (hR0 : PTB_WinRel M g0 (none : Option (Fin k × Finset (Fin n) × ℚ))) :
    PTB_Sp L O (.loop qJ rN PTB_B2) g0 (fun g' => Frame g0 g' PTB_L2Regs [bU, bDD, bSS, bX2, bSV] ∧
      (∀ t, t ≠ 2 → g'.ar bSV t = g0.ar bSV t) ∧ PTB_WinRel M g' (winR O owner B j ω V) ∧
      g'.w ≤ g0.w + (M + 1000) ^ 10) := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  have X58 : (M + 1000) ^ 5 ≤ (M + 1000) ^ 8 := PTB_pow_mono M (by norm_num)
  have X57 : 20 * (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := PTB_absorb M (c := 20) 5 (by norm_num)
  have X68 : (M + 1000) ^ 6 ≤ (M + 1000) ^ 8 := PTB_pow_mono M (by norm_num)
  apply PTB_Sp.loopUp n hCW hM (by decide) (by decide)
    (fun m g => Frame g0 g PTB_L2Regs [bU, bDD, bSS, bX2, bSV] ∧
      (∀ t, t ≠ 2 → g.ar bSV t = g0.ar bSV t) ∧
      PTB_WinRel M g (((List.finRange n).take m).foldl (PTB_wstep O owner B j ω V) none) ∧
      g.w ≤ g0.w + m * (2 * (M + 1000) ^ 8))
    ⟨PTB_Fr_refl g0 _ _, fun _ _ => rfl, by simpa using hR0, by simp⟩ hJ hc.hn
  · intro jj hjj g ⟨fg, sg, Rg, wg⟩ hgj hgn w1 hw1
    set e : Fin n := ⟨jj, hjj⟩ with he
    have cg : Ctx L n g := PTB_Ctx_of hc fg (by decide) (by decide) (by decide)
    have ldg : LeadArr g owner := fun e' => by rw [fg.2.1 _ (by decide)]; exact hld e'
    have Wg : SplitArr g bW2 owner ω := fun e' => by rw [fg.2.1 _ (by decide)]; exact hW e'
    have owng : OwnArr g owner := PTB_Own_of hown fg (by decide)
    have Bg : g.sc rB = B := by rw [fg.1 _ (by decide)]; exact hBr
    have Vg : g.sc qT5 = V := by rw [fg.1 _ (by decide)]; exact hV
    have jg : g.ar bSV 3 = if j then 1 else 0 := by rw [sg 3 (by decide)]; exact hj
    have hstep : ((List.finRange n).take (jj + 1)).foldl (PTB_wstep O owner B j ω V) none =
        PTB_wstep O owner B j ω V (((List.finRange n).take jj).foldl (PTB_wstep O owner B j ω V) none) e :=
      PTB_fold_take _ _ jj hjj
    set st := ((List.finRange n).take jj).foldl (PTB_wstep O owner B j ω V) none with hstdef
    unfold PTB_B2; simp only [seqs]
    apply PTB_Sp.seq
    refine (PTB_skel L O owner ω PTB_B2in { g with w := w1 } (PTB_Ctx_w cg w1)
      (fun e' => ldg e') (fun e' => Wg e') M hM hCW jj hjj hgj rONE (Or.inr rfl) true
      (by simp only; rw [cg.h1]; simp)
      (fun g2 => Frame g g2 PTB_B2Regs [bU, bDD, bSS, bX2, bSV] ∧
        (∀ t, t ≠ 2 → g2.ar bSV t = g.ar bSV t) ∧
        PTB_WinRel M g2 (PTB_wstep O owner B j ω V st e) ∧
        g2.w ≤ g.w + (M + 1000) ^ 8 + 15 * (M + 1000) ^ 5) ?_ ?_).mono ?_
    · intro hn g' f' w'
      refine ⟨PTB_Fr_wk f' (by decide) (by decide), fun t _ => by rw [f'.2.1 _ (by decide)], ?_,
        by simp only at w'; omega⟩
      rw [PTB_wstep, if_neg (fun h => hn ⟨h.1, h.2.1⟩)]
      exact PTB_WinRel_congr Rg (f'.1 _ (by decide)) (f'.1 _ (by decide)) (f'.2.1 _ (by decide))
        (by rw [f'.2.1 _ (by decide)])
    · intro hl hw g1 f1 w1'
      have c1 : Ctx L n g1 := PTB_Ctx_of cg f1 (by decide) (by decide) (by decide)
      have own1 : OwnArr g1 owner := PTB_Own_of owng f1 (by decide)
      have B1 : g1.sc rB = B := by rw [f1.1 _ (by decide)]; exact Bg
      have J1 : g1.sc qJ = ((e : ℕ) : ℚ) := by rw [f1.1 _ (by decide)]; exact hgj
      have V1 : g1.sc qT5 = V := by rw [f1.1 _ (by decide)]; exact Vg
      have j1 : g1.ar bSV 3 = if j then 1 else 0 := by rw [f1.2.1 _ (by decide)]; exact jg
      have R1 : PTB_WinRel M g1 st := PTB_WinRel_congr Rg (f1.1 _ (by decide)) (f1.1 _ (by decide))
        (f1.2.1 _ (by decide)) (by rw [f1.2.1 _ (by decide)])
      refine (PTB_B2in_spec L O owner g1 c1 own1 B hB B1 j j1 V V1 hV0 M σ hσ hM hCW hBb hVb hO hcd
        hownb e J1 st R1).mono ?_
      rintro g2 ⟨f2, s2, R2, w2⟩
      refine ⟨PTB_Fr_trans (PTB_Fr_wk f1 (by decide) (by decide)) f2 (by decide) (by decide),
        fun t ht => by rw [s2 t ht, f1.2.1 _ (by decide)], ?_, by simp only at w1'; omega⟩
      unfold PTB_wstep
      by_cases hA : st.elim true (fun x => decide (owner e < x.1)) = true
      · rw [if_pos hA] at R2; rw [if_pos ⟨hl, hw, hA⟩]; exact R2
      · rw [if_neg hA] at R2; rw [if_neg (fun h => hA h.2.2)]; exact R2
    · intro g1 H1
      apply PTB_Sp.seq
      refine H1.mono ?_
      rintro g2 ⟨f2, s2, R2, w2⟩
      have J2 : g2.sc qJ = (jj : ℚ) := by rw [f2.1 _ (by decide)]; exact hgj
      have O2 : g2.sc rONE = 1 := by rw [f2.1 _ (by decide)]; exact cg.h1
      have bj : bitSizeQ ((jj : ℚ)) ≤ M + 1 := by have := PTB_bQ_nat_le jj; omega
      have bj1 : bitSizeQ ((jj : ℚ) + 1) ≤ M + 2 := by
        have := PTB_bQ_nat_le (jj + 1); push_cast at this; omega
      apply PTB_Sp.add hCW (by decide) (by decide) (by decide) (by rw [J2]; omega)
        (by rw [O2, PTB_bQ1]; omega) (by rw [J2, O2]; omega)
      intro w3 hw3
      refine ⟨by simp [P47.upd, J2, O2], ?_, ?_, fun t ht => ?_, ?_, ?_⟩
      · simp only [P47.upd, if_neg (show rN ≠ qJ by decide)]
        rw [f2.1 _ (by decide)]; exact hgn
      · have F2 : Frame g0 g2 PTB_L2Regs [bU, bDD, bSS, bX2, bSV] :=
          PTB_Fr_trans fg f2 (by decide) (by decide)
        repeat (first | exact F2 | apply PTB_Fs (by decide) | apply PTB_Fw)
      · show g2.ar bSV t = _; rw [s2 t ht]; exact sg t ht
      · rw [hstep]
        exact PTB_WinRel_congr R2 (by simp [P47.upd]) (by simp [P47.upd]) rfl rfl
      · simp only at *
        have e1 : (jj + 1) * (2 * (M + 1000) ^ 8) =
            jj * (2 * (M + 1000) ^ 8) + 2 * (M + 1000) ^ 8 := by ring
        omega
  · intro g ⟨fg, sg, Rg, wg⟩ hgj hgn w1 hw1
    refine ⟨fg, sg, by rw [PTB_winR_eq, ← PTB_fold_all]; exact Rg, ?_⟩
    have : n * (2 * (M + 1000) ^ 8) ≤ 2 * (M + 1000) ^ 9 := PTB_absorbN' M 2 8 hM
    have h3 : 3 * (M + 1000) ^ 9 ≤ (M + 1000) ^ 10 := PTB_absorb M (c := 3) 9 (by norm_num)
    have h5 : (M + 1000) ^ 5 ≤ (M + 1000) ^ 9 := PTB_pow_mono M (by omega)
    simp only at *
    omega

set_option maxHeartbeats 4000000 in
theorem PTB_final (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (ω : Split k) (j : Bool) (B : ℚ) (R Dd : ℕ) (M : ℕ) (hM : n ≤ M)
    (hCW : L.CW ≤ 100 * M + 1000) (g : HS)
    (fg : Frame h g brRegs [bU, bDD, bSS, bT, bX2, bSV])
    (Rg : PTB_WinRel M g (outBR O owner B R Dd ω j))
    (wg : g.w ≤ h.w + 2 * (M + 1000) ^ (R + 14)) :
    PTB_Sp L O (seqs [.const rT1 4, .st bSV rT1 qT6, .const rT1 5, .st bSV rT1 qT7]) g
      (fun h' => SetArr h' bX2 (allocB O owner B R Dd ω j) ∧
        h'.ar bSV 4 = (if outBR O owner B R Dd ω j = none then 0 else 1) ∧
        (∀ w S q, outBR O owner B R Dd ω j = some (w, S, q) →
          h'.ar bSV 5 = ((w : ℕ) : ℚ) ∧ h'.ar bSV 2 = q) ∧
        Frame h h' brRegs [bU, bDD, bSS, bT, bX2, bSV] ∧
        h'.w ≤ h.w + (M + 1000) ^ (R + 15)) := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  obtain ⟨b6, b7⟩ := PTB_WinRel_bits Rg
  have b4 : bitSizeQ ((4 : ℕ) : ℚ) ≤ 9 := PTB_bQ_lit 4 (by norm_num)
  have b5 : bitSizeQ ((5 : ℕ) : ℚ) ≤ 9 := PTB_bQ_lit 5 (by norm_num)
  simp only [Nat.cast_ofNat] at b4 b5
  simp only [seqs]
  apply PTB_Sp.seq; apply PTB_Sp.const hCW (by decide) (by omega); intro w1 hw1
  apply PTB_Sp.seq
  apply PTB_Sp.st 4 hCW (by decide) (by decide) (by decide) (by simp [P47.upd]) (by omega)
    (by simp only [P47.upd, if_neg (show qT6 ≠ rT1 by decide)]; omega)
  intro w2 hw2
  apply PTB_Sp.seq; apply PTB_Sp.const hCW (by decide) (by omega); intro w3 hw3
  apply PTB_Sp.st 5 hCW (by decide) (by decide) (by decide) (by simp [P47.upd]) (by omega)
    (by simp only [P47.upd, if_neg (show qT7 ≠ rT1 by decide)]; omega)
  intro w4 hw4
  have hX : ∀ e : ℕ, (upd2 (upd2 g.ar bSV 4 (P47.upd g.sc rT1 4 qT6)) bSV 5
      (P47.upd (P47.upd g.sc rT1 4) rT1 5 qT7)) bX2 e = g.ar bX2 e := by
    intro e; simp [upd2]
  refine ⟨fun e => ?_, ?_, fun w S q hout => ?_, ?_, ?_⟩
  · show (upd2 (upd2 g.ar bSV 4 (P47.upd g.sc rT1 4 qT6)) bSV 5
      (P47.upd (P47.upd g.sc rT1 4) rT1 5 qT7)) bX2 e = _
    rw [hX]
    unfold allocB
    rcases hout : outBR O owner B R Dd ω j with _ | ⟨w, S, q⟩
    · rw [hout] at Rg; exact Rg.2.2 e
    · rw [hout] at Rg; exact Rg.2.2.1 e
  · show (upd2 (upd2 g.ar bSV 4 (P47.upd g.sc rT1 4 qT6)) bSV 5
      (P47.upd (P47.upd g.sc rT1 4) rT1 5 qT7)) bSV 4 = _
    simp only [upd2, P47.upd, show (4 : ℕ) ≠ 5 by decide, and_false, if_false, true_and, if_true,
      show qT6 ≠ rT1 by decide]
    rcases hout : outBR O owner B R Dd ω j with _ | ⟨w, S, q⟩
    · rw [hout] at Rg; rw [Rg.1]; simp
    · rw [hout] at Rg; rw [Rg.1]; simp
  · rw [hout] at Rg
    obtain ⟨a6, a7, aX, aS, ab⟩ := Rg
    refine ⟨?_, ?_⟩
    · show (upd2 (upd2 g.ar bSV 4 (P47.upd g.sc rT1 4 qT6)) bSV 5
        (P47.upd (P47.upd g.sc rT1 4) rT1 5 qT7)) bSV 5 = _
      simp only [upd2, P47.upd, true_and, if_true, show qT7 ≠ rT1 by decide, if_false]
      exact a7
    · show (upd2 (upd2 g.ar bSV 4 (P47.upd g.sc rT1 4 qT6)) bSV 5
        (P47.upd (P47.upd g.sc rT1 4) rT1 5 qT7)) bSV 2 = _
      simp only [upd2, true_and, show (2 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 4 by decide, if_false]
      exact aS
  · repeat (first | exact fg | apply PTB_Fs (by decide) | apply PTB_Fa (by decide) | apply PTB_Fw)
  · simp only at *
    have h5 : (M + 1000) ^ 6 ≤ (M + 1000) ^ (R + 14) := PTB_pow_mono M (by omega)
    have h56 : 10 * (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := PTB_absorb M (c := 10) 5 (by norm_num)
    have h3 : 3 * (M + 1000) ^ (R + 14) ≤ (M + 1000) ^ (R + 15) :=
      PTB_absorb M (c := 3) (R + 14) (by norm_num)
    omega

set_option maxHeartbeats 4000000 in
theorem partB_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (hld : LeadArr h owner) (ω : Split k) (j : Bool)
    (hW : SplitArr h bW2 owner ω) (hj : h.ar bSV 3 = if j then 1 else 0)
    (B : ℚ) (hB : 0 < B) (hBr : h.sc rB = B) (R Dd : ℕ) (hDd : 0 < Dd)
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hR : R ≤ M) (hD : Dd ≤ M)
    (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M) (hO : OK O owner σ) (hcd : CDok n O)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O (partB R Dd) h h' ∧ SetArr h' bX2 (allocB O owner B R Dd ω j) ∧
      h'.ar bSV 4 = (if outBR O owner B R Dd ω j = none then 0 else 1) ∧
      (∀ w S q, outBR O owner B R Dd ω j = some (w, S, q) →
        h'.ar bSV 5 = ((w : ℕ) : ℚ) ∧ h'.ar bSV 2 = q) ∧
      Frame h h' brRegs [bU, bDD, bSS, bT, bX2, bSV] ∧
      h'.w ≤ h.w + (M + 1000) ^ (R + 15) := by
  have hN := hc.hN
  have X4 := PTB_X4 M
  have X3 : (M + 1000) ^ 3 ≤ (M + 1000) ^ 5 := PTB_pow_mono M (by norm_num)
  have X56 : 20 * (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := PTB_absorb M (c := 20) 5 (by norm_num)
  have X6 : (M + 1000) ^ 6 ≤ (M + 1000) ^ 10 := PTB_pow_mono M (by norm_num)
  have X10 : 2 * (M + 1000) ^ 10 ≤ (M + 1000) ^ 11 := PTB_absorb M (c := 2) 10 (by norm_num)
  have X11 : (M + 1000) ^ 11 ≤ (M + 1000) ^ (R + 14) := PTB_pow_mono M (by omega)
  show PTB_Sp L O (partB R Dd) h (fun h' => SetArr h' bX2 (allocB O owner B R Dd ω j) ∧
      h'.ar bSV 4 = (if outBR O owner B R Dd ω j = none then 0 else 1) ∧
      (∀ w S q, outBR O owner B R Dd ω j = some (w, S, q) →
        h'.ar bSV 5 = ((w : ℕ) : ℚ) ∧ h'.ar bSV 2 = q) ∧
      Frame h h' brRegs [bU, bDD, bSS, bT, bX2, bSV] ∧
      h'.w ≤ h.w + (M + 1000) ^ (R + 15))
  rw [PTB_partB_eq]; simp only [seqs]
  apply PTB_Sp.seq; apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega); intro wa hwa
  apply PTB_Sp.seq; apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega); intro wb hwb
  refine PTB_Sp.pre (fun g0 => Frame h g0 [26, 29] [] ∧ g0.sc qJ = 0 ∧ g0.sc qT5 = 0 ∧
      g0.w ≤ h.w + 2 * (M + 1000) ^ 5) ?_ ?_
  · refine ⟨?_, by simp [P47.upd], by simp [P47.upd], by simp only at *; omega⟩
    repeat (first | exact PTB_Fr_refl h _ _ | apply PTB_Fs (by decide) | apply PTB_Fw)
  rintro g0 ⟨f0, J0, q0, w0⟩
  have c0 : Ctx L n g0 := PTB_Ctx_of hc f0 (by decide) (by decide) (by decide)
  have own0 : OwnArr g0 owner := PTB_Own_of hown f0 (by decide)
  have ld0 : LeadArr g0 owner := fun e => by rw [f0.2.1 _ (by decide)]; exact hld e
  have W0 : SplitArr g0 bW2 owner ω := fun e => by rw [f0.2.1 _ (by decide)]; exact hW e
  have B0 : g0.sc rB = B := by rw [f0.1 _ (by decide)]; exact hBr
  apply PTB_Sp.seq
  refine (PTB_loop1 L O owner g0 c0 own0 ld0 ω W0 B hB B0 R Dd hDd M σ hσ hM hR hD hCW hBb hO hcd
    hownb J0 q0).mono ?_
  rintro g1 ⟨f1, v1, b1, w1⟩
  have F1 : Frame h g1 PTB_L1Regs [bU, bSS, bDD] :=
    PTB_Fr_trans (PTB_Fr_wk f0 (by decide) (by decide)) f1 (by decide) (by decide)
  set V := ValB O owner B R Dd ω with hVdef
  apply PTB_Sp.seq; apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega); intro wc hwc
  apply PTB_Sp.seq; apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega); intro wd hwd
  refine PTB_Sp.pre (fun g2 => Frame h g2 (PTB_L1Regs ++ [30, 31]) [bU, bSS, bDD] ∧
      g2.sc qT5 = V ∧ bitSizeQ (g2.sc qT5) ≤ M + 1 ∧ g2.sc qT6 = 0 ∧ g2.sc qT7 = 0 ∧
      g2.w ≤ h.w + 4 * (M + 1000) ^ 5 + (M + 1000) ^ (R + 14)) ?_ ?_
  · refine ⟨?_, by simp [P47.upd, v1], by simp [P47.upd]; exact b1, by simp [P47.upd],
      by simp [P47.upd], by simp only at *; omega⟩
    have F1' : Frame h g1 (PTB_L1Regs ++ [30, 31]) [bU, bSS, bDD] :=
      PTB_Fr_wk F1 (by decide) (by decide)
    repeat (first | exact F1' | apply PTB_Fs (by decide) | apply PTB_Fw)
  rintro g2 ⟨f2, v2, b2, t62, t72, w2⟩
  have c2 : Ctx L n g2 := PTB_Ctx_of hc f2 (by decide) (by decide) (by decide)
  obtain ⟨g3, r3, z3, f3, -, -, w3⟩ := zeroArr_spec L O g2 c2 bX2 (by decide) M hM hCW
  apply PTB_Sp.seq
  refine ⟨g3, r3, ?_⟩
  have F3 : Frame h g3 (PTB_L1Regs ++ [30, 31]) [bU, bSS, bDD, bX2] :=
    PTB_Fr_trans (PTB_Fr_wk f2 (by decide) (by decide)) f3 (by decide) (by decide)
  have c3 : Ctx L n g3 := PTB_Ctx_of hc F3 (by decide) (by decide) (by decide)
  have v3 : g3.sc qT5 = V := by rw [f3.1 _ (by decide)]; exact v2
  have t63 : g3.sc qT6 = 0 := by rw [f3.1 _ (by decide)]; exact t62
  have t73 : g3.sc qT7 = 0 := by rw [f3.1 _ (by decide)]; exact t72
  have bV : bitSizeQ V ≤ M + 1 := by rw [← v2]; exact b2
  apply PTB_Sp.seq
  by_cases hV0 : 0 < V
  · apply PTB_Sp.ite_t hCW (by decide) (by decide) (by rw [c3.h0, PTB_bQ0]; omega)
      (by rw [v3]; omega) (by rw [c3.h0, v3]; exact hV0)
    intro we hwe
    apply PTB_Sp.seq
    apply PTB_Sp.const hCW (by decide) (by rw [PTB_bQ0]; omega)
    intro wf hwf
    refine PTB_Sp.pre (fun g4 => Frame h g4 (PTB_L1Regs ++ [30, 31]) [bU, bSS, bDD, bX2] ∧
        g4.sc qJ = 0 ∧ g4.sc qT5 = V ∧
        PTB_WinRel M g4 (none : Option (Fin k × Finset (Fin n) × ℚ)) ∧
        g4.w ≤ h.w + 7 * (M + 1000) ^ 5 + (M + 1000) ^ (R + 14)) ?_ ?_
    · refine ⟨?_, by simp [P47.upd], by simp [P47.upd, v3],
        ⟨by simp [P47.upd, t63], by simp [P47.upd, t73], z3⟩, by simp only at *; omega⟩
      repeat (first | exact F3 | apply PTB_Fs (by decide) | apply PTB_Fw)
    rintro g4 ⟨f4, J4, V4, R4, w4⟩
    have c4 : Ctx L n g4 := PTB_Ctx_of hc f4 (by decide) (by decide) (by decide)
    have own4 : OwnArr g4 owner := PTB_Own_of hown f4 (by decide)
    have ld4 : LeadArr g4 owner := fun e => by rw [f4.2.1 _ (by decide)]; exact hld e
    have W4 : SplitArr g4 bW2 owner ω := fun e => by rw [f4.2.1 _ (by decide)]; exact hW e
    have B4 : g4.sc rB = B := by rw [f4.1 _ (by decide)]; exact hBr
    have j4 : g4.ar bSV 3 = if j then 1 else 0 := by rw [f4.2.1 _ (by decide)]; exact hj
    refine (PTB_loop2 L O owner g4 c4 own4 ld4 ω W4 j j4 B hB B4 V V4 hV0 M σ hσ hM hCW hBb bV hO hcd
      hownb J4 R4).mono ?_
    rintro g5 ⟨f5, s5, R5, w5⟩
    refine PTB_final L O owner h hc ω j B R Dd M hM hCW g5
      (PTB_Fr_trans (PTB_Fr_wk f4 (by decide) (by decide)) f5 (by decide) (by decide)) ?_
      (by omega)
    rw [outBR, if_pos hV0]; exact R5
  · apply PTB_Sp.ite_f hCW (by decide) (by decide) (by rw [c3.h0, PTB_bQ0]; omega)
      (by rw [v3]; omega) (by rw [c3.h0, v3]; exact hV0)
    intro we hwe
    apply PTB_Sp.skip
    refine PTB_final L O owner h hc ω j B R Dd M hM hCW { g3 with w := we }
      (PTB_Fw (PTB_Fr_wk F3 (by decide) (by decide))) ?_ (by simp only at *; omega)
    rw [outBR, if_neg hV0]
    exact ⟨t63, t73, z3⟩

end P511


def MBFM511_C5_marker : ℕ := 0


