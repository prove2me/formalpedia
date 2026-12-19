-- Prove2me | Definitions.hex_14.hex_ad.Def_MBFM511_C4
-- name    : MBFM511_C4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T05:31:38.056049+00:00
-- url     : https://prove2.me/theorems/14adbab0-998a-5212-a272-68cfb979f169
-- title:
--   Theorem 5.11 program library (C4)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 5.11 mechanism (Multidimensional Budget-Feasible Mechanism Design, Sections 5 and 8). It contains the modified XOS-Gen mechanism with an approximate $V_1$ (universal budget feasibility and the value bound), the $(2+\varepsilon)$-approximation of $V^*(A)$ for superadditive costs and monotone XOS valuations (enumeration of small sets plus a constrained-demand sweep), the high-level program realizing the mixture, and the correctness, work bounds and output law of each program stage. It builds on the Theorem 4.7 library `MBFM47_C7` and is consumed by the proof of `MultidimBFM.theorem_5_11_v3_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Neogi–Pashkovich–Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.11 and Section 8.1 (polynomial-time implementation)

import Definitions.hex_38.hex_69.Def_MBFM511_C3

set_option autoImplicit false

namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47

theorem PTA_size_mul (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

theorem PTA_size_add (x y : ℕ) : Nat.size (x + y) ≤ max (Nat.size x) (Nat.size y) + 1 := by
  rw [Nat.size_le, pow_succ]
  have h1 := Nat.lt_size_self x; have h2 := Nat.lt_size_self y
  have h3 : 2 ^ Nat.size x ≤ 2 ^ max (Nat.size x) (Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h4 : 2 ^ Nat.size y ≤ 2 ^ max (Nat.size x) (Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega

theorem PTA_bQ_frac (q : ℚ) (a : ℤ) (b : ℕ) (hb : 0 < b) (hq : q = (a : ℚ) / (b : ℚ)) :
    bitSizeQ q ≤ Nat.size a.natAbs + Nat.size b := by
  have hq' : q = Rat.divInt a b := by rw [hq, Rat.divInt_eq_div]; push_cast; rfl
  unfold bitSizeQ
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 : q.num ∣ a := hq' ▸ Rat.num_dvd a hb0
  have h2 : (q.den : ℤ) ∣ (b : ℤ) := hq' ▸ Rat.den_dvd a b
  have h3 : q.num.natAbs ≤ a.natAbs := by
    rcases eq_or_ne a 0 with ha | ha
    · subst ha; have : q = 0 := by rw [hq]; simp
      subst this; simp
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr h1)
  have h4 : q.den ≤ b := Nat.le_of_dvd hb (by exact_mod_cast h2)
  exact Nat.add_le_add (Nat.size_le_size h3) (Nat.size_le_size h4)

theorem PTA_bQ_mul (a b : ℚ) : bitSizeQ (a * b) ≤ bitSizeQ a + bitSizeQ b := by
  have := PTA_bQ_frac (a * b) (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos) (by
    push_cast
    rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den])
  rw [Int.natAbs_mul] at this
  have := PTA_size_mul a.num.natAbs b.num.natAbs
  have := PTA_size_mul a.den b.den
  unfold bitSizeQ at *; omega

theorem PTA_bQ_inv (a : ℚ) : bitSizeQ a⁻¹ ≤ bitSizeQ a := by
  have hb : bitSizeQ a = Nat.size a.num.natAbs + Nat.size a.den := rfl
  rw [hb]
  have e : a⁻¹ = (a.den : ℚ) / (a.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a]
    rw [inv_div]
  rcases lt_trichotomy a.num 0 with h | h | h
  · have := PTA_bQ_frac a⁻¹ (-(a.den : ℤ)) (a.num.natAbs) (by omega) (by
      have : ((a.num.natAbs : ℕ) : ℚ) = -(a.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
      rw [this, e]; push_cast; simp [neg_div, div_neg])
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at this; omega
  · have : a = 0 := Rat.zero_of_num_zero h
    subst this; simp [bitSizeQ]
  · have := PTA_bQ_frac a⁻¹ ((a.den : ℤ)) (a.num.natAbs) (by omega) (by
      have : ((a.num.natAbs : ℕ) : ℚ) = (a.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast h)]
      rw [this, e]; push_cast; rfl)
    simp only [Int.natAbs_natCast] at this; omega

theorem PTA_bQ_div (a b : ℚ) : bitSizeQ (a / b) ≤ bitSizeQ a + bitSizeQ b := by
  rw [div_eq_mul_inv]; have := PTA_bQ_mul a b⁻¹; have := PTA_bQ_inv b; omega

theorem PTA_bQ_add (a b : ℚ) : bitSizeQ (a + b) ≤ 2 * (bitSizeQ a + bitSizeQ b) + 1 := by
  have := PTA_bQ_frac (a + b) (a.num * b.den + b.num * a.den) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos) (by
    push_cast
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    have : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
    have : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
    field_simp)
  have h1 : (a.num * b.den + b.num * a.den).natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
    have := Int.natAbs_add_le (a.num * b.den) (b.num * a.den)
    simp [Int.natAbs_mul] at this; exact this
  have := Nat.size_le_size h1
  have := PTA_size_add (a.num.natAbs * b.den) (b.num.natAbs * a.den)
  have := PTA_size_mul a.num.natAbs b.den
  have := PTA_size_mul b.num.natAbs a.den
  have := PTA_size_mul a.den b.den
  unfold bitSizeQ at *; omega

theorem PTA_bQ_neg (a : ℚ) : bitSizeQ (-a) = bitSizeQ a := by
  simp [bitSizeQ]

theorem PTA_bQ_sub (a b : ℚ) : bitSizeQ (a - b) ≤ 2 * (bitSizeQ a + bitSizeQ b) + 1 := by
  rw [sub_eq_add_neg]; have := PTA_bQ_add a (-b); rw [PTA_bQ_neg] at this; exact this

theorem PTA_bQ_nat (j : ℕ) : bitSizeQ (j : ℚ) = Nat.size j + 1 := by
  simp [bitSizeQ]

theorem PTA_bQ_nat_le (j : ℕ) : bitSizeQ (j : ℚ) ≤ j + 1 := by
  rw [PTA_bQ_nat]; have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := j)); omega

theorem PTA_bQ_zero : bitSizeQ (0 : ℚ) = 1 := by simp [bitSizeQ]
theorem PTA_bQ_one : bitSizeQ (1 : ℚ) = 2 := by simp [bitSizeQ]
theorem PTA_bQ_two : bitSizeQ (2 : ℚ) = 3 := by
  have := PTA_bQ_nat 2; simp at this; rw [this]; decide

theorem PTA_ixOf (j : ℕ) : ixOf (j : ℚ) = some j := by
  simp [ixOf]

theorem PTA_b01 (P : Prop) [Decidable P] : bitSizeQ (if P then (1 : ℚ) else 0) ≤ 2 := by
  split_ifs <;> simp [bitSizeQ]

theorem PTA_bj {j M : ℕ} (h : j ≤ M) : bitSizeQ (j : ℚ) ≤ M + 1 := by
  have := PTA_bQ_nat_le j; omega

theorem PTA_bj1 {j M : ℕ} (h : j < M) : bitSizeQ ((j : ℚ) + 1) ≤ M + 1 := by
  have := PTA_bQ_nat_le (j + 1); push_cast at this; omega

theorem PTA_pw (X : ℕ) (hX : 1000 ≤ X) (a b : ℕ) (hab : a < b) : 1000 * X ^ a ≤ X ^ b := by
  have : X ^ b = X ^ a * X ^ (b - a) := by rw [← pow_add]; congr 1; omega
  rw [this]
  have : X ≤ X ^ (b - a) := Nat.le_self_pow (by omega) X
  calc 1000 * X ^ a ≤ X * X ^ a := Nat.mul_le_mul_right _ hX
    _ ≤ X ^ (b - a) * X ^ a := Nat.mul_le_mul_right _ this
    _ = X ^ a * X ^ (b - a) := by ring

theorem PTA_pw1 (X : ℕ) (hX : 1000 ≤ X) (b : ℕ) (hb : 2 ≤ b) : 1000 * X ≤ X ^ b := by
  have := PTA_pw X hX 1 b (by omega); rwa [pow_one] at this

def PTA_bumpW (h : HS) (d : ℕ) : HS := { h with w := h.w + d }

def PTA_tC (L : Lay) (h : HS) (x y : ℕ) : ℕ := L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)

theorem PTA_fr_refl (h : HS) (R A : List ℕ) : Frame h h R A :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem PTA_fr_trans {a b c : HS} {R A R' A' : List ℕ} (F1 : Frame a b R A) (F2 : Frame b c R' A')
    (hR : ∀ x ∈ R', x ∈ R) (hA : ∀ o ∈ A', o ∈ A) : Frame a c R A := by
  obtain ⟨s1, a1, o1, l1⟩ := F1; obtain ⟨s2, a2, o2, l2⟩ := F2
  refine ⟨fun j hj => ?_, fun o ho => ?_, by rw [o2, o1], by rw [l2, l1]⟩
  · rw [s2 j (fun h => hj (hR j h)), s1 j hj]
  · rw [a2 o (fun h => ho (hA o h)), a1 o ho]

theorem PTA_fr_mono {a b : HS} {R A R' A' : List ℕ} (F : Frame a b R' A')
    (hR : ∀ x ∈ R', x ∈ R) (hA : ∀ o ∈ A', o ∈ A) : Frame a b R A :=
  PTA_fr_trans (PTA_fr_refl a R A) F hR hA

theorem PTA_fr_bump (h : HS) (d : ℕ) (R A : List ℕ) : Frame h (PTA_bumpW h d) R A :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem PTA_fr_testW (L : Lay) (h : HS) (x y : ℕ) (R A : List ℕ) : Frame h (testW L h x y) R A :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem PTA_testW_w (L : Lay) (h : HS) (x y : ℕ) : (testW L h x y).w = h.w + PTA_tC L h x y := rfl

theorem PTA_ctx_fr {L : Lay} {n : ℕ} {a b : HS} {R A : List ℕ} (F : Frame a b R A)
    (h1 : rN ∉ R) (h2 : rONE ∉ R) (h3 : rZERO ∉ R) (hc : Ctx L n a) : Ctx L n b :=
  ⟨by rw [F.1 _ h1, hc.hn], by rw [F.1 _ h2, hc.h1], by rw [F.1 _ h3, hc.h0], hc.hN⟩

theorem PTA_own_fr {n k : ℕ} {owner : Fin n → Fin k} {a b : HS} {R A : List ℕ} (F : Frame a b R A)
    (h1 : aOWN ∉ A) (hc : OwnArr a owner) : OwnArr b owner :=
  fun e => by rw [F.2.1 _ h1]; exact hc e

theorem PTA_ld_fr {n k : ℕ} {owner : Fin n → Fin k} {a b : HS} {R A : List ℕ} (F : Frame a b R A)
    (h1 : aLD ∉ A) (hc : LeadArr a owner) : LeadArr b owner :=
  fun e => by rw [F.2.1 _ h1]; exact hc e

theorem PTA_split_fr {n k : ℕ} {owner : Fin n → Fin k} {ω : Split k} {o : ℕ} {a b : HS}
    {R A : List ℕ} (F : Frame a b R A) (h1 : o ∉ A) (hc : SplitArr a o owner ω) :
    SplitArr b o owner ω :=
  fun e => by rw [F.2.1 _ h1]; exact hc e

theorem PTA_set_fr {n : ℕ} {S : Finset (Fin n)} {o : ℕ} {a b : HS}
    {R A : List ℕ} (F : Frame a b R A) (h1 : o ∉ A) (hc : SetArr a o S) : SetArr b o S :=
  fun e => by rw [F.2.1 _ h1]; exact hc e

section Prim
variable {L : Lay} {O : Oracle}

theorem PTA_const (h : HS) (x : ℕ) (q : ℚ) (hx : x < 32) :
    ∃ h', Runs L O (.const x q) h h' ∧ Frame h h' [x] [] ∧ h'.sc x = q ∧
      h'.w = h.w + (20 + bitSizeQ q) :=
  ⟨{ h with sc := P47.upd h.sc x q, w := h.w + (20 + bitSizeQ q) }, ⟨1, by simp only [exe, hx, if_true]⟩,
    ⟨fun j hj => by simp only [P47.upd]; rw [if_neg (by simpa using hj)], fun _ _ => rfl, rfl, rfl⟩,
    by simp [P47.upd], rfl⟩

theorem PTA_add (h : HS) (x y z : ℕ) (hx : x < 32) (hy : y < 32) (hz : z < 32) :
    ∃ h', Runs L O (.add x y z) h h' ∧ Frame h h' [x] [] ∧ h'.sc x = h.sc y + h.sc z ∧
      h'.w = h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y + h.sc z)) :=
  ⟨{ h with sc := P47.upd h.sc x (h.sc y + h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y + h.sc z)) }, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩,
    ⟨fun j hj => by simp only [P47.upd]; rw [if_neg (by simpa using hj)], fun _ _ => rfl, rfl, rfl⟩,
    by simp [P47.upd], rfl⟩

theorem PTA_sub (h : HS) (x y z : ℕ) (hx : x < 32) (hy : y < 32) (hz : z < 32) :
    ∃ h', Runs L O (.sub x y z) h h' ∧ Frame h h' [x] [] ∧ h'.sc x = h.sc y - h.sc z ∧
      h'.w = h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y - h.sc z)) :=
  ⟨{ h with sc := P47.upd h.sc x (h.sc y - h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y - h.sc z)) }, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩,
    ⟨fun j hj => by simp only [P47.upd]; rw [if_neg (by simpa using hj)], fun _ _ => rfl, rfl, rfl⟩,
    by simp [P47.upd], rfl⟩

theorem PTA_mul (h : HS) (x y z : ℕ) (hx : x < 32) (hy : y < 32) (hz : z < 32) :
    ∃ h', Runs L O (.mul x y z) h h' ∧ Frame h h' [x] [] ∧ h'.sc x = h.sc y * h.sc z ∧
      h'.w = h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y * h.sc z)) :=
  ⟨{ h with sc := P47.upd h.sc x (h.sc y * h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y * h.sc z)) }, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩,
    ⟨fun j hj => by simp only [P47.upd]; rw [if_neg (by simpa using hj)], fun _ _ => rfl, rfl, rfl⟩,
    by simp [P47.upd], rfl⟩

theorem PTA_div (h : HS) (x y z : ℕ) (hx : x < 32) (hy : y < 32) (hz : z < 32) :
    ∃ h', Runs L O (.div x y z) h h' ∧ Frame h h' [x] [] ∧ h'.sc x = h.sc y / h.sc z ∧
      h'.w = h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y / h.sc z)) :=
  ⟨{ h with sc := P47.upd h.sc x (h.sc y / h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y / h.sc z)) }, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩,
    ⟨fun j hj => by simp only [P47.upd]; rw [if_neg (by simpa using hj)], fun _ _ => rfl, rfl, rfl⟩,
    by simp [P47.upd], rfl⟩

theorem PTA_ld (h : HS) (x o i j : ℕ) (hx : x < 32) (ho : o < 16) (hi : i < 32)
    (hj : h.sc i = (j : ℚ)) (hjN : j < L.N) :
    ∃ h', Runs L O (.ld x o i) h h' ∧ Frame h h' [x] [] ∧ h'.sc x = h.ar o j ∧
      h'.w = h.w + (L.CW + bitSizeQ (h.ar o j)) :=
  ⟨{ h with sc := P47.upd h.sc x (h.ar o j), w := h.w + (L.CW + bitSizeQ (h.ar o j)) }, ⟨1, by simp only [exe, hx, ho, hi, and_self, if_true, hj, PTA_ixOf, hjN]⟩,
    ⟨fun j hj => by simp only [P47.upd]; rw [if_neg (by simpa using hj)], fun _ _ => rfl, rfl, rfl⟩,
    by simp [P47.upd], rfl⟩

theorem PTA_st (h : HS) (o i x j : ℕ) (hx : x < 32) (ho : o < 16) (hi : i < 32)
    (hj : h.sc i = (j : ℚ)) (hjN : j < L.N) :
    ∃ h', Runs L O (.st o i x) h h' ∧ Frame h h' [] [o] ∧ h'.ar o j = h.sc x ∧
      (∀ i', i' ≠ j → h'.ar o i' = h.ar o i') ∧
      h'.w = h.w + (L.CW + bitSizeQ (h.sc x)) :=
  ⟨{ h with ar := upd2 h.ar o j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }, ⟨1, by simp only [exe, hx, ho, hi, and_self, if_true, hj, PTA_ixOf, hjN]⟩,
    ⟨fun _ _ => rfl, fun o' ho' => by
      funext t; simp only [upd2]; rw [if_neg (by intro hh; exact ho' (by simp [hh.1]))], rfl, rfl⟩,
    by simp [upd2], fun i' hi' => by simp [upd2, hi'], rfl⟩

theorem PTA_ifEq_eq {x y : ℕ} {s t : St} {h h' : HS} (hx : x < 32) (hy : y < 32)
    (he : h.sc x = h.sc y) (H : Runs L O s (PTA_bumpW h (2 * PTA_tC L h x y)) h') :
    Runs L O (ifEq x y s t) h h' := by
  unfold ifEq
  refine Runs.ite_f hx hy (by rw [he]; exact lt_irrefl _) (Runs.ite_f hy hx ?_ ?_)
  · simp [testW, he]
  · have e : testW L (testW L h x y) y x = PTA_bumpW h (2 * PTA_tC L h x y) := by
      simp only [testW, PTA_bumpW, PTA_tC, he]; congr 1; ring
    rw [e]; exact H

theorem PTA_ifEq_ne {x y : ℕ} {s t : St} {h : HS} (hx : x < 32) (hy : y < 32)
    (he : h.sc x ≠ h.sc y) :
    ∃ d, d ≤ 2 * PTA_tC L h x y ∧ ∀ h', Runs L O t (PTA_bumpW h d) h' → Runs L O (ifEq x y s t) h h' := by
  unfold ifEq
  rcases lt_or_gt_of_ne he with hl | hl
  · exact ⟨PTA_tC L h x y, by omega, fun h' H => Runs.ite_t hx hy hl H⟩
  · refine ⟨2 * PTA_tC L h x y, le_rfl, fun h' H => ?_⟩
    refine Runs.ite_f hx hy (not_lt.mpr hl.le) (Runs.ite_t hy hx (by simpa [testW] using hl) ?_)
    have e : testW L (testW L h x y) y x = PTA_bumpW h (2 * PTA_tC L h x y) := by
      simp only [testW, PTA_bumpW, PTA_tC]; congr 1; ring
    rw [e]; exact H

end Prim

def PTA_Sp (L : Lay) (O : Oracle) (S : St) (h : HS) (Q : HS → Prop) : Prop :=
  ∃ h', Runs L O S h h' ∧ Q h'

theorem PTA_forUp {L : Lay} {O : Oracle} {i bnd : ℕ} {body : St} {h0 : HS} {Q : HS → Prop}
    (N : ℕ) (hi : i < 32) (hb : bnd < 32) (hib : i ≠ bnd)
    (hi1 : i ≠ rONE) (hN : h0.sc bnd = (N : ℚ)) (h1 : h0.sc rONE = 1) (I : ℕ → HS → Prop)
    (hI0 : I 0 { h0 with sc := P47.upd h0.sc i 0, w := h0.w + (20 + bitSizeQ 0) })
    (hstep : ∀ j < N, ∀ h, I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) → h.sc rONE = 1 →
      PTA_Sp L O body (PTA_bumpW h (PTA_tC L h i bnd)) (fun h1 => h1.sc i = (j : ℚ) ∧
        h1.sc bnd = (N : ℚ) ∧ h1.sc rONE = 1 ∧ I (j + 1) { h1 with sc := P47.upd h1.sc i ((j : ℚ) + 1), w := h1.w + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) }))
    (hQ : ∀ h, I N h → h.sc i = (N : ℚ) → h.sc bnd = (N : ℚ) → h.sc rONE = 1 →
      Q (PTA_bumpW h (PTA_tC L h i bnd))) :
    PTA_Sp L O (P47.forUp i bnd body) h0 Q := by
  unfold P47.forUp
  have key : ∀ m j h, j + m = N → I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      h.sc rONE = 1 → PTA_Sp L O (.loop i bnd (.seq body (.add i i rONE))) h Q := by
    intro m
    induction m with
    | zero =>
      intro j h hj hI hi' hb' h1'
      simp only [Nat.add_zero] at hj; subst hj
      exact ⟨_, Runs.loop_exit hi hb (by rw [hi', hb']; exact lt_irrefl _), hQ h hI hi' hb' h1'⟩
    | succ m ih =>
      intro j h hj hI hi' hb' h1'
      have hjN : j < N := by omega
      have hc : h.sc i < h.sc bnd := by rw [hi', hb']; exact_mod_cast hjN
      obtain ⟨h1, r1, hi1', hb1, h11, hI1⟩ := hstep j hjN h hI hi' hb' h1'
      have hadd : Runs L O (.add i i rONE) h1 { h1 with sc := P47.upd h1.sc i ((j : ℚ) + 1), w := h1.w + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) } := by
        refine ⟨1, ?_⟩
        simp only [exe, arith, hi, show rONE < 32 by decide, and_self, if_true, hi1', h11,
          PTA_bQ_one]
      have hne : ∀ q : ℚ, P47.upd h1.sc i q bnd = h1.sc bnd := fun q => by simp [P47.upd, Ne.symm hib]
      have hne1 : ∀ q : ℚ, P47.upd h1.sc i q rONE = h1.sc rONE := fun q => by simp [P47.upd, Ne.symm hi1]
      obtain ⟨hf, rf, qf⟩ := ih (j + 1) _ (by omega) hI1 (by simp [P47.upd]) (by simp only [hne, hb1])
        (by simp only [hne1, h11])
      exact ⟨hf, Runs.loop_step hi hb hc (Runs.seq r1 hadd) rf, qf⟩
  have hne : P47.upd h0.sc i 0 bnd = h0.sc bnd := by simp [P47.upd, Ne.symm hib]
  have hne1 : P47.upd h0.sc i 0 rONE = h0.sc rONE := by simp [P47.upd, Ne.symm hi1]
  obtain ⟨hf, rf, qf⟩ := key N 0 _ (by omega) hI0 (by simp [P47.upd]) (by simp only [hne, hN])
    (by simp only [hne1, h1])
  exact ⟨hf, Runs.seq ⟨1, by simp only [exe, hi, if_true]⟩ rf, qf⟩

theorem PTA_loopUp {L : Lay} {O : Oracle} {i bnd : ℕ} {body : St} {h0 : HS} {Q : HS → Prop}
    (N : ℕ) (hi : i < 32) (hb : bnd < 32)
    (I : ℕ → HS → Prop) (hI0 : I 0 h0) (h0i : h0.sc i = 0) (h0b : h0.sc bnd = (N : ℚ))
    (hstep : ∀ j < N, ∀ h, I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      PTA_Sp L O body (PTA_bumpW h (PTA_tC L h i bnd)) (fun h1 => h1.sc i = (j : ℚ) + 1 ∧
        h1.sc bnd = (N : ℚ) ∧ I (j + 1) h1))
    (hQ : ∀ h, I N h → h.sc i = (N : ℚ) → h.sc bnd = (N : ℚ) → Q (PTA_bumpW h (PTA_tC L h i bnd))) :
    PTA_Sp L O (.loop i bnd body) h0 Q := by
  have key : ∀ m j h, j + m = N → I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      PTA_Sp L O (.loop i bnd body) h Q := by
    intro m
    induction m with
    | zero =>
      intro j h hj hI hi' hb'
      simp only [Nat.add_zero] at hj; subst hj
      exact ⟨_, Runs.loop_exit hi hb (by rw [hi', hb']; exact lt_irrefl _), hQ h hI hi' hb'⟩
    | succ m ih =>
      intro j h hj hI hi' hb'
      have hjN : j < N := by omega
      have hc : h.sc i < h.sc bnd := by rw [hi', hb']; exact_mod_cast hjN
      obtain ⟨h1, r1, hi1, hb1, hI1⟩ := hstep j hjN h hI hi' hb'
      obtain ⟨hf, rf, qf⟩ := ih (j + 1) h1 (by omega) hI1 (by rw [hi1]; push_cast; ring) hb1
      exact ⟨hf, Runs.loop_step hi hb hc r1 rf, qf⟩
  exact key N 0 h0 (by omega) hI0 (by simp [h0i]) h0b

theorem PTA_fill (L : Lay) (O : Oracle) {n : ℕ} (M : ℕ) (hnM : n ≤ M) (o : ℕ) (body : St)
    (regs : List ℕ) (hrE : rE ∉ regs) (hrN : rN ∉ regs) (hr1 : rONE ∉ regs) (f : Fin n → ℚ)
    (C : ℕ) (h : HS) (hc : Ctx L n h)
    (hb : ∀ e : Fin n, ∀ h1, Frame h h1 (rE :: regs) [o] → h1.sc rE = ((e : ℕ) : ℚ) →
      ∃ h2, Runs L O body h1 h2 ∧ h2.ar o e = f e ∧ (∀ i, i ≠ (e : ℕ) → h2.ar o i = h1.ar o i) ∧
        Frame h1 h2 regs [o] ∧ h2.w ≤ h1.w + C) :
    ∃ h', Runs L O (P47.forUp rE rN body) h h' ∧ (∀ e : Fin n, h'.ar o e = f e) ∧
      Frame h h' (rE :: regs) [o] ∧ h'.w ≤ h.w + (n + 1) * (C + L.CW + 4 * M + 50) := by
  obtain ⟨hn, h1, h0, hN⟩ := hc
  have hR : ∀ x ∈ regs, x ∈ rE :: regs := fun x hx => List.mem_cons_of_mem _ hx
  have hA : ∀ x ∈ ([o] : List ℕ), x ∈ [o] := fun x hx => hx
  apply PTA_forUp n (by decide) (by decide) (by decide) (by decide) hn h1
    (fun j h' => Frame h h' (rE :: regs) [o] ∧ (∀ e : Fin n, (e : ℕ) < j → h'.ar o e = f e) ∧
      h'.w ≤ h.w + 21 + j * (C + L.CW + 4 * M + 50))
  · refine ⟨⟨fun x hx => ?_, fun _ _ => rfl, rfl, rfl⟩, fun e he => absurd he (by omega), ?_⟩
    · simp only [P47.upd]; rw [if_neg (fun hh => hx (by simp [hh]))]
    · simp [PTA_bQ_zero]
  · intro j hj h' hI hj' hN' h1'
    obtain ⟨F, hset, hw⟩ := hI
    obtain ⟨h2, r2, v2, o2, F2, w2⟩ := hb ⟨j, hj⟩ (PTA_bumpW h' (PTA_tC L h' rE rN))
      (PTA_fr_trans F (PTA_fr_bump _ _ [] []) (by simp) (by simp)) (by simpa [PTA_bumpW] using hj')
    have hb1 := PTA_bj (M := M) (j := j) (by omega)
    have hb2 := PTA_bj1 (M := M) (j := j) (by omega)
    have hbn := PTA_bj (M := M) (j := n) (by omega)
    refine ⟨h2, r2, by rw [F2.1 _ hrE]; exact hj', by rw [F2.1 _ hrN]; exact hN',
      by rw [F2.1 _ hr1]; exact h1', ?_, ?_, ?_⟩
    · refine PTA_fr_trans (PTA_fr_trans F (PTA_fr_trans (PTA_fr_bump _ _ regs [o]) F2 (fun x hx => hx) hA)
        hR hA) (R' := [rE]) (A' := []) ⟨fun x hx => ?_, fun _ _ => rfl, rfl, rfl⟩ (by simp) (by simp)
      show P47.upd h2.sc rE _ x = h2.sc x
      simp only [P47.upd]; rw [if_neg (fun hh => hx (by simp [hh]))]
    · intro e he
      show h2.ar o e = f e
      by_cases hej : (e : ℕ) = j
      · have : e = ⟨j, hj⟩ := Fin.ext hej
        subst this; exact v2
      · rw [o2 _ hej]; exact hset e (by omega)
    · show h2.w + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) ≤ _
      have : h2.w ≤ h'.w + PTA_tC L h' rE rN + C := by simpa [PTA_bumpW] using w2
      unfold PTA_tC at this; rw [hj', hN'] at this
      rw [add_mul, one_mul]; omega
  · intro h' hI hi hb' _
    obtain ⟨F, hset, hw⟩ := hI
    refine ⟨fun e => hset e e.2, PTA_fr_trans F (PTA_fr_bump _ _ [] []) (by simp) (by simp), ?_⟩
    show h'.w + PTA_tC L h' rE rN ≤ _
    have hbn := PTA_bj (M := M) (j := n) (by omega)
    unfold PTA_tC; rw [hi, hb']
    rw [add_mul, one_mul]; omega

theorem PTA_polyF (M n CW : ℕ) (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000) :
    (n + 1) * (6 * CW + 6 * M + 100 + CW + 4 * M + 50) ≤ (M + 1000) ^ 3 := by
  obtain ⟨X, hX⟩ : ∃ X, X = M + 1000 := ⟨_, rfl⟩
  rw [← hX]
  have hX1 : 1000 ≤ X := by omega
  have t1 : (n + 1) * (6 * CW + 6 * M + 100 + CW + 4 * M + 50) ≤ X * (710 * X) :=
    Nat.mul_le_mul (by omega) (by omega)
  have := PTA_pw X hX1 2 3 (by norm_num)
  have e : X * (710 * X) = 710 * X ^ 2 := by ring
  omega

section Fills
variable (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k)

theorem PTA_fillU1 (ω : Split k) (M : ℕ) (hnM : n ≤ M) (h : HS) (hc : Ctx L n h)
    (hW : SplitArr h bW1 owner ω) :
    ∃ h', Runs L O (forUp rE rN (seqs [.ld rT1 bW1 rE, .sub rT1 rONE rT1, .st bU rE rT1])) h h' ∧
      SetArr h' bU (U1 owner ω) ∧ Frame h h' [rE, rT1] [bU] ∧
      h'.w ≤ h.w + (n + 1) * (6 * L.CW + 6 * M + 100 + L.CW + 4 * M + 50) := by
  have hN := hc.hN
  obtain ⟨h', r, v, F, w⟩ := PTA_fill L O M hnM bU _ [rT1] (by decide) (by decide) (by decide)
    (fun e => if e ∈ U1 owner ω then 1 else 0) (6 * L.CW + 6 * M + 100) h hc (by
    intro e h1 F hE
    have x1 : h1.ar bW1 e = if ω (owner e) then 1 else 0 := by
      rw [F.2.1 _ (by decide)]; exact hW e
    have o1 : h1.sc rONE = 1 := by rw [F.1 _ (by decide)]; exact hc.h1
    obtain ⟨a1, r1, f1, v1, w1⟩ := PTA_ld (L := L) (O := O) h1 rT1 bW1 rE e (by decide) (by decide)
      (by decide) hE (by omega)
    obtain ⟨a2, r2, f2, v2, w2⟩ := PTA_sub (L := L) (O := O) a1 rT1 rONE rT1 (by decide) (by decide)
      (by decide)
    obtain ⟨a3, r3, f3, v3, o3, w3⟩ := PTA_st (L := L) (O := O) a2 bU rE rT1 e (by decide)
      (by decide) (by decide) (by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact hE) (by omega)
    have a1o : a1.sc rONE = 1 := by rw [f1.1 _ (by decide)]; exact o1
    have val : a2.sc rT1 = if e ∈ U1 owner ω then 1 else 0 := by
      rw [v2, a1o, v1, x1]; cases hw : ω (owner e) <;> simp [U1, hw]
    refine ⟨a3, Runs.seq r1 (Runs.seq r2 r3), by rw [v3, val], fun i hi => ?_, ?_, ?_⟩
    · rw [o3 i hi, f2.2.1 _ (by simp), f1.2.1 _ (by simp)]
    · exact PTA_fr_trans (PTA_fr_trans (PTA_fr_mono f1 (by decide) (by decide)) f2 (by decide)
        (by decide)) f3 (by decide) (by decide)
    · have b1 : bitSizeQ (h1.ar bW1 e) ≤ 2 := by rw [x1]; exact PTA_b01 _
      have b2 : bitSizeQ (a2.sc rT1) ≤ 2 := by rw [val]; exact PTA_b01 _
      have b3 : bitSizeQ (a1.sc rT1) ≤ 2 := by rw [v1]; exact b1
      have b4 : bitSizeQ (a1.sc rONE - a1.sc rT1) ≤ 2 := by rw [← v2]; exact b2
      rw [a1o] at b4
      rw [a1o, PTA_bQ_one] at w2
      omega)
  exact ⟨h', r, v, F, w⟩

theorem PTA_fillU2 (ω : Split k) (M : ℕ) (hnM : n ≤ M) (h : HS) (hc : Ctx L n h)
    (hW : SplitArr h bW1 owner ω) :
    ∃ h', Runs L O (forUp rE rN (seqs [.ld rT1 bW1 rE, .st bU rE rT1])) h h' ∧
      SetArr h' bU (U2 owner ω) ∧ Frame h h' [rE, rT1] [bU] ∧
      h'.w ≤ h.w + (n + 1) * (6 * L.CW + 6 * M + 100 + L.CW + 4 * M + 50) := by
  have hN := hc.hN
  obtain ⟨h', r, v, F, w⟩ := PTA_fill L O M hnM bU _ [rT1] (by decide) (by decide) (by decide)
    (fun e => if e ∈ U2 owner ω then 1 else 0) (6 * L.CW + 6 * M + 100) h hc (by
    intro e h1 F hE
    have x1 : h1.ar bW1 e = if ω (owner e) then 1 else 0 := by
      rw [F.2.1 _ (by decide)]; exact hW e
    obtain ⟨a1, r1, f1, v1, w1⟩ := PTA_ld (L := L) (O := O) h1 rT1 bW1 rE e (by decide) (by decide)
      (by decide) hE (by omega)
    obtain ⟨a3, r3, f3, v3, o3, w3⟩ := PTA_st (L := L) (O := O) a1 bU rE rT1 e (by decide)
      (by decide) (by decide) (by rw [f1.1 _ (by decide)]; exact hE) (by omega)
    have val : a1.sc rT1 = if e ∈ U2 owner ω then 1 else 0 := by
      rw [v1, x1]; cases hw : ω (owner e) <;> simp [U2, hw]
    refine ⟨a3, Runs.seq r1 r3, by rw [v3, val], fun i hi => ?_, ?_, ?_⟩
    · rw [o3 i hi, f1.2.1 _ (by simp)]
    · exact PTA_fr_trans (PTA_fr_mono f1 (by decide) (by decide)) f3 (by decide) (by decide)
    · have b1 : bitSizeQ (h1.ar bW1 e) ≤ 2 := by rw [x1]; exact PTA_b01 _
      have b2 : bitSizeQ (a1.sc rT1) ≤ 2 := by rw [val]; exact PTA_b01 _
      omega)
  exact ⟨h', r, v, F, w⟩

theorem PTA_fillT (M : ℕ) (hnM : n ≤ M) (h : HS) (hc : Ctx L n h) (hown : OwnArr h owner)
    (D : Finset (Fin n)) (hX : SetArr h bX1 D) (i : Fin k) (hT3 : h.sc qT3 = ((i : ℕ) : ℚ))
    (hib : bitSizeQ ((i : ℕ) : ℚ) ≤ M)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O (forUp rE rN (seqs [.ld rT1 bX1 rE, .ld rT2 aOWN rE,
        ifEq rT2 qT3 .skip (.const rT1 0), .st bT rE rT1])) h h' ∧
      SetArr h' bT (D ∩ G owner i) ∧ Frame h h' [rE, rT1, rT2] [bT] ∧
      h'.w ≤ h.w + (n + 1) * (6 * L.CW + 6 * M + 100 + L.CW + 4 * M + 50) := by
  have hN := hc.hN
  obtain ⟨h', r, v, F, w⟩ := PTA_fill L O M hnM bT _ [rT1, rT2] (by decide) (by decide) (by decide)
    (fun e => if e ∈ D ∩ G owner i then 1 else 0) (6 * L.CW + 6 * M + 100) h hc (by
    intro e h1 F hE
    have x1 : h1.ar bX1 e = if e ∈ D then 1 else 0 := by
      rw [F.2.1 _ (by decide)]; exact hX e
    have ow : h1.ar aOWN e = ((owner e : ℕ) : ℚ) := by rw [F.2.1 _ (by decide)]; exact hown e
    have t3 : h1.sc qT3 = ((i : ℕ) : ℚ) := by rw [F.1 _ (by decide)]; exact hT3
    obtain ⟨a1, r1, f1, v1, w1⟩ := PTA_ld (L := L) (O := O) h1 rT1 bX1 rE e (by decide) (by decide)
      (by decide) hE (by omega)
    obtain ⟨a2, r2, f2, v2, w2⟩ := PTA_ld (L := L) (O := O) a1 rT2 aOWN rE e (by decide) (by decide)
      (by decide) (by rw [f1.1 _ (by decide)]; exact hE) (by omega)
    have a2T3 : a2.sc qT3 = ((i : ℕ) : ℚ) := by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact t3
    have a2T2 : a2.sc rT2 = ((owner e : ℕ) : ℚ) := by rw [v2, f1.2.1 _ (by simp)]; exact ow
    have a2T1 : a2.sc rT1 = if e ∈ D then 1 else 0 := by rw [f2.1 _ (by decide), v1, x1]
    have a2E : a2.sc rE = ((e : ℕ) : ℚ) := by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact hE
    have tc : PTA_tC L a2 rT2 qT3 ≤ L.CW + 2 * M := by
      unfold PTA_tC; rw [a2T2, a2T3]; have := hownb e; omega
    have b1 : bitSizeQ (h1.ar bX1 e) ≤ 2 := by rw [x1]; exact PTA_b01 _
    have b2 : bitSizeQ (h1.ar aOWN e) ≤ M := by rw [ow]; exact hownb e
    rw [f1.2.1 _ (by simp)] at w2
    have F12 : Frame h1 a2 [rT1, rT2] [bT] :=
      PTA_fr_trans (PTA_fr_mono f1 (by decide) (by decide)) f2 (by decide) (by decide)
    by_cases hoi : owner e = i
    · have r3 := PTA_ifEq_eq (L := L) (O := O) (x := rT2) (y := qT3) (h := a2) (s := .skip) (t := .const rT1 0) (by decide)
        (by decide) (by rw [a2T2, a2T3, hoi]) Runs.skip
      obtain ⟨a4, r4, f4, v4, o4, w4⟩ := PTA_st (L := L) (O := O)
        (PTA_bumpW a2 (2 * PTA_tC L a2 rT2 qT3)) bT rE rT1 e (by decide) (by decide) (by decide)
        a2E (by omega)
      have val : (PTA_bumpW a2 (2 * PTA_tC L a2 rT2 qT3)).sc rT1 = if e ∈ D ∩ G owner i then 1 else 0 := by
        show a2.sc rT1 = _
        rw [a2T1]; simp [G, hoi]
      refine ⟨a4, Runs.seq r1 (Runs.seq r2 (Runs.seq r3 r4)), by rw [v4, val], fun j hj => ?_, ?_, ?_⟩
      · rw [o4 j hj]; show a2.ar bT j = _; rw [f2.2.1 _ (by simp), f1.2.1 _ (by simp)]
      · exact PTA_fr_trans (PTA_fr_trans F12 (PTA_fr_bump _ _ [] []) (by decide) (by decide)) f4
          (by decide) (by decide)
      · have b3 : bitSizeQ ((PTA_bumpW a2 (2 * PTA_tC L a2 rT2 qT3)).sc rT1) ≤ 2 := by
          rw [val]; exact PTA_b01 _
        have : (PTA_bumpW a2 (2 * PTA_tC L a2 rT2 qT3)).w = a2.w + 2 * PTA_tC L a2 rT2 qT3 := rfl
        omega
    · have hne : a2.sc rT2 ≠ a2.sc qT3 := by
        rw [a2T2, a2T3]; intro hh; apply hoi; exact Fin.ext (by exact_mod_cast hh)
      obtain ⟨d, hd, hr⟩ := PTA_ifEq_ne (L := L) (O := O) (s := .skip) (t := .const rT1 0)
        (by decide) (by decide) hne
      obtain ⟨a3, r3, f3, v3, w3⟩ := PTA_const (L := L) (O := O) (PTA_bumpW a2 d) rT1 0 (by decide)
      obtain ⟨a4, r4, f4, v4, o4, w4⟩ := PTA_st (L := L) (O := O) a3 bT rE rT1 e (by decide)
        (by decide) (by decide) (by rw [f3.1 _ (by decide)]; exact a2E) (by omega)
      have val : a3.sc rT1 = if e ∈ D ∩ G owner i then 1 else 0 := by
        rw [v3]; simp [G, hoi]
      refine ⟨a4, Runs.seq r1 (Runs.seq r2 (Runs.seq (hr a3 r3) r4)), by rw [v4, val],
        fun j hj => ?_, ?_, ?_⟩
      · rw [o4 j hj, f3.2.1 _ (by simp)]; show a2.ar bT j = _
        rw [f2.2.1 _ (by simp), f1.2.1 _ (by simp)]
      · exact PTA_fr_trans (PTA_fr_trans (PTA_fr_trans F12 (PTA_fr_bump _ _ [] []) (by decide)
          (by decide)) f3 (by decide) (by decide)) f4 (by decide) (by decide)
      · have b3 : bitSizeQ (a3.sc rT1) ≤ 2 := by rw [val]; exact PTA_b01 _
        have : (PTA_bumpW a2 d).w = a2.w + d := rfl
        rw [PTA_bQ_zero] at w3
        omega)
  exact ⟨h', r, v, F, w⟩

theorem PTA_fillUG (ω : Split k) (M : ℕ) (hnM : n ≤ M) (h : HS) (hc : Ctx L n h)
    (hown : OwnArr h owner) (hW : SplitArr h bW1 owner ω) (i : Fin k)
    (hT3 : h.sc qT3 = ((i : ℕ) : ℚ)) (hib : bitSizeQ ((i : ℕ) : ℚ) ≤ M)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O (forUp rE rN (seqs [.ld rT1 bW1 rE, .ld rT2 aOWN rE,
        ifEq rT2 qT3 (.const rT1 0) .skip, .st bU rE rT1])) h h' ∧
      SetArr h' bU (U2 owner ω \ G owner i) ∧ Frame h h' [rE, rT1, rT2] [bU] ∧
      h'.w ≤ h.w + (n + 1) * (6 * L.CW + 6 * M + 100 + L.CW + 4 * M + 50) := by
  have hN := hc.hN
  obtain ⟨h', r, v, F, w⟩ := PTA_fill L O M hnM bU _ [rT1, rT2] (by decide) (by decide) (by decide)
    (fun e => if e ∈ U2 owner ω \ G owner i then 1 else 0) (6 * L.CW + 6 * M + 100) h hc (by
    intro e h1 F hE
    have x1 : h1.ar bW1 e = if ω (owner e) then 1 else 0 := by
      rw [F.2.1 _ (by decide)]; exact hW e
    have ow : h1.ar aOWN e = ((owner e : ℕ) : ℚ) := by rw [F.2.1 _ (by decide)]; exact hown e
    have t3 : h1.sc qT3 = ((i : ℕ) : ℚ) := by rw [F.1 _ (by decide)]; exact hT3
    obtain ⟨a1, r1, f1, v1, w1⟩ := PTA_ld (L := L) (O := O) h1 rT1 bW1 rE e (by decide) (by decide)
      (by decide) hE (by omega)
    obtain ⟨a2, r2, f2, v2, w2⟩ := PTA_ld (L := L) (O := O) a1 rT2 aOWN rE e (by decide) (by decide)
      (by decide) (by rw [f1.1 _ (by decide)]; exact hE) (by omega)
    have a2T3 : a2.sc qT3 = ((i : ℕ) : ℚ) := by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact t3
    have a2T2 : a2.sc rT2 = ((owner e : ℕ) : ℚ) := by rw [v2, f1.2.1 _ (by simp)]; exact ow
    have a2T1 : a2.sc rT1 = if ω (owner e) then 1 else 0 := by rw [f2.1 _ (by decide), v1, x1]
    have a2E : a2.sc rE = ((e : ℕ) : ℚ) := by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact hE
    have tc : PTA_tC L a2 rT2 qT3 ≤ L.CW + 2 * M := by
      unfold PTA_tC; rw [a2T2, a2T3]; have := hownb e; omega
    have b1 : bitSizeQ (h1.ar bW1 e) ≤ 2 := by rw [x1]; exact PTA_b01 _
    have b2 : bitSizeQ (h1.ar aOWN e) ≤ M := by rw [ow]; exact hownb e
    rw [f1.2.1 _ (by simp)] at w2
    have F12 : Frame h1 a2 [rT1, rT2] [bU] :=
      PTA_fr_trans (PTA_fr_mono f1 (by decide) (by decide)) f2 (by decide) (by decide)
    by_cases hoi : owner e = i
    · have heq : a2.sc rT2 = a2.sc qT3 := by rw [a2T2, a2T3, hoi]
      obtain ⟨a3, r3, f3, v3, w3⟩ := PTA_const (L := L) (O := O)
        (PTA_bumpW a2 (2 * PTA_tC L a2 rT2 qT3)) rT1 0 (by decide)
      obtain ⟨a4, r4, f4, v4, o4, w4⟩ := PTA_st (L := L) (O := O) a3 bU rE rT1 e (by decide)
        (by decide) (by decide) (by rw [f3.1 _ (by decide)]; exact a2E) (by omega)
      have val : a3.sc rT1 = if e ∈ U2 owner ω \ G owner i then 1 else 0 := by
        rw [v3]; simp [G, hoi]
      refine ⟨a4, Runs.seq r1 (Runs.seq r2 (Runs.seq (PTA_ifEq_eq (t := .skip) (by decide) (by decide) heq r3) r4)), by rw [v4, val],
        fun j hj => ?_, ?_, ?_⟩
      · rw [o4 j hj, f3.2.1 _ (by simp)]; show a2.ar bU j = _
        rw [f2.2.1 _ (by simp), f1.2.1 _ (by simp)]
      · exact PTA_fr_trans (PTA_fr_trans (PTA_fr_trans F12 (PTA_fr_bump _ _ [] []) (by decide)
          (by decide)) f3 (by decide) (by decide)) f4 (by decide) (by decide)
      · have b3 : bitSizeQ (a3.sc rT1) ≤ 2 := by rw [val]; exact PTA_b01 _
        have : (PTA_bumpW a2 (2 * PTA_tC L a2 rT2 qT3)).w = a2.w + 2 * PTA_tC L a2 rT2 qT3 := rfl
        rw [PTA_bQ_zero] at w3
        omega
    · have hne : a2.sc rT2 ≠ a2.sc qT3 := by
        rw [a2T2, a2T3]; intro hh; apply hoi; exact Fin.ext (by exact_mod_cast hh)
      obtain ⟨d, hd, hr⟩ := PTA_ifEq_ne (L := L) (O := O) (s := .const rT1 0) (t := .skip)
        (by decide) (by decide) hne
      obtain ⟨a4, r4, f4, v4, o4, w4⟩ := PTA_st (L := L) (O := O) (PTA_bumpW a2 d) bU rE rT1 e
        (by decide) (by decide) (by decide) a2E (by omega)
      have val : (PTA_bumpW a2 d).sc rT1 = if e ∈ U2 owner ω \ G owner i then 1 else 0 := by
        show a2.sc rT1 = _
        rw [a2T1]; cases hw : ω (owner e) <;> simp [G, U2, hoi, hw]
      refine ⟨a4, Runs.seq r1 (Runs.seq r2 (Runs.seq (hr _ Runs.skip) r4)), by rw [v4, val],
        fun j hj => ?_, ?_, ?_⟩
      · rw [o4 j hj]; show a2.ar bU j = _
        rw [f2.2.1 _ (by simp), f1.2.1 _ (by simp)]
      · exact PTA_fr_trans (PTA_fr_trans F12 (PTA_fr_bump _ _ [] []) (by decide)
          (by decide)) f4 (by decide) (by decide)
      · have b3 : bitSizeQ ((PTA_bumpW a2 d).sc rT1) ≤ 2 := by rw [val]; exact PTA_b01 _
        have : (PTA_bumpW a2 d).w = a2.w + d := rfl
        omega)
  exact ⟨h', r, v, F, w⟩

end Fills

def PTA_THEN : St := seqs [
  .ld qT3 aOWN qI,
  forUp rE rN (seqs [.ld rT1 bX1 rE, .ld rT2 aOWN rE, ifEq rT2 qT3 .skip (.const rT1 0),
    .st bT rE rT1]),
  evalC bT, .add qT4 rCD rZERO,
  forUp rE rN (seqs [.ld rT1 bW1 rE, .ld rT2 aOWN rE, ifEq rT2 qT3 (.const rT1 0) .skip,
    .st bU rE rT1]),
  cdq, evalV bDD, evalC bDD, .mul rT1 qKAP rCD, .sub rT1 rVD rT1,
  .sub rT1 qT5 rT1, .div rT1 rT1 qKAP, .add rT1 rT1 qT4, .st bPA qI rT1]

def PTA_pv (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (ω : Split k) (κ V : ℚ)
    (D : Finset (Fin n)) (i : Fin k) : ℚ :=
  costTot O owner (D ∩ G owner i) +
    (objQ O owner κ D - objQ O owner κ (ansCD O κ V (U2 owner ω \ G owner i))) / κ

theorem PTA_ansCD (O : Oracle) {n : ℕ} (κ V : ℚ) (A D : Finset (Fin n))
    (hD : O (3 :: κ :: V :: encSet A) = encSet D) : ansCD O κ V A = D := by
  ext e
  simp only [ansCD, hD, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold encSet
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem PTA_valQ (O : Oracle) {n : ℕ} (S : Finset (Fin n)) (r : ℚ) (hr : O (1 :: encSet S) = [r]) :
    valQ O S = r := by
  simp [valQ, hr]

theorem PTA_cost_ok {n k : ℕ} {O : Oracle} {owner : Fin n → Fin k} {σ M : ℕ} (hO : OK O owner σ)
    (hσ : σ ≤ M) : ∀ (i : Fin k) (S : Finset (Fin n)), ∃ r : ℚ,
      O (2 :: ((i : ℕ) : ℚ) :: encSet S) = [r] ∧ bitSizeQ r ≤ M := by
  intro i S
  obtain ⟨r, h1, h2⟩ := hO.cost i S
  exact ⟨r, h1, h2.trans hσ⟩

set_option maxHeartbeats 1000000 in
theorem PTA_then (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (ω : Split k)
    (M σ : ℕ) (hσ : σ ≤ M) (hnM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hO : OK O owner σ)
    (hcd : CDok n O) (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (κ V : ℚ) (hκ0 : 0 < κ) (hV0 : 0 ≤ V) (hκb : bitSizeQ κ ≤ 5 * M + 1) (hVb : bitSizeQ V ≤ M + 3)
    (D : Finset (Fin n)) (h : HS) (hc : Ctx L n h) (hown : OwnArr h owner)
    (hW : SplitArr h bW1 owner ω) (hX : SetArr h bX1 D) (hK : h.sc qKAP = κ) (hVr : h.sc qVAL = V)
    (hT5 : h.sc qT5 = objQ O owner κ D) (hT5b : bitSizeQ (objQ O owner κ D) ≤ 6 * (M + 1000) ^ 3)
    (e : Fin n) (hI : h.sc qI = ((e : ℕ) : ℚ)) :
    ∃ h', Runs L O PTA_THEN h h' ∧ h'.ar bPA e = PTA_pv O owner ω κ V D (owner e) ∧
      (∀ i, i ≠ (e : ℕ) → h'.ar bPA i = h.ar bPA i) ∧
      Frame h h' [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, qT3, qT4] [bT, bU, bDD, bPA] ∧
      h'.w ≤ h.w + 4 * (M + 1000) ^ 6 := by
  have hN := hc.hN
  have hcost := PTA_cost_ok hO hσ
  have pF := PTA_polyF M n L.CW hnM hCW
  have p13 := PTA_pw1 (M + 1000) (by omega) 3 (by norm_num)
  have p34 := PTA_pw (M + 1000) (by omega) 3 4 (by norm_num)
  have p45 := PTA_pw (M + 1000) (by omega) 4 5 (by norm_num)
  have p56 := PTA_pw (M + 1000) (by omega) 5 6 (by norm_num)

  obtain ⟨a1, r1, f1, v1, w1⟩ := PTA_ld (L := L) (O := O) h qT3 aOWN qI e (by decide) (by decide)
    (by decide) hI (by omega)
  have F1 : Frame h a1 [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, qT3, qT4] [bT, bU, bDD] :=
    PTA_fr_mono f1 (by decide) (by decide)
  have t3a1 : a1.sc qT3 = ((owner e : ℕ) : ℚ) := by rw [v1]; exact hown e
  rw [hown e] at w1

  obtain ⟨a2, r2, s2, f2, w2⟩ := PTA_fillT L O owner M hnM a1 (PTA_ctx_fr F1 (by decide) (by decide)
    (by decide) hc) (PTA_own_fr F1 (by decide) hown) D (PTA_set_fr F1 (by decide) hX) (owner e) t3a1
    (hownb e) hownb
  have F2 := PTA_fr_trans F1 f2 (by decide) (by decide)

  obtain ⟨a3, r3, c3, f3, b3, w3⟩ := evalC_spec L O owner a2 (PTA_ctx_fr F2 (by decide) (by decide)
    (by decide) hc) (PTA_own_fr F2 (by decide) hown) bT (by decide) (by decide) _ s2 M hnM hCW hcost
    hownb
  have F3 := PTA_fr_trans F2 f3 (by decide) (by decide)

  obtain ⟨a4, r4, f4, v4, w4⟩ := PTA_add (L := L) (O := O) a3 qT4 rCD rZERO (by decide) (by decide)
    (by decide)
  have F4 := PTA_fr_trans F3 f4 (by decide) (by decide)
  have z3 : a3.sc rZERO = 0 := (PTA_ctx_fr F3 (by decide) (by decide) (by decide) hc).h0
  rw [c3, z3, add_zero, PTA_bQ_zero] at w4
  rw [c3, z3] at v4
  have t3a4 : a4.sc qT3 = ((owner e : ℕ) : ℚ) := by
    rw [f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide)]; exact t3a1

  obtain ⟨a5, r5, s5, f5, w5⟩ := PTA_fillUG L O owner ω M hnM a4 (PTA_ctx_fr F4 (by decide)
    (by decide) (by decide) hc) (PTA_own_fr F4 (by decide) hown) (PTA_split_fr F4 (by decide) hW)
    (owner e) t3a4 (hownb e) hownb
  have F5 := PTA_fr_trans F4 f5 (by decide) (by decide)

  obtain ⟨W, -, hWq⟩ := hcd κ V (U2 owner ω \ G owner (owner e)) hκ0.le hV0
  have X4 : M + 1000 ≤ (M + 1000) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨a6, r6, s6, f6, w6⟩ := cdq_spec L O a5 (PTA_ctx_fr F5 (by decide) (by decide) (by decide) hc)
    _ s5 κ V (by rw [F5.1 _ (by decide)]; exact hK) (by rw [F5.1 _ (by decide)]; exact hVr) W hWq M hnM
    hCW (by omega) (by omega)
  have F6 := PTA_fr_trans F5 f6 (by decide) (by decide)

  obtain ⟨rW, hrW, brW⟩ := hO.val W
  obtain ⟨a7, r7, v7, f7, w7⟩ := evalV_spec L O a6 (PTA_ctx_fr F6 (by decide) (by decide) (by decide)
    hc) bDD (by decide) W s6 rW hrW M hnM hCW (brW.trans hσ)
  have F7 := PTA_fr_trans F6 f7 (by decide) (by decide)

  obtain ⟨a8, r8, c8, f8, b8, w8⟩ := evalC_spec L O owner a7 (PTA_ctx_fr F7 (by decide) (by decide)
    (by decide) hc) (PTA_own_fr F7 (by decide) hown) bDD (by decide) (by decide) W
    (PTA_set_fr f7 (by decide) s6) M hnM hCW hcost hownb
  have F8 := PTA_fr_trans F7 f8 (by decide) (by decide)
  have k8 : a8.sc qKAP = κ := by rw [F8.1 _ (by decide)]; exact hK
  have vd8 : a8.sc rVD = rW := by rw [f8.1 _ (by decide)]; exact v7

  obtain ⟨a9, r9, f9, v9, w9⟩ := PTA_mul (L := L) (O := O) a8 rT1 qKAP rCD (by decide) (by decide)
    (by decide)
  have F9 := PTA_fr_trans F8 f9 (by decide) (by decide)
  rw [k8, c8] at v9 w9
  obtain ⟨a10, r10, f10, v10, w10⟩ := PTA_sub (L := L) (O := O) a9 rT1 rVD rT1 (by decide) (by decide)
    (by decide)
  have F10 := PTA_fr_trans F9 f10 (by decide) (by decide)
  rw [f9.1 _ (by decide), vd8, v9] at v10 w10
  obtain ⟨a11, r11, f11, v11, w11⟩ := PTA_sub (L := L) (O := O) a10 rT1 qT5 rT1 (by decide) (by decide)
    (by decide)
  have F11 := PTA_fr_trans F10 f11 (by decide) (by decide)
  have t5 : a10.sc qT5 = objQ O owner κ D := by rw [F10.1 _ (by decide)]; exact hT5
  rw [t5, v10] at v11 w11
  obtain ⟨a12, r12, f12, v12, w12⟩ := PTA_div (L := L) (O := O) a11 rT1 rT1 qKAP (by decide) (by decide)
    (by decide)
  have F12 := PTA_fr_trans F11 f12 (by decide) (by decide)
  have k11 : a11.sc qKAP = κ := by rw [F11.1 _ (by decide)]; exact hK
  rw [k11, v11] at v12 w12
  obtain ⟨a13, r13, f13, v13, w13⟩ := PTA_add (L := L) (O := O) a12 rT1 rT1 qT4 (by decide) (by decide)
    (by decide)
  have F13 := PTA_fr_trans F12 f13 (by decide) (by decide)
  have t4 : a12.sc qT4 = costTot O owner (D ∩ G owner (owner e)) := by
    rw [f12.1 _ (by decide), f11.1 _ (by decide), f10.1 _ (by decide), f9.1 _ (by decide),
      f8.1 _ (by decide), f7.1 _ (by decide), f6.1 _ (by decide), f5.1 _ (by decide), v4, add_zero]
  rw [t4, v12] at v13 w13

  obtain ⟨a14, r14, f14, v14, o14, w14⟩ := PTA_st (L := L) (O := O) a13 bPA qI rT1 e (by decide)
    (by decide) (by decide) (by rw [F13.1 _ (by decide)]; exact hI) (by omega)
  rw [v13] at v14 w14
  refine ⟨a14, ?_, ?_, fun i hi => ?_, ?_, ?_⟩
  · unfold PTA_THEN; simp only [seqs]
    exact Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.seq r5 (Runs.seq r6 (Runs.seq r7
      (Runs.seq r8 (Runs.seq r9 (Runs.seq r10 (Runs.seq r11 (Runs.seq r12 (Runs.seq r13 r14))))))))))))
  · rw [v14, PTA_pv, PTA_ansCD O κ V _ W hWq, objQ, objQ, PTA_valQ O W rW hrW]
    ring
  · rw [o14 i hi, F13.2.1 _ (by decide)]
  · exact PTA_fr_trans (PTA_fr_mono F13 (by decide) (by decide)) f14 (by decide) (by decide)
  ·
    set Y := (M + 1000) ^ 3 with hY
    have bA := PTA_bQ_mul κ (costTot O owner W)
    have bB := PTA_bQ_sub rW (κ * costTot O owner W)
    have bC := PTA_bQ_sub (objQ O owner κ D) (rW - κ * costTot O owner W)
    have bD := PTA_bQ_div (objQ O owner κ D - (rW - κ * costTot O owner W)) κ
    have bE := PTA_bQ_add ((objQ O owner κ D - (rW - κ * costTot O owner W)) / κ)
      (costTot O owner (D ∩ G owner (owner e)))
    have brW' := brW.trans hσ
    have b3' : bitSizeQ (costTot O owner (D ∩ G owner (owner e))) ≤ Y := by rw [← c3]; exact b3
    have b8' : bitSizeQ (costTot O owner W) ≤ Y := by rw [← c8]; exact b8
    have ho := hownb e
    omega

def PTA_LB : St := seqs [.ld rT1 aLD qI, ifEq rT1 qI PTA_THEN (.st bPA qI rZERO), .add qI qI rONE]

theorem PTA_leader_bits {n k : ℕ} (owner : Fin n → Fin k) (M : ℕ) (hnM : n ≤ M) (e : Fin n) :
    bitSizeQ (((leader owner e : ℕ)) : ℚ) ≤ M + 1 := by
  have := PTA_bQ_nat_le (leader owner e : ℕ); have := (leader owner e).2; omega

set_option maxHeartbeats 1000000 in
theorem PTA_loop (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (ω : Split k)
    (M σ : ℕ) (hσ : σ ≤ M) (hnM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hO : OK O owner σ)
    (hcd : CDok n O) (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (κ V : ℚ) (hκ0 : 0 < κ) (hV0 : 0 ≤ V) (hκb : bitSizeQ κ ≤ 5 * M + 1) (hVb : bitSizeQ V ≤ M + 3)
    (D : Finset (Fin n)) (h : HS) (hc : Ctx L n h) (hown : OwnArr h owner) (hld : LeadArr h owner)
    (hW : SplitArr h bW1 owner ω) (hX : SetArr h bX1 D) (hK : h.sc qKAP = κ) (hVr : h.sc qVAL = V)
    (hT5 : h.sc qT5 = objQ O owner κ D) (hT5b : bitSizeQ (objQ O owner κ D) ≤ 6 * (M + 1000) ^ 3)
    (hI : h.sc qI = 0) :
    ∃ h', Runs L O (.loop qI rN PTA_LB) h h' ∧
      (∀ e : Fin n, leader owner e = e → h'.ar bPA e = PTA_pv O owner ω κ V D (owner e)) ∧
      Frame h h' [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, qT3, qT4, qI] [bT, bU, bDD, bPA] ∧
      h'.w ≤ h.w + (n + 1) * (5 * (M + 1000) ^ 6) := by
  have hN := hc.hN
  have p13 := PTA_pw1 (M + 1000) (by omega) 3 (by norm_num)
  have p36 := PTA_pw (M + 1000) (by omega) 3 6 (by norm_num)
  have hn := hc.hn
  exact PTA_loopUp n (by decide) (by decide)
    (fun j h' => Frame h h' [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, qT3, qT4, qI] [bT, bU, bDD, bPA] ∧
      (∀ e : Fin n, (e : ℕ) < j → leader owner e = e → h'.ar bPA e = PTA_pv O owner ω κ V D (owner e)) ∧
      h'.w ≤ h.w + j * (5 * (M + 1000) ^ 6))
    ⟨PTA_fr_refl _ _ _, fun e he => absurd he (by omega), by simp⟩ hI hn (by
    intro j hj h' ⟨F, hpa, hw⟩ hj' hn'
    set e : Fin n := ⟨j, hj⟩ with he
    have G0 := PTA_fr_trans F (PTA_fr_bump h' (PTA_tC L h' qI rN) [] []) (by decide) (by decide)
    obtain ⟨a1, r1, f1, v1, w1⟩ := PTA_ld (L := L) (O := O) (PTA_bumpW h' (PTA_tC L h' qI rN)) rT1 aLD qI j
      (by decide) (by decide) (by decide) (by simpa [PTA_bumpW] using hj') (by omega)
    have G1 := PTA_fr_trans G0 f1 (by decide) (by decide)
    have l1 : a1.sc rT1 = ((leader owner e : ℕ) : ℚ) := by
      rw [v1, G0.2.1 _ (by decide)]; exact hld e
    have i1 : a1.sc qI = (j : ℚ) := by rw [f1.1 _ (by decide)]; exact hj'
    have tc0 : PTA_tC L h' qI rN ≤ L.CW + 2 * M + 2 := by
      unfold PTA_tC; rw [hj', hn']; have := PTA_bj (M := M) (j := j) (by omega)
      have := PTA_bj (M := M) (j := n) hnM; omega
    have tc1 : PTA_tC L a1 rT1 qI ≤ L.CW + 2 * M + 2 := by
      unfold PTA_tC; rw [l1, i1]; have := PTA_bj (M := M) (j := j) (by omega)
      have := PTA_leader_bits owner M hnM e; omega
    have wl : bitSizeQ ((PTA_bumpW h' (PTA_tC L h' qI rN)).ar aLD j) ≤ M + 1 := by
      rw [← v1, l1]; exact PTA_leader_bits owner M hnM e
    have w0 : (PTA_bumpW h' (PTA_tC L h' qI rN)).w = h'.w + PTA_tC L h' qI rN := rfl

    obtain ⟨a2, r2, B2, pa2, po2, w2⟩ : ∃ a2, Runs L O (ifEq rT1 qI PTA_THEN (.st bPA qI rZERO)) a1 a2 ∧
        Frame a1 a2 [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, qT3, qT4] [bT, bU, bDD, bPA] ∧
        (leader owner e = e → a2.ar bPA j = PTA_pv O owner ω κ V D (owner e)) ∧
        (∀ i, i ≠ j → a2.ar bPA i = a1.ar bPA i) ∧ a2.w ≤ a1.w + 2 * (L.CW + 2 * M + 2) + 4 * (M + 1000) ^ 6 := by
      by_cases hl : leader owner e = e
      · have heq : a1.sc rT1 = a1.sc qI := by rw [l1, i1, hl]
        set b1 := PTA_bumpW a1 (2 * PTA_tC L a1 rT1 qI)
        have Gb := PTA_fr_trans G1 (PTA_fr_bump a1 (2 * PTA_tC L a1 rT1 qI) [] []) (by decide) (by decide)
        obtain ⟨a2, r2, v2, o2, f2, w2⟩ := PTA_then L O owner ω M σ hσ hnM hCW hO hcd hownb κ V hκ0 hV0
          hκb hVb D b1 (PTA_ctx_fr Gb (by decide) (by decide) (by decide) hc)
          (PTA_own_fr Gb (by decide) hown) (PTA_split_fr Gb (by decide) hW) (PTA_set_fr Gb (by decide) hX)
          (by rw [Gb.1 _ (by decide)]; exact hK) (by rw [Gb.1 _ (by decide)]; exact hVr)
          (by rw [Gb.1 _ (by decide)]; exact hT5) hT5b e (by rw [← i1]; rfl)
        refine ⟨a2, PTA_ifEq_eq (by decide) (by decide) heq r2,
          PTA_fr_trans (PTA_fr_bump a1 _ _ _) f2 (fun x hx => hx) (fun x hx => hx),
          fun _ => v2, fun i hi => o2 i hi, ?_⟩
        have : b1.w = a1.w + 2 * PTA_tC L a1 rT1 qI := rfl
        omega
      · have hne : a1.sc rT1 ≠ a1.sc qI := by
          rw [l1, i1]; intro hh; apply hl; exact Fin.ext (by exact_mod_cast hh)
        obtain ⟨d, hd, hr⟩ := PTA_ifEq_ne (L := L) (O := O) (s := PTA_THEN) (t := .st bPA qI rZERO)
          (by decide) (by decide) hne
        obtain ⟨a2, r2, f2, v2, o2, w2⟩ := PTA_st (L := L) (O := O) (PTA_bumpW a1 d) bPA qI rZERO j
          (by decide) (by decide) (by decide) (by simpa [PTA_bumpW] using i1) (by omega)
        refine ⟨a2, hr a2 r2, PTA_fr_trans (PTA_fr_bump a1 d _ _) f2 (by decide) (by decide),
          fun h => absurd h hl, fun i hi => o2 i hi, ?_⟩
        have z : (PTA_bumpW a1 d).sc rZERO = 0 := by
          show a1.sc rZERO = 0
          rw [G1.1 _ (by decide)]; exact hc.h0
        rw [z, PTA_bQ_zero] at w2
        have : (PTA_bumpW a1 d).w = a1.w + d := rfl
        have : 0 ≤ (M + 1000) ^ 6 := Nat.zero_le _
        omega
    have G2 := PTA_fr_trans G1 B2 (by decide) (by decide)

    obtain ⟨a3, r3, f3, v3, w3⟩ := PTA_add (L := L) (O := O) a2 qI qI rONE (by decide) (by decide)
      (by decide)
    have i2 : a2.sc qI = (j : ℚ) := by rw [B2.1 _ (by decide)]; exact i1
    have o2 : a2.sc rONE = 1 := by rw [G2.1 _ (by decide)]; exact hc.h1
    rw [i2, o2, PTA_bQ_one] at w3
    rw [i2, o2] at v3
    refine ⟨a3, ?_, v3, by rw [f3.1 _ (by decide), G2.1 _ (by decide)]; exact hn,
      PTA_fr_trans G2 f3 (by decide) (by decide), fun e' he' hl => ?_, ?_⟩
    · show Runs L O (.seq (.ld rT1 aLD qI) (.seq (ifEq rT1 qI PTA_THEN (.st bPA qI rZERO))
        (.add qI qI rONE))) _ a3
      exact Runs.seq r1 (Runs.seq r2 r3)
    · rw [f3.2.1 _ (by simp)]
      by_cases hej : (e' : ℕ) = j
      · have : e' = e := Fin.ext hej
        subst this; rw [hej]; exact pa2 hl
      · rw [po2 _ hej, f1.2.1 _ (by simp)]
        exact hpa e' (by omega) hl
    · have := PTA_bj (M := M) (j := j) (by omega)
      have := PTA_bj1 (M := M) (j := j) (by omega)
      rw [add_mul, one_mul]
      omega)
    (by
    intro h'' ⟨F, hpa, hw⟩ hi hb
    refine ⟨fun e hl => hpa e e.2 hl, PTA_fr_trans F (PTA_fr_bump _ _ [] []) (by decide) (by decide), ?_⟩
    show h''.w + PTA_tC L h'' qI rN ≤ _
    unfold PTA_tC; rw [hi, hb]
    have := PTA_bj (M := M) (j := n) hnM
    rw [add_mul, one_mul]
    omega)

def PTA_POS : St := seqs [
  .add rT1 rB rB, .div qKAP qQ rT1, .const rT1 2, .div qVAL qQ rT1,
  forUp rE rN (seqs [.ld rT1 bW1 rE, .st bU rE rT1]),
  cdq, copyArr bDD bX1,
  evalV bX1, evalC bX1, .mul rT1 qKAP rCD, .sub qT5 rVD rT1,
  .const qI 0,
  .loop qI rN PTA_LB]

theorem PTA_polyL (M n : ℕ) (hn : n ≤ M) :
    (n + 1) * (5 * (M + 1000) ^ 6) ≤ 5 * (M + 1000) ^ 7 := by
  calc (n + 1) * (5 * (M + 1000) ^ 6) ≤ (M + 1000) * (5 * (M + 1000) ^ 6) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 5 * (M + 1000) ^ 7 := by ring

set_option maxHeartbeats 1000000 in
theorem PTA_pos (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (ω : Split k)
    (B : ℚ) (hB : 0 < B) (M σ : ℕ) (hσ : σ ≤ M) (hnM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hBb : bitSizeQ B ≤ M) (hO : OK O owner σ)
    (hcd : CDok n O) (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (K : ℚ) (hK0 : 0 < K) (hKb : bitSizeQ K ≤ M)
    (h : HS) (hc : Ctx L n h) (hown : OwnArr h owner) (hld : LeadArr h owner)
    (hW : SplitArr h bW1 owner ω) (hBr : h.sc rB = B) (hQ : h.sc qQ = K) :
    ∃ h', Runs L O PTA_POS h h' ∧
      SetArr h' bX1 (ansCD O (K / (B + B)) (K / 2) (U2 owner ω)) ∧
      (∀ e : Fin n, leader owner e = e → h'.ar bPA e =
        PTA_pv O owner ω (K / (B + B)) (K / 2) (ansCD O (K / (B + B)) (K / 2) (U2 owner ω)) (owner e)) ∧
      Frame h h' brRegs [bU, bDD, bSS, bT, bX1, bPA, bSV] ∧
      h'.w ≤ h.w + 10 * (M + 1000) ^ 7 := by
  have hN := hc.hN
  have hcost := PTA_cost_ok hO hσ
  have pF := PTA_polyF M n L.CW hnM hCW
  have pL := PTA_polyL M n hnM
  have p13 := PTA_pw1 (M + 1000) (by omega) 3 (by norm_num)
  have p34 := PTA_pw (M + 1000) (by omega) 3 4 (by norm_num)
  have p36 := PTA_pw (M + 1000) (by omega) 3 6 (by norm_num)
  have p67 := PTA_pw (M + 1000) (by omega) 6 7 (by norm_num)
  have bBB : bitSizeQ (B + B) ≤ 4 * M + 1 := by have := PTA_bQ_add B B; omega
  have hκb : bitSizeQ (K / (B + B)) ≤ 5 * M + 1 := by have := PTA_bQ_div K (B + B); omega
  have hVb : bitSizeQ (K / 2) ≤ M + 3 := by have := PTA_bQ_div K 2; rw [PTA_bQ_two] at this; omega
  have hκ0 : 0 < K / (B + B) := by positivity
  have hV0 : 0 ≤ K / 2 := by positivity
  set κ := K / (B + B) with hκdef
  set V := K / 2 with hVdef

  obtain ⟨a1, r1, f1, v1, w1⟩ := PTA_add (L := L) (O := O) h rT1 rB rB (by decide) (by decide)
    (by decide)
  rw [hBr] at v1 w1
  obtain ⟨a2, r2, f2, v2, w2⟩ := PTA_div (L := L) (O := O) a1 qKAP qQ rT1 (by decide) (by decide)
    (by decide)
  rw [f1.1 _ (by decide), hQ, v1] at v2 w2
  obtain ⟨a3, r3, f3, v3, w3⟩ := PTA_const (L := L) (O := O) a2 rT1 2 (by decide)
  obtain ⟨a4, r4, f4, v4, w4⟩ := PTA_div (L := L) (O := O) a3 qVAL qQ rT1 (by decide) (by decide)
    (by decide)
  rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide), hQ, v3] at v4 w4
  rw [PTA_bQ_two] at w3 w4
  have F4 : Frame h a4 brRegs [bU, bDD, bSS, bT, bX1, bPA, bSV] :=
    PTA_fr_trans (PTA_fr_trans (PTA_fr_trans (PTA_fr_mono f1 (by decide) (by decide)) f2
      (by decide) (by decide)) f3 (by decide) (by decide)) f4 (by decide) (by decide)
  have k4 : a4.sc qKAP = κ := by rw [f4.1 _ (by decide), f3.1 _ (by decide)]; exact v2

  obtain ⟨a5, r5, s5, f5, w5⟩ := PTA_fillU2 L O owner ω M hnM a4
    (PTA_ctx_fr F4 (by decide) (by decide) (by decide) hc) (PTA_split_fr F4 (by decide) hW)
  have F5 := PTA_fr_trans F4 f5 (by decide) (by decide)

  obtain ⟨D, -, hDq⟩ := hcd κ V (U2 owner ω) hκ0.le hV0
  have X4 : M + 1000 ≤ (M + 1000) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨a6, r6, s6, f6, w6⟩ := cdq_spec L O a5 (PTA_ctx_fr F5 (by decide) (by decide) (by decide) hc)
    _ s5 κ V (by rw [f5.1 _ (by decide)]; exact k4) (by rw [f5.1 _ (by decide)]; exact v4) D hDq M hnM
    hCW (by omega) (by omega)
  have F6 := PTA_fr_trans F5 f6 (by decide) (by decide)

  obtain ⟨a7, r7, s7, f7, -, -, w7⟩ := copyArr_spec L O a6 (PTA_ctx_fr F6 (by decide) (by decide)
    (by decide) hc) bDD bX1 (by decide) (by decide) D s6 M hnM hCW
  have F7 := PTA_fr_trans F6 f7 (by decide) (by decide)

  obtain ⟨rD, hrD, brD⟩ := hO.val D
  obtain ⟨a8, r8, v8, f8, w8⟩ := evalV_spec L O a7 (PTA_ctx_fr F7 (by decide) (by decide) (by decide)
    hc) bX1 (by decide) D s7 rD hrD M hnM hCW (brD.trans hσ)
  have F8 := PTA_fr_trans F7 f8 (by decide) (by decide)

  obtain ⟨a9, r9, c9, f9, b9, w9⟩ := evalC_spec L O owner a8 (PTA_ctx_fr F8 (by decide) (by decide)
    (by decide) hc) (PTA_own_fr F8 (by decide) hown) bX1 (by decide) (by decide) D
    (PTA_set_fr f8 (by decide) s7) M hnM hCW hcost hownb
  have F9 := PTA_fr_trans F8 f9 (by decide) (by decide)
  have k9 : a9.sc qKAP = κ := by
    rw [f9.1 _ (by decide), f8.1 _ (by decide), f7.1 _ (by decide), f6.1 _ (by decide),
      f5.1 _ (by decide)]; exact k4

  obtain ⟨a10, r10, f10, v10, w10⟩ := PTA_mul (L := L) (O := O) a9 rT1 qKAP rCD (by decide) (by decide)
    (by decide)
  rw [k9, c9] at v10 w10
  obtain ⟨a11, r11, f11, v11, w11⟩ := PTA_sub (L := L) (O := O) a10 qT5 rVD rT1 (by decide) (by decide)
    (by decide)
  have vd10 : a10.sc rVD = rD := by rw [f10.1 _ (by decide), f9.1 _ (by decide)]; exact v8
  rw [vd10, v10] at v11 w11
  obtain ⟨a12, r12, f12, v12, w12⟩ := PTA_const (L := L) (O := O) a11 qI 0 (by decide)
  rw [PTA_bQ_zero] at w12
  have F12 := PTA_fr_trans (PTA_fr_trans (PTA_fr_trans F9 f10 (by decide) (by decide)) f11 (by decide)
    (by decide)) f12 (by decide) (by decide)
  have hobj : rD - κ * costTot O owner D = objQ O owner κ D := by
    rw [objQ, PTA_valQ O D rD hrD]
  have bA := PTA_bQ_mul κ (costTot O owner D)
  have bB := PTA_bQ_sub rD (κ * costTot O owner D)
  have b9' : bitSizeQ (costTot O owner D) ≤ (M + 1000) ^ 3 := by rw [← c9]; exact b9
  have brD' := brD.trans hσ
  have hT5b : bitSizeQ (objQ O owner κ D) ≤ 6 * (M + 1000) ^ 3 := by rw [← hobj]; omega
  have bobj : bitSizeQ (rD - κ * costTot O owner D) ≤ 6 * (M + 1000) ^ 3 := by rw [hobj]; exact hT5b
  have x12 : SetArr a12 bX1 D := PTA_set_fr f12 (by decide) (PTA_set_fr f11 (by decide)
    (PTA_set_fr f10 (by decide) (PTA_set_fr f9 (by decide) (PTA_set_fr f8 (by decide) s7))))
  have V12 : a12.sc qVAL = V := by
    rw [f12.1 _ (by decide), f11.1 _ (by decide), f10.1 _ (by decide), f9.1 _ (by decide),
      f8.1 _ (by decide), f7.1 _ (by decide), f6.1 _ (by decide), f5.1 _ (by decide)]; exact v4

  obtain ⟨a13, r13, p13', f13, w13⟩ := PTA_loop L O owner ω M σ hσ hnM hCW hO hcd hownb κ V hκ0 hV0
    hκb hVb D a12 (PTA_ctx_fr F12 (by decide) (by decide) (by decide) hc)
    (PTA_own_fr F12 (by decide) hown) (PTA_ld_fr F12 (by decide) hld) (PTA_split_fr F12 (by decide) hW)
    x12 (by rw [f12.1 _ (by decide), f11.1 _ (by decide), f10.1 _ (by decide)]; exact k9) V12
    (by rw [f12.1 _ (by decide), v11]; exact hobj) hT5b v12
  have hans : ansCD O κ V (U2 owner ω) = D := PTA_ansCD O κ V _ D hDq
  refine ⟨a13, ?_, ?_, fun e hl => ?_, PTA_fr_trans F12 f13 (by decide) (by decide), ?_⟩
  · unfold PTA_POS; simp only [seqs]
    exact Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.seq r5 (Runs.seq r6 (Runs.seq r7
      (Runs.seq r8 (Runs.seq r9 (Runs.seq r10 (Runs.seq r11 (Runs.seq r12 r13)))))))))))
  · rw [hans]; exact PTA_set_fr f13 (by decide) x12
  · rw [hans]; exact p13' e hl
  · have e1 : bitSizeQ (K / (B + B)) ≤ 5 * M + 1 := hκb
    have e2 : bitSizeQ (K / 2) ≤ M + 3 := hVb
    omega

theorem PTA_partA_eq (R Dd : ℕ) : partA R Dd = seqs [
  forUp rE rN (seqs [.ld rT1 bW1 rE, .sub rT1 rONE rT1, .st bU rE rT1]),
  knapSt R Dd,
  .const rT1 0, .st bSV rT1 qQ,
  .ite rZERO qQ PTA_POS (seqs [zeroArr bX1, zeroArr bPA])] := rfl

set_option maxHeartbeats 1000000 in
theorem partA_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (hld : LeadArr h owner) (ω : Split k)
    (hW : SplitArr h bW1 owner ω)
    (B : ℚ) (hB : 0 < B) (hBr : h.sc rB = B) (R Dd : ℕ) (hDd : 0 < Dd)
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hR : R ≤ M) (hD : Dd ≤ M)
    (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M) (hO : OK O owner σ) (hcd : CDok n O)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O (partA R Dd) h h' ∧ SetArr h' bX1 (allocA O owner B R Dd ω) ∧
      (∀ e : Fin n, leader owner e = e → h'.ar bPA e = paysA O owner B R Dd ω (owner e)) ∧
      Frame h h' brRegs [bU, bDD, bSS, bT, bX1, bPA, bSV] ∧
      h'.w ≤ h.w + (M + 1000) ^ (R + 14) := by
  have hN := hc.hN
  have pF := PTA_polyF M n L.CW hM hCW
  have p13 := PTA_pw1 (M + 1000) (by omega) 3 (by norm_num)
  have p37 := PTA_pw (M + 1000) (by omega) 3 7 (by norm_num)
  have p7R := PTA_pw (M + 1000) (by omega) 7 (R + 12) (by omega)
  have pRR := PTA_pw (M + 1000) (by omega) (R + 12) (R + 14) (by omega)

  obtain ⟨a1, r1, s1, f1, w1⟩ := PTA_fillU1 L O owner ω M hM h hc hW
  have F1 : Frame h a1 brRegs [bU, bDD, bSS, bT, bX1, bPA, bSV] := PTA_fr_mono f1 (by decide) (by decide)

  obtain ⟨a2, r2, q2, f2, b2, w2⟩ := knap_spec L O owner a1
    (PTA_ctx_fr F1 (by decide) (by decide) (by decide) hc) (PTA_own_fr F1 (by decide) hown) _ s1 B hB
    (by rw [F1.1 _ (by decide)]; exact hBr) R Dd hDd M σ hσ hM hR hD hCW hBb hO hcd hownb
  have F2 := PTA_fr_trans F1 f2 (by decide) (by decide)

  obtain ⟨a3, r3, f3, v3, w3⟩ := PTA_const (L := L) (O := O) a2 rT1 0 (by decide)
  obtain ⟨a4, r4, f4, -, -, w4⟩ := PTA_st (L := L) (O := O) a3 bSV rT1 qQ 0 (by decide) (by decide)
    (by decide) (by rw [v3]; simp) (by omega)
  have F4 := PTA_fr_trans (PTA_fr_trans F2 f3 (by decide) (by decide)) f4 (by decide) (by decide)
  have q4 : a4.sc qQ = KA O owner B R Dd ω := by rw [f4.1 _ (by decide), f3.1 _ (by decide), q2]; rfl
  rw [f3.1 _ (by decide), q2] at w4
  rw [PTA_bQ_zero] at w3
  have z4 : a4.sc rZERO = 0 := (PTA_ctx_fr F4 (by decide) (by decide) (by decide) hc).h0
  have Kb : bitSizeQ (KA O owner B R Dd ω) ≤ M := by rw [q2] at b2; exact b2
  have Kb' : bitSizeQ (knapR O owner B R Dd (U1 owner ω)) ≤ M := by rw [q2] at b2; exact b2
  have tc : PTA_tC L a4 rZERO qQ ≤ L.CW + 1 + M := by
    unfold PTA_tC; rw [z4, q4, PTA_bQ_zero]; omega
  have Ft := PTA_fr_trans F4 (PTA_fr_testW L a4 rZERO qQ [] []) (by decide) (by decide)
  by_cases hK : 0 < KA O owner B R Dd ω
  · obtain ⟨a5, r5, s5, p5, f5, w5⟩ := PTA_pos L O owner ω B hB M σ hσ hM hCW hBb hO hcd hownb
      (KA O owner B R Dd ω) hK Kb (testW L a4 rZERO qQ)
      (PTA_ctx_fr Ft (by decide) (by decide) (by decide) hc) (PTA_own_fr Ft (by decide) hown)
      (PTA_ld_fr Ft (by decide) hld) (PTA_split_fr Ft (by decide) hW)
      (by rw [Ft.1 _ (by decide)]; exact hBr) (by show a4.sc qQ = _; exact q4)
    refine ⟨a5, ?_, ?_, fun e hl => ?_, PTA_fr_trans Ft f5 (by decide) (by decide), ?_⟩
    · rw [PTA_partA_eq]; simp only [seqs]
      exact Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.ite_t (by decide) (by decide)
        (by rw [z4, q4]; exact hK) r5))))
    · rw [allocA, if_pos hK]; exact s5
    · rw [paysA, if_pos ⟨hK, e, rfl⟩, p5 e hl]; rfl
    · rw [PTA_testW_w] at w5
      omega
  · obtain ⟨a5, r5, s5, f5, -, -, w5⟩ := zeroArr_spec L O (testW L a4 rZERO qQ)
      (PTA_ctx_fr Ft (by decide) (by decide) (by decide) hc) bX1 (by decide) M hM hCW
    obtain ⟨a6, r6, s6, f6, -, -, w6⟩ := zeroArr_spec L O a5
      (PTA_ctx_fr f5 (by decide) (by decide) (by decide)
        (PTA_ctx_fr Ft (by decide) (by decide) (by decide) hc)) bPA (by decide) M hM hCW
    refine ⟨a6, ?_, ?_, fun e hl => ?_, PTA_fr_trans (PTA_fr_trans Ft f5 (by decide) (by decide)) f6
      (by decide) (by decide), ?_⟩
    · rw [PTA_partA_eq]; simp only [seqs]
      exact Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.ite_f (by decide) (by decide)
        (by rw [z4, q4]; exact hK) (Runs.seq r5 r6)))))
    · rw [allocA, if_neg hK]; exact PTA_set_fr f6 (by decide) s5
    · rw [paysA, if_neg (fun hh => hK hh.1), s6 e]; simp
    · rw [PTA_testW_w] at w5
      omega

end P511


def MBFM511_C4_marker : ℕ := 0


