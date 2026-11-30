-- Prove2me | Definitions.hex_a9.hex_5f.Def_DetPermanentApprox_P_12_btrace
-- name    : DetPermanentApprox_P_12_btrace
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:27:21.764808+00:00
-- url     : https://prove2.me/theorems/a95fe63f-a424-4a5c-843b-7b0d99f70e42
-- title:
--   Phase B on the real RAM: bit-length bounds
-- statement:
--   Bit-length estimates for the values written by phase B: dyadic arithmetic, floors and clipped updates, and the runtime parameters.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_91.hex_a7.Def_DetPermanentApprox_RAM_Bits
import Definitions.hex_6f.hex_86.Def_DetPermanentApprox_P_05_ramoptB

-- ===== Sol_BTRACE_len =====
section

/-!
BTRACE: generic bit-length calculus for trace bounds.
`LenLe L v`: `v` is a rational of length `≤ L` (the `okR` of `TraceOK L`).
`DyB E F v`: `v = k / 2^E` with `|k| ≤ 2^F` (then `LenLe (E+F+2) v`).
-/

namespace DetPermanentApprox.RAM.BT
open DetPermanentApprox.Main

theorem rl_neg (q : ℚ) : rationalLength (-q) = rationalLength q := by
  simp [rationalLength]

theorem rl_mul (a b : ℚ) : rationalLength (a * b) ≤ rationalLength a + rationalLength b := by
  have hD : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  have h := rationalLength_le_of_mul_eq (a * b) (a.den * b.den) hD (a.num * b.num) (by
    push_cast
    nth_rewrite 1 [← Rat.num_div_den a, ← Rat.num_div_den b]
    field_simp)
  have h1 := size_mul_le a.num.natAbs b.num.natAbs
  have h2 := size_mul_le a.den b.den
  rw [Int.natAbs_mul] at h
  unfold rationalLength at h ⊢
  omega

theorem rl_add (a b : ℚ) :
    rationalLength (a + b) ≤ 2 * rationalLength a + 2 * rationalLength b := by
  have hD : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  have h := rationalLength_le_of_mul_eq (a + b) (a.den * b.den) hD
    (a.num * b.den + b.num * a.den) (by
    push_cast
    nth_rewrite 1 [← Rat.num_div_den a, ← Rat.num_div_den b]
    field_simp)
  have h0 : (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs ≤
      a.num.natAbs * b.den + b.num.natAbs * a.den := by
    have := Int.natAbs_add_le (a.num * (b.den : ℤ)) (b.num * (a.den : ℤ))
    simpa [Int.natAbs_mul] using this
  have h1 := Nat.size_le_size h0
  have h2 := size_add_le (a.num.natAbs * b.den) (b.num.natAbs * a.den)
  have h3 := size_mul_le a.num.natAbs b.den
  have h4 := size_mul_le b.num.natAbs a.den
  have h5 := size_mul_le a.den b.den
  unfold rationalLength at h ⊢
  omega

theorem rl_inv (b : ℚ) : rationalLength b⁻¹ = rationalLength b := by
  unfold rationalLength
  by_cases hb : b.num = 0
  · have : b = 0 := Rat.num_eq_zero.1 hb
    subst this; simp
  · rw [Rat.num_inv, Rat.den_inv, if_neg hb, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hb]
    simp only [Int.natAbs_natCast, one_mul]
    omega

/-- `v` is a rational of length at most `L`. -/
def LenLe (L : ℕ) (v : ℝ) : Prop := ∃ q : ℚ, v = (q : ℝ) ∧ rationalLength q ≤ L

namespace LenLe

theorem mono {L L' : ℕ} {v : ℝ} (h : LenLe L v) (hL : L ≤ L') : LenLe L' v :=
  let ⟨q, hq, hl⟩ := h; ⟨q, hq, hl.trans hL⟩

theorem rat (q : ℚ) : LenLe (rationalLength q) (q : ℝ) := ⟨q, rfl, le_rfl⟩

theorem add {a b : ℕ} {x y : ℝ} (hx : LenLe a x) (hy : LenLe b y) : LenLe (2 * a + 2 * b) (x + y) := by
  obtain ⟨q, rfl, hq⟩ := hx; obtain ⟨r, rfl, hr⟩ := hy
  exact ⟨q + r, by push_cast; rfl, (rl_add q r).trans (by omega)⟩

theorem neg {a : ℕ} {x : ℝ} (hx : LenLe a x) : LenLe a (-x) := by
  obtain ⟨q, rfl, hq⟩ := hx
  exact ⟨-q, by push_cast; rfl, by rw [rl_neg]; exact hq⟩

theorem sub {a b : ℕ} {x y : ℝ} (hx : LenLe a x) (hy : LenLe b y) : LenLe (2 * a + 2 * b) (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul {a b : ℕ} {x y : ℝ} (hx : LenLe a x) (hy : LenLe b y) : LenLe (a + b) (x * y) := by
  obtain ⟨q, rfl, hq⟩ := hx; obtain ⟨r, rfl, hr⟩ := hy
  exact ⟨q * r, by push_cast; rfl, (rl_mul q r).trans (by omega)⟩

theorem div {a b : ℕ} {x y : ℝ} (hx : LenLe a x) (hy : LenLe b y) : LenLe (a + b) (x / y) := by
  obtain ⟨q, rfl, hq⟩ := hx; obtain ⟨r, rfl, hr⟩ := hy
  refine ⟨q / r, by push_cast; rfl, ?_⟩
  rw [div_eq_mul_inv]
  have := rl_mul q r⁻¹
  rw [rl_inv] at this
  omega

theorem min' {a : ℕ} {x y : ℝ} (hx : LenLe a x) (hy : LenLe a y) : LenLe a (min x y) := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption

theorem max' {a : ℕ} {x y : ℝ} (hx : LenLe a x) (hy : LenLe a y) : LenLe a (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem zero : LenLe 2 (0 : ℝ) := ⟨0, by simp, by simp [rationalLength]⟩
theorem one : LenLe 2 (1 : ℝ) := ⟨1, by simp, by simp [rationalLength]⟩

/-- A natural number below `2^F`. -/
theorem nat {N F : ℕ} (h : N ≤ 2 ^ F) : LenLe (F + 2) (N : ℝ) := by
  refine ⟨N, by simp, ?_⟩
  rw [rationalLength_natCast]
  have : N.size ≤ F + 1 := by
    rw [Nat.size_le]; calc N ≤ 2 ^ F := h
      _ < 2 ^ (F + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem natSelf (N : ℕ) : LenLe (N + 2) (N : ℝ) := nat (Nat.lt_two_pow_self).le

end LenLe

/-- Dyadic with bounded numerator: `v = k / 2^E` with `|k| ≤ 2^F`. -/
def DyB (E F : ℕ) (v : ℝ) : Prop := ∃ k : ℤ, v = (k : ℝ) / 2 ^ E ∧ k.natAbs ≤ 2 ^ F

namespace DyB

theorem len {E F : ℕ} {v : ℝ} (h : DyB E F v) : LenLe (E + F + 2) v := by
  obtain ⟨k, rfl, hk⟩ := h
  refine ⟨(k : ℚ) / 2 ^ E, by push_cast; rfl, ?_⟩
  have hD : 0 < 2 ^ E := by positivity
  have h := rationalLength_le_of_mul_eq ((k : ℚ) / 2 ^ E) (2 ^ E) hD k (by push_cast; field_simp)
  have h1 : k.natAbs.size ≤ F + 1 := by
    rw [Nat.size_le]; calc k.natAbs ≤ 2 ^ F := hk
      _ < 2 ^ (F + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : (2 ^ E : ℕ).size = E + 1 := by
    rw [Nat.size_pow]
  omega

theorem monoF {E F F' : ℕ} {v : ℝ} (h : DyB E F v) (hF : F ≤ F') : DyB E F' v := by
  obtain ⟨k, rfl, hk⟩ := h
  exact ⟨k, rfl, hk.trans (Nat.pow_le_pow_right (by norm_num) hF)⟩

theorem lift {E F : ℕ} (d : ℕ) {v : ℝ} (h : DyB E F v) : DyB (E + d) (F + d) v := by
  obtain ⟨k, rfl, hk⟩ := h
  refine ⟨k * 2 ^ d, ?_, ?_⟩
  · push_cast; rw [pow_add]; field_simp
  · rw [Int.natAbs_mul, pow_add]
    simp only [Int.natAbs_pow]
    exact Nat.mul_le_mul_right _ hk

theorem mono {E F E' F' : ℕ} {v : ℝ} (h : DyB E F v) (hE : E ≤ E') (hF : F + (E' - E) ≤ F') :
    DyB E' F' v := by
  have := h.lift (E' - E)
  rw [Nat.add_sub_cancel' hE] at this
  exact this.monoF hF

theorem zero (E F : ℕ) : DyB E F 0 := ⟨0, by simp, by simp⟩

theorem one (E : ℕ) : DyB E E 1 := ⟨2 ^ E, by push_cast; field_simp, by simp⟩

theorem natCast {N F : ℕ} (h : N ≤ 2 ^ F) : DyB 0 F (N : ℝ) := ⟨N, by simp, by simpa using h⟩

theorem add {E F : ℕ} {a b : ℝ} (ha : DyB E F a) (hb : DyB E F b) : DyB E (F + 1) (a + b) := by
  obtain ⟨k, rfl, hk⟩ := ha; obtain ⟨l, rfl, hl⟩ := hb
  refine ⟨k + l, by push_cast; ring, ?_⟩
  calc (k + l).natAbs ≤ k.natAbs + l.natAbs := Int.natAbs_add_le _ _
    _ ≤ 2 ^ F + 2 ^ F := by omega
    _ = 2 ^ (F + 1) := by ring

theorem neg {E F : ℕ} {a : ℝ} (ha : DyB E F a) : DyB E F (-a) := by
  obtain ⟨k, rfl, hk⟩ := ha
  exact ⟨-k, by push_cast; ring, by simpa using hk⟩

theorem sub {E F : ℕ} {a b : ℝ} (ha : DyB E F a) (hb : DyB E F b) : DyB E (F + 1) (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem mul {E F E' F' : ℕ} {a b : ℝ} (ha : DyB E F a) (hb : DyB E' F' b) :
    DyB (E + E') (F + F') (a * b) := by
  obtain ⟨k, rfl, hk⟩ := ha; obtain ⟨l, rfl, hl⟩ := hb
  refine ⟨k * l, by push_cast; rw [pow_add]; field_simp, ?_⟩
  rw [Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul hk hl

theorem sum {E F : ℕ} (f : ℕ → ℝ) (j : ℕ) (h : ∀ i < j, DyB E F (f i)) :
    DyB E (F + j) (∑ i ∈ Finset.range j, f i) := by
  induction j with
  | zero => simpa using zero E F
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h1 := (ih fun i hi => h i (by omega))
    have h2 := (h j (by omega)).monoF (show F ≤ F + j by omega)
    have := h1.add h2
    simpa [Nat.add_assoc] using this

theorem prod {E F : ℕ} (f : ℕ → ℝ) (j : ℕ) (h : ∀ i < j, DyB E F (f i)) :
    DyB (j * E) (j * F) (∏ i ∈ Finset.range j, f i) := by
  induction j with
  | zero => simpa using one 0
  | succ j ih =>
    rw [Finset.prod_range_succ]
    have := (ih fun i hi => h i (by omega)).mul (h j (by omega))
    simpa [Nat.succ_mul] using this

/-- Bounded dyadic rationals. -/
theorem of_rat {E : ℕ} {q : ℚ} {M : ℕ} (hq : ∃ N : ℤ, q = N / 2 ^ E) (hM : |q| ≤ 2 ^ M) :
    DyB E (E + M) (q : ℝ) := by
  obtain ⟨N, rfl⟩ := hq
  refine ⟨N, by push_cast; rfl, ?_⟩
  have h2 : (0 : ℚ) < 2 ^ E := by positivity
  rw [abs_div, abs_of_pos h2, div_le_iff₀ h2, ← pow_add] at hM
  have : ((N.natAbs : ℕ) : ℚ) ≤ ((2 ^ (M + E) : ℕ) : ℚ) := by
    push_cast; rw [Nat.cast_natAbs]; simpa using hM
  have := (Nat.cast_le (α := ℚ)).1 this
  rw [Nat.add_comm E M]; exact this

end DyB

end DetPermanentApprox.RAM.BT

namespace DetPermanentApprox.RAM.BT
open DetPermanentApprox.Main

theorem DyB.sumFin {ι : Type} {E F : ℕ} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, DyB E F (f i)) :
    DyB E (F + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DyB.zero E F
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := (h a (Finset.mem_insert_self a s)).monoF (show F ≤ F + s.card by omega)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := h1.add h2
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem DyB.prodFin {ι : Type} {E F : ℕ} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, DyB E F (f i)) :
    DyB (s.card * E) (s.card * F) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DyB.one 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    have e1 : (s.card + 1) * E = E + s.card * E := by ring
    have e2 : (s.card + 1) * F = F + s.card * F := by ring
    rw [e1, e2]; exact this

/-- A length bound gives a magnitude bound. -/
theorem LenLe.abs_le {L : ℕ} {v : ℝ} (h : LenLe L v) : |v| ≤ 2 ^ L := by
  obtain ⟨q, rfl, hq⟩ := h
  have hn : q.num.natAbs < 2 ^ L := by
    have : q.num.natAbs.size ≤ L := by unfold rationalLength at hq; omega
    exact Nat.size_le.1 this
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have : |q| ≤ 2 ^ L := by
    rw [← Rat.num_div_den q, abs_div]
    have h1 : |(q.num : ℚ)| ≤ 2 ^ L := by
      have h2 : |q.num| ≤ 2 ^ L := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hn.le
      rw [← Int.cast_abs]; exact_mod_cast h2
    rw [abs_of_pos (by positivity : (0 : ℚ) < q.den)]
    calc |(q.num : ℚ)| / q.den ≤ |(q.num : ℚ)| / 1 := by
          apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos hd
      _ ≤ 2 ^ L := by simpa using h1
  exact_mod_cast this

theorem LenLe.natLe {N M : ℕ} (h : N ≤ M) : LenLe (M.size + 2) (N : ℝ) := by
  refine ⟨N, by simp, ?_⟩
  rw [rationalLength_natCast]
  have := Nat.size_le_size h
  omega

theorem LenLe.intAbs {k : ℤ} {F : ℕ} (h : k.natAbs ≤ 2 ^ F) : LenLe (F + 2) (k : ℝ) := by
  have := (DyB.len (E := 0) (F := F) (v := (k : ℝ)) ⟨k, by simp, h⟩)
  simpa using this

/-- Sums with at most one nonzero term. -/
theorem LenLe.sum_sparse {L : ℕ} (f : ℕ → ℝ) (J : ℕ) (hL : 2 ≤ L) (h : ∀ j < J, LenLe L (f j))
    (hs : ∀ j < J, ∀ j' < J, f j ≠ 0 → f j' ≠ 0 → j = j') :
    LenLe L (∑ j ∈ Finset.range J, f j) := by
  have key : ∀ J' ≤ J, (∑ j ∈ Finset.range J', f j = 0) ∨
      ∃ j < J, ∑ j ∈ Finset.range J', f j = f j := by
    intro J' hJ'
    induction J' with
    | zero => left; simp
    | succ J' ih =>
      rw [Finset.sum_range_succ]
      by_cases hJ : f J' = 0
      · rw [hJ, add_zero]; exact ih (by omega)
      · right; refine ⟨J', by omega, ?_⟩
        have : ∑ j ∈ Finset.range J', f j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            by_contra hj0
            simp at hj
            have := hs j (by omega) J' (by omega) hj0 hJ
            omega
        rw [this, zero_add]
  rcases key J le_rfl with h0 | ⟨j, hj, hj'⟩
  · rw [h0]; exact LenLe.zero.mono hL
  · rw [hj']; exact h j hj

end DetPermanentApprox.RAM.BT

end

-- ===== Sol_BTRACE_upd =====
section

/-!
BTRACE: length bounds for the values written by the floor/ceiling macros and by the update pass.
-/

namespace DetPermanentApprox.RAM.BT
open DetPermanentApprox.Main DetPermanentApprox.RAM

theorem len_two_pow (k : ℕ) : LenLe (k + 2) ((2 : ℝ) ^ k) := by
  have := LenLe.nat (N := 2 ^ k) (F := k) le_rfl
  simpa using this

theorem len_inv_two_pow (k : ℕ) : LenLe (k + 4) (1 / (2 : ℝ) ^ k) := by
  have := LenLe.one.div (len_two_pow k)
  exact this.mono (by omega)

theorem nat_le_of_real {a F : ℕ} {Y : ℝ} (h : (a : ℝ) ≤ Y) (hY : Y ≤ 2 ^ F) : a ≤ 2 ^ F := by
  have : (a : ℝ) ≤ ((2 ^ F : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem floorVals_len {LY : ℕ} {Y : ℝ} (hY : LenLe LY Y) :
    ∀ v ∈ FloorVals Y, LenLe (4 * LY + 16) v := by
  have hab := hY.abs_le
  have h1 : (1 : ℝ) ≤ 2 ^ LY := one_le_pow₀ (by norm_num)
  intro v hv
  rcases hv with rfl | ⟨a, ha, rfl | rfl | rfl⟩
  · have := LenLe.one.div (LenLe.nat (N := 2) (F := 1) (by norm_num))
    simpa using this.mono (by omega)
  · have : a ≤ 2 ^ (LY + 2) := nat_le_of_real ha (by
      rw [pow_add]; have := (abs_le.1 hab).2; nlinarith)
    exact (LenLe.nat this).mono (by omega)
  · have : a ≤ 2 ^ (LY + 2) := nat_le_of_real ha (by
      rw [pow_add]; have := (abs_le.1 hab).2; nlinarith)
    exact ((LenLe.nat this).sub hY).mono (by omega)
  · have : a ≤ 2 ^ (LY + 2) := nat_le_of_real ha (by
      rw [pow_add]; have := (abs_le.1 hab).2; nlinarith)
    exact ((LenLe.nat this).sub LenLe.one).mono (by omega)

theorem natFloor_len {LY : ℕ} {Y : ℝ} (hY : LenLe LY Y) : LenLe (LY + 2) ((⌊Y⌋₊ : ℕ) : ℝ) := by
  have hab := hY.abs_le
  apply LenLe.nat
  by_cases h0 : 0 ≤ Y
  · exact nat_le_of_real (Nat.floor_le h0) ((le_abs_self Y).trans hab)
  · rw [Nat.floor_of_nonpos (by linarith)]; positivity

theorem ceilVals_len {LY : ℕ} {Y : ℝ} (hY : LenLe LY Y) :
    ∀ v ∈ CeilVals Y, LenLe (4 * LY + 16) v := by
  intro v hv
  rcases hv with hv | hv
  · exact floorVals_len hY v hv
  · have hf := natFloor_len hY
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact (hY.sub hf).mono (by omega)
    · exact LenLe.one.mono (by omega)
    · have hab := hY.abs_le
      apply (LenLe.nat (F := LY + 1) _).mono (by omega)
      have h1 : (1 : ℝ) ≤ 2 ^ LY := one_le_pow₀ (by norm_num)
      have : ((⌊Y⌋₊ : ℕ) : ℝ) ≤ 2 ^ LY := by
        by_cases h0 : 0 ≤ Y
        · exact (Nat.floor_le h0).trans ((le_abs_self Y).trans hab)
        · rw [Nat.floor_of_nonpos (by linarith)]; simp
      refine nat_le_of_real (Y := (⌊Y⌋₊ : ℝ) + 1) (by push_cast; exact le_refl _) ?_
      rw [pow_succ]; linarith

theorem floorIntVals_len {LY : ℕ} {Y : ℝ} (hY : LenLe LY Y) :
    ∀ v ∈ FloorIntVals Y, LenLe (4 * LY + 16) v := by
  intro v hv
  rcases hv with (hv | hv) | hv
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact LenLe.zero.mono (by omega)
    · exact hY.neg.mono (by omega)
    · apply LenLe.neg
      have hab := hY.abs_le
      apply (LenLe.nat (F := LY + 1) _).mono (by omega)
      have h1 : (1 : ℝ) ≤ 2 ^ LY := one_le_pow₀ (by norm_num)
      have : ((⌈-Y⌉₊ : ℕ) : ℝ) ≤ 2 ^ LY + 1 := by
        by_cases h0 : 0 ≤ -Y
        · have := Nat.ceil_lt_add_one h0
          have := neg_le_abs Y
          linarith
        · rw [Nat.ceil_eq_zero.2 (by linarith)]; simp; linarith
      exact nat_le_of_real this (by rw [pow_succ]; linarith)
  · exact floorVals_len hY v hv
  · exact ceilVals_len hY.neg v hv

/-- Bound for all values written by one iteration of the update pass. -/
def updBound (Lg Lx gp se R : ℕ) : ℕ := 16 * (Lg + Lx + gp + se + R + 20)

theorem intFloor_len {LY : ℕ} {Y : ℝ} (hY : LenLe LY Y) : LenLe (LY + 3) ((⌊Y⌋ : ℤ) : ℝ) := by
  have hab := hY.abs_le
  apply LenLe.intAbs
  have h1 : (1 : ℝ) ≤ 2 ^ LY := one_le_pow₀ (by norm_num)
  have hfl := Int.floor_le Y
  have hlt := Int.lt_floor_add_one Y
  have : |((⌊Y⌋ : ℤ) : ℝ)| ≤ 2 ^ (LY + 1) := by
    rw [abs_le]; rw [abs_le] at hab; rw [pow_succ]; constructor <;> linarith
  have : (((⌊Y⌋).natAbs : ℕ) : ℝ) ≤ ((2 ^ (LY + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs]; push_cast; simpa using this
  exact_mod_cast this

theorem updVals_len {Lg Lx gp se R : ℕ} {g xv : ℝ} (hg : LenLe Lg g) (hx : LenLe Lx xv) :
    ∀ v ∈ UpdVals (2 ^ gp) (1 / 2 ^ se) (2 ^ (2 * R)) (1 / 2 ^ (2 * R)) xv g,
      LenLe (updBound Lg Lx gp se R) v := by
  have hP2 := len_two_pow gp
  have hY := hg.mul hP2
  have hgr := (intFloor_len hY).div hP2
  have hh := len_inv_two_pow se
  have hhg := hh.mul hgr
  have h1h := LenLe.one.sub hhg
  have hq := hx.mul h1h
  have hlo := len_inv_two_pow (2 * R)
  have hhi := len_two_pow (2 * R)
  have hmx : LenLe (2 * R + 4 + (Lx + (2 * 2 + 2 * (se + 4 + (Lg + (gp + 2) + 3 + (gp + 2)))))) _ :=
    LenLe.max' (hlo.mono (Nat.le_add_right _ _)) (hq.mono (Nat.le_add_left _ _))
  intro v hv
  unfold updBound
  rcases hv with hv | hv
  · exact (floorIntVals_len hY v hv).mono (by omega)
  · simp only [updList, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact hg.mono (by omega)
    · exact hY.mono (by omega)
    · exact hgr.mono (by omega)
    · exact hhg.mono (by omega)
    · exact LenLe.one.mono (by omega)
    · exact h1h.mono (by omega)
    · exact hx.mono (by omega)
    · exact hq.mono (by omega)
    · exact (hlo.sub hq).mono (by omega)
    · exact LenLe.zero.mono (by omega)
    · exact hlo.mono (by omega)
    · exact hhi.mono (by omega)
    · exact hmx.mono (by omega)
    · exact (hmx.sub hhi).mono (by omega)
    · unfold updF
      exact (LenLe.min' (hhi.mono (Nat.le_add_right _ _)) (hmx.mono (Nat.le_add_left _ _))).mono
        (by omega)

end DetPermanentApprox.RAM.BT

end

-- ===== Sol_BTRACE_params =====
section

/-!
BTRACE: the parameters of phase B are natural numbers (or `1/2^k`) and all the values written by
`paramProg` have length at most `LParam n p s = 4 * E0 n p s + 28`.
-/

namespace DetPermanentApprox.RAM.BT
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.RAM

noncomputable section

/-- `1/δ = 16 · 2^s · (s+1)`. -/
def Dd (s : ℕ) : ℕ := 16 * 2 ^ s * (s + 1)

theorem delta_inv (s : ℕ) : ((delta s)⁻¹ : ℚ) = (Dd s : ℚ) := by
  unfold delta eta alpha Dd; push_cast; field_simp

/-- `boxRadius = 2 n² (n+p)/δ` as a natural number. -/
def Y0 (n p s : ℕ) : ℕ := 2 * n * n * (n + p) * Dd s

theorem boxRadius_eq (n p s : ℕ) : boxRadius n p s = (Y0 n p s : ℚ) := by
  unfold boxRadius Y0; rw [div_eq_mul_inv, delta_inv]; push_cast; ring

theorem boxInt_eq (n p s : ℕ) : boxInt n p s = Y0 n p s := by
  unfold boxInt; rw [boxRadius_eq, Nat.ceil_natCast]

/-- The argument of the ceiling defining `rounds`, as a natural number. -/
def yRn (n p s : ℕ) : ℕ := 4 * n * Y0 n p s * Y0 n p s * 2 ^ stepExp n p s * (16 * 2 ^ s)

theorem rounds_eq (n p s : ℕ) : rounds n p s = yRn n p s + 1 := by
  unfold rounds
  have : (4 * (n : ℚ) * boxRadius n p s ^ 2 * 2 ^ stepExp n p s * (16 * 2 ^ s) : ℚ) =
      (yRn n p s : ℚ) := by rw [boxRadius_eq]; unfold yRn; push_cast; ring
  rw [this, Nat.ceil_natCast]

theorem yBox_eq (n p s : ℕ) : yBox n p s = (Y0 n p s : ℝ) := by
  unfold yBox; rw [boxRadius_eq]; simp

theorem yRounds_eq (n p s : ℕ) : yRounds n p s = (yRn n p s : ℝ) := by
  unfold yRounds; rw [boxRadius_eq]; unfold yRn; push_cast; ring

/-- Exponent bounding all natural-number parameters. -/
def E0 (n p s : ℕ) : ℕ :=
  64 + 4 * n + 2 * p + 4 * s + 2 * Y0 n p s + stepExp n p s + gradPrec n p s

/-- Length bound of the values written by `paramProg`. -/
def LParam (n p s : ℕ) : ℕ := 4 * E0 n p s + 28

theorem pw {a x b y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) : a * b ≤ 2 ^ (x + y) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem pws {a x b y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) : a + b ≤ 2 ^ (x + y + 1) := by
  have h1 : 2 ^ x ≤ 2 ^ (x + y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ y ≤ 2 ^ (x + y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]; omega

theorem pwm {a x E : ℕ} (ha : a ≤ 2 ^ x) (h : x ≤ E) : a ≤ 2 ^ E :=
  ha.trans (Nat.pow_le_pow_right (by norm_num) h)

theorem self_le (a : ℕ) : a ≤ 2 ^ a := (Nat.lt_two_pow_self).le

theorem Dd_le (s : ℕ) : Dd s ≤ 2 ^ (4 + s + s) := by
  unfold Dd
  have : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
  calc 16 * 2 ^ s * (s + 1) ≤ 16 * 2 ^ s * 2 ^ s := Nat.mul_le_mul_left _ this
    _ = 2 ^ (4 + s + s) := by rw [pow_add, pow_add]; norm_num

theorem Y0_le (n p s : ℕ) : Y0 n p s ≤ 2 ^ (Y0 n p s) := self_le _

theorem lenNat {E : ℕ} {v : ℝ} (M : ℕ) (hv : v = (M : ℝ)) (hM : M ≤ 2 ^ E) : LenLe (E + 2) v := by
  rw [hv]; exact LenLe.nat hM

/-- All natural-number entries of `paramList` are at most `2 ^ E0`. -/
theorem paramList_len (n p s : ℕ) : ∀ v ∈ paramList n p s, LenLe (LParam n p s) v := by
  intro v hv
  have hn := self_le n; have hp := self_le p; have hnp := self_le (n + p)
  have hD := Dd_le s; have hY := Y0_le n p s
  have hs : 2 ^ s ≤ 2 ^ s := le_rfl
  have hse : 2 ^ stepExp n p s ≤ 2 ^ stepExp n p s := le_rfl
  have c2 : (2 : ℕ) ≤ 2 ^ 1 := by norm_num
  have c4 : (4 : ℕ) ≤ 2 ^ 2 := by norm_num
  have c16 : (16 : ℕ) ≤ 2 ^ 4 := by norm_num
  have c32 : (32 : ℕ) ≤ 2 ^ 5 := by norm_num
  have c64 : (64 : ℕ) ≤ 2 ^ 6 := by norm_num
  have c108 : (108 : ℕ) ≤ 2 ^ 7 := by norm_num
  have c768 : (768 : ℕ) ≤ 2 ^ 10 := by norm_num
  have hB : boxInt n p s ≤ 2 ^ Y0 n p s := by rw [boxInt_eq]; exact hY
  have hE : ∀ {M x : ℕ}, M ≤ 2 ^ x → x ≤ E0 n p s → LenLe (LParam n p s) (M : ℝ) := fun h hx =>
    (LenLe.nat (pwm h hx)).mono (by unfold LParam; omega)
  have hEv : ∀ {M x : ℕ} {v : ℝ}, v = (M : ℝ) → M ≤ 2 ^ x → x ≤ E0 n p s →
      LenLe (LParam n p s) v := fun hv h hx => hv ▸ hE h hx
  have hinv : ∀ k ≤ E0 n p s, LenLe (LParam n p s) (1 / ((2 ^ k : ℕ) : ℝ)) := fun k hk => by
    have := len_inv_two_pow k; push_cast; exact this.mono (by unfold LParam; omega)
  have hBY : 2 * boxInt n p s ≤ 2 * Y0 n p s := by rw [boxInt_eq]
  unfold paramList at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hEv (M := 2) (by norm_num) c2 (by unfold E0; omega)
  · exact hEv (M := 2 * n) (by push_cast; ring) (pw c2 hn) (by unfold E0; omega)
  · exact hEv (M := 2 * n * n) (by push_cast; ring) (pw (pw c2 hn) hn) (by unfold E0; omega)
  · exact hEv (M := n + p) (by push_cast; ring) hnp (by unfold E0; omega)
  · exact hEv (M := 2 * n * n * (n + p)) (by push_cast; ring) (pw (pw (pw c2 hn) hn) hnp)
      (by unfold E0; omega)
  · exact hEv (M := Dd s) (by rw [delta_inv]; push_cast; rfl) hD (by unfold E0; omega)
  · exact hEv (M := Y0 n p s) (by rw [delta_inv]; unfold Y0; push_cast; ring) hY
      (by unfold E0; omega)
  · exact hEv (M := 768 * 2 ^ s) rfl (pw c768 hs) (by unfold E0; omega)
  · exact hEv (M := 768 * 2 ^ s * n) (by push_cast; ring) (pw (pw c768 hs) hn) (by unfold E0; omega)
  · exact hEv (M := nGrad n p s) rfl (pw (pw (pw c768 hs) hn) hB) (by unfold E0; omega)
  · exact hEv (M := 108) (by norm_num) c108 (by unfold E0; omega)
  · exact hEv (M := 108 * n) (by push_cast; ring) (pw c108 hn) (by unfold E0; omega)
  · exact hEv (M := 108 * n * boxInt n p s) (by push_cast; ring) (pw (pw c108 hn) hB)
      (by unfold E0; omega)
  · exact hEv (M := 32) (by norm_num) c32 (by unfold E0; omega)
  · exact hEv (M := 32 * n) (by push_cast; ring) (pw c32 hn) (by unfold E0; omega)
  · exact hEv (M := 108 * n * boxInt n p s + 32 * n) (by push_cast; ring)
      (pws (pw (pw c108 hn) hB) (pw c32 hn)) (by unfold E0; omega)
  · exact hEv (M := 64 * 2 ^ s) rfl (pw c64 hs) (by unfold E0; omega)
  · exact hEv (M := nStep n p s) rfl (pw (pw c64 hs) (pws (pw (pw c108 hn) hB) (pw c32 hn)))
      (by unfold E0; omega)
  · exact hEv (M := 4) (by norm_num) c4 (by unfold E0; omega)
  · exact hEv (M := 4 * n) (by push_cast; ring) (pw c4 hn) (by unfold E0; omega)
  · exact hEv (M := 4 * n * Y0 n p s) (by rw [yBox_eq]; push_cast; ring) (pw (pw c4 hn) hY)
      (by unfold E0; omega)
  · exact hEv (M := 4 * n * Y0 n p s * Y0 n p s) (by rw [yBox_eq]; push_cast; ring)
      (pw (pw (pw c4 hn) hY) hY) (by unfold E0; omega)
  · exact hEv (M := 4 * n * Y0 n p s * Y0 n p s * 2 ^ stepExp n p s) (by rw [yBox_eq]; push_cast; ring)
      (pw (pw (pw (pw c4 hn) hY) hY) hse) (by unfold E0; omega)
  · exact hEv (M := 16 * 2 ^ s) rfl (pw c16 hs) (by unfold E0; omega)
  · exact hEv (M := yRn n p s) (yRounds_eq n p s)
      (pw (pw (pw (pw (pw c4 hn) hY) hY) hse) (pw c16 hs)) (by unfold E0; omega)
  · exact hEv (M := 1) (by norm_num) (show 1 ≤ 2 ^ 0 by norm_num) (by unfold E0; omega)
  · have hyR := pw (pw (pw (pw (pw c4 hn) hY) hY) hse) (pw c16 hs)
    have hR := pws hyR (show 1 ≤ 2 ^ 0 by norm_num)
    rw [← yRn, ← rounds_eq] at hR
    exact hEv (M := rounds n p s) rfl hR (by unfold E0; omega)
  · exact hinv _ (by unfold E0; omega)
  · exact hEv (M := 2 * boxInt n p s) rfl (pw c2 hB) (by unfold E0; omega)
  · exact hinv _ (by unfold E0; omega)

section bounds
variable (n p s : ℕ)

theorem nGrad_le : nGrad n p s ≤ 2 ^ E0 n p s := by
  have hB : boxInt n p s ≤ 2 ^ Y0 n p s := by rw [boxInt_eq]; exact Y0_le n p s
  exact pwm (pw (pw (pw (show 768 ≤ 2 ^ 10 by norm_num) (le_refl (2 ^ s))) (self_le n)) hB)
    (by unfold E0; omega)

theorem nStep_le : nStep n p s ≤ 2 ^ E0 n p s := by
  have hB : boxInt n p s ≤ 2 ^ Y0 n p s := by rw [boxInt_eq]; exact Y0_le n p s
  exact pwm (pw (pw (show 64 ≤ 2 ^ 6 by norm_num) (le_refl (2 ^ s)))
    (pws (pw (pw (show 108 ≤ 2 ^ 7 by norm_num) (self_le n)) hB)
      (pw (show 32 ≤ 2 ^ 5 by norm_num) (self_le n)))) (by unfold E0; omega)

theorem yRn_le : yRn n p s ≤ 2 ^ E0 n p s :=
  pwm (pw (pw (pw (pw (pw (show 4 ≤ 2 ^ 2 by norm_num) (self_le n)) (Y0_le n p s)) (Y0_le n p s))
    (le_refl (2 ^ stepExp n p s))) (pw (show 16 ≤ 2 ^ 4 by norm_num) (le_refl (2 ^ s))))
    (by unfold E0; omega)

theorem Y0_le' : Y0 n p s ≤ 2 ^ E0 n p s := pwm (Y0_le n p s) (by unfold E0; omega)

theorem rounds_le : rounds n p s ≤ 2 ^ (E0 n p s + 1) := by
  rw [rounds_eq, pow_succ]; have := yRn_le n p s
  have : 1 ≤ 2 ^ E0 n p s := Nat.one_le_two_pow
  omega

end bounds

theorem clogVals_len {N E : ℕ} (hN : N ≤ 2 ^ E) : ∀ v ∈ ClogVals N, LenLe (E + 2) v := by
  rintro v ⟨j, hj, hv⟩
  have hjE : j ≤ E := hj.trans (Nat.clog_le_of_le_pow hN)
  have h2j : 2 ^ j ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hjE
  rcases hv with rfl | rfl | rfl
  · exact LenLe.nat h2j
  · exact LenLe.nat ((self_le j).trans h2j)
  · have h1 : ((N : ℤ) - ((2 ^ j : ℕ) : ℤ)).natAbs ≤ max N (2 ^ j) := by
      generalize 2 ^ j = t; omega
    have := LenLe.intAbs (k := (N : ℤ) - ((2 ^ j : ℕ) : ℤ)) (F := E) (h1.trans (max_le hN h2j))
    push_cast at this ⊢; exact this

theorem pow2Vals_len {K E : ℕ} (hK : K ≤ E) : ∀ v ∈ Pow2Vals K, LenLe (E + 2) v := by
  rintro v ⟨j, hj, hv⟩
  have h2j : 2 ^ j ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (hj.trans hK)
  rcases hv with rfl | rfl
  · exact LenLe.nat h2j
  · exact LenLe.nat (((Nat.sub_le K j).trans (self_le K)).trans
      (Nat.pow_le_pow_right (by norm_num) hK))

/-- **All values written by `paramProg` have length at most `LParam`.** -/
theorem paramVals_len (n p s : ℕ) : ∀ v ∈ ParamVals n p s, LenLe (LParam n p s) v := by
  intro v hv
  have hc : ∀ {Y : ℝ} {M : ℕ}, Y = (M : ℝ) → M ≤ 2 ^ E0 n p s → ∀ v ∈ CeilVals Y,
      LenLe (LParam n p s) v := fun hY hM v hv => by
    have := ceilVals_len (hY ▸ LenLe.nat hM) v hv
    exact this.mono (by unfold LParam; omega)
  have hl : ∀ {N : ℕ}, N ≤ 2 ^ E0 n p s → ∀ v ∈ ClogVals N, LenLe (LParam n p s) v :=
    fun hN v hv => (clogVals_len hN v hv).mono (by unfold LParam; omega)
  have hq : ∀ {K : ℕ}, K ≤ E0 n p s → ∀ v ∈ Pow2Vals K, LenLe (LParam n p s) v :=
    fun hK v hv => (pow2Vals_len hK v hv).mono (by unfold LParam; omega)
  unfold ParamVals at hv
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hv
  rcases hv with ((((((hv | hv) | hv) | hv) | hv) | hv) | hv) | hv
  · exact paramList_len n p s v hv
  · exact hc (yBox_eq n p s) (Y0_le' n p s) v hv
  · exact hl (nGrad_le n p s) v hv
  · exact hl (nStep_le n p s) v hv
  · exact hq (by unfold E0; omega) v hv
  · exact hc (yRounds_eq n p s) (yRn_le n p s) v hv
  · exact hq (by unfold E0; omega) v hv
  · exact hq (by rw [boxInt_eq]; unfold E0; omega) v hv

end

end DetPermanentApprox.RAM.BT

end


