-- Prove2me | Definitions.hex_c4.hex_50.Def_MBFM511_C6
-- name    : MBFM511_C6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T05:43:21.683942+00:00
-- url     : https://prove2.me/theorems/c4507aa7-bb14-52a6-8a51-2d84785d550a
-- title:
--   Theorem 5.11 program library (C6)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 5.11 mechanism (Multidimensional Budget-Feasible Mechanism Design, Sections 5 and 8). It contains the modified XOS-Gen mechanism with an approximate $V_1$ (universal budget feasibility and the value bound), the $(2+\varepsilon)$-approximation of $V^*(A)$ for superadditive costs and monotone XOS valuations (enumeration of small sets plus a constrained-demand sweep), the high-level program realizing the mixture, and the correctness, work bounds and output law of each program stage. It builds on the Theorem 4.7 library `MBFM47_C7` and is consumed by the proof of `MultidimBFM.theorem_5_11_v3_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Neogi–Pashkovich–Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.11 and Section 8.1 (polynomial-time implementation)

import Definitions.hex_e6.hex_6f.Def_MBFM511_C5

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47

theorem S23_size_mul (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

theorem S23_size_add (x y : ℕ) : Nat.size (x + y) ≤ max (Nat.size x) (Nat.size y) + 1 := by
  rw [Nat.size_le, pow_succ]
  have h1 := Nat.lt_size_self x; have h2 := Nat.lt_size_self y
  have h3 : 2 ^ Nat.size x ≤ 2 ^ max (Nat.size x) (Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h4 : 2 ^ Nat.size y ≤ 2 ^ max (Nat.size x) (Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega

theorem S23_bQ_frac (q : ℚ) (a : ℤ) (b : ℕ) (hb : 0 < b) (hq : q = (a : ℚ) / (b : ℚ)) :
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

theorem S23_bQ_pos (q : ℚ) : 1 ≤ bitSizeQ q := by
  unfold bitSizeQ
  have : 1 ≤ Nat.size q.den := by
    rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]; exact q.den_nz
  omega

theorem S23_bQ_mul (a b : ℚ) : bitSizeQ (a * b) ≤ bitSizeQ a + bitSizeQ b := by
  have := S23_bQ_frac (a * b) (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos) (by
    push_cast
    rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den])
  rw [Int.natAbs_mul] at this
  have := S23_size_mul a.num.natAbs b.num.natAbs
  have := S23_size_mul a.den b.den
  unfold bitSizeQ at *; omega

theorem S23_bQ_inv (a : ℚ) : bitSizeQ a⁻¹ ≤ bitSizeQ a := by
  have hb : bitSizeQ a = Nat.size a.num.natAbs + Nat.size a.den := rfl
  rw [hb]
  have e : a⁻¹ = (a.den : ℚ) / (a.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a]
    rw [inv_div]
  rcases lt_trichotomy a.num 0 with h | h | h
  · have := S23_bQ_frac a⁻¹ (-(a.den : ℤ)) (a.num.natAbs) (by omega) (by
      have : ((a.num.natAbs : ℕ) : ℚ) = -(a.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
      rw [this, e]; push_cast; simp [neg_div, div_neg])
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at this; omega
  · have : a = 0 := Rat.zero_of_num_zero h
    subst this; simp [bitSizeQ]
  · have := S23_bQ_frac a⁻¹ ((a.den : ℤ)) (a.num.natAbs) (by omega) (by
      have : ((a.num.natAbs : ℕ) : ℚ) = (a.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast h)]
      rw [this, e]; push_cast; rfl)
    simp only [Int.natAbs_natCast] at this; omega

theorem S23_bQ_div (a b : ℚ) : bitSizeQ (a / b) ≤ bitSizeQ a + bitSizeQ b := by
  rw [div_eq_mul_inv]; have := S23_bQ_mul a b⁻¹; have := S23_bQ_inv b; omega

theorem S23_bQ_add (a b : ℚ) : bitSizeQ (a + b) ≤ 2 * (bitSizeQ a + bitSizeQ b) + 1 := by
  have := S23_bQ_frac (a + b) (a.num * b.den + b.num * a.den) (a.den * b.den)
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
  have := S23_size_add (a.num.natAbs * b.den) (b.num.natAbs * a.den)
  have := S23_size_mul a.num.natAbs b.den
  have := S23_size_mul b.num.natAbs a.den
  have := S23_size_mul a.den b.den
  unfold bitSizeQ at *; omega

theorem S23_bQ_neg (a : ℚ) : bitSizeQ (-a) = bitSizeQ a := by
  simp [bitSizeQ]

theorem S23_bQ_sub (a b : ℚ) : bitSizeQ (a - b) ≤ 2 * (bitSizeQ a + bitSizeQ b) + 1 := by
  rw [sub_eq_add_neg]; have := S23_bQ_add a (-b); rw [S23_bQ_neg] at this; exact this

theorem S23_bQ_nat (j : ℕ) : bitSizeQ (j : ℚ) = Nat.size j + 1 := by
  simp [bitSizeQ]

theorem S23_bQ_nat_le (j : ℕ) : bitSizeQ (j : ℚ) ≤ j + 1 := by
  rw [S23_bQ_nat]; have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := j)); omega

theorem S23_bQ_zero : bitSizeQ (0 : ℚ) = 1 := by simp [bitSizeQ]
theorem S23_bQ_one : bitSizeQ (1 : ℚ) = 2 := by simp [bitSizeQ]
theorem S23_bQ_two : bitSizeQ (2 : ℚ) = 3 := by
  have := S23_bQ_nat 2; simp at this; rw [this]; decide

theorem S23_ixOf (j : ℕ) : ixOf (j : ℚ) = some j := by
  simp [ixOf]

def S23_Sp (L : Lay) (O : Oracle) (S : St) (h : HS) (Q : HS → Prop) : Prop := ∃ h', Runs L O S h h' ∧ Q h'

def S23_bumpW (h : HS) (d : ℕ) : HS := { h with w := h.w + d }

section SpRules
variable {L : Lay} {O : Oracle}

theorem S23_Sp.mono {S h Q Q'} (H : S23_Sp L O S h Q) (hQ : ∀ h', Q h' → Q' h') : S23_Sp L O S h Q' := by
  obtain ⟨h', r, q⟩ := H; exact ⟨h', r, hQ _ q⟩

theorem S23_Sp.seq {s t h Q} (H : S23_Sp L O s h (fun h1 => S23_Sp L O t h1 Q)) : S23_Sp L O (.seq s t) h Q := by
  obtain ⟨h1, r1, h2, r2, q⟩ := H; exact ⟨h2, Runs.seq r1 r2, q⟩

theorem S23_Sp.skip {h Q} (H : Q h) : S23_Sp L O .skip h Q := ⟨h, Runs.skip, H⟩

theorem S23_Sp.const {x q h Q} (hx : x < 32)
    (H : Q { h with sc := P47.upd h.sc x q, w := h.w + (20 + bitSizeQ q) }) : S23_Sp L O (.const x q) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, if_true]⟩, H⟩

theorem S23_Sp.add {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := P47.upd h.sc x (h.sc y + h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y + h.sc z)) }) :
    S23_Sp L O (.add x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem S23_Sp.sub {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := P47.upd h.sc x (h.sc y - h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y - h.sc z)) }) :
    S23_Sp L O (.sub x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem S23_Sp.mul {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := P47.upd h.sc x (h.sc y * h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y * h.sc z)) }) :
    S23_Sp L O (.mul x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem S23_Sp.div {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := P47.upd h.sc x (h.sc y / h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y / h.sc z)) }) :
    S23_Sp L O (.div x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem S23_Sp.ld {x o i h Q} (j : ℕ) (hx : x < 32) (ho : o < 16) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with sc := P47.upd h.sc x (h.ar o j), w := h.w + (L.CW + bitSizeQ (h.ar o j)) }) :
    S23_Sp L O (.ld x o i) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, ho, hi, and_self, if_true, hj, S23_ixOf, hjN]⟩, H⟩

theorem S23_Sp.st {o i x h Q} (j : ℕ) (hx : x < 32) (ho : o < 16) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with ar := upd2 h.ar o j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    S23_Sp L O (.st o i x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, ho, hi, and_self, if_true, hj, S23_ixOf, hjN]⟩, H⟩

theorem S23_Sp.qst {i x h Q} (j : ℕ) (hx : x < 32) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with qb := P47.upd h.qb j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    S23_Sp L O (.qst i x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, hi, and_self, if_true, hj, S23_ixOf, hjN]⟩, H⟩

theorem S23_Sp.rld {x i h Q} (j : ℕ) (hx : x < 32) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with sc := P47.upd h.sc x (h.rb j), w := h.w + (L.CW + bitSizeQ (h.rb j)) }) :
    S23_Sp L O (.rld x i) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, hi, and_self, if_true, hj, S23_ixOf, hjN]⟩, H⟩

theorem S23_Sp.query {l h Q} (len : ℕ) (hl : l < 32) (hj : h.sc l = (len : ℚ)) (hjN : len ≤ L.N)
    (H : Q { h with rb := ansBuf h (O (qList h len)), w := h.w + (L.CW + bitSizeQ (h.sc l) + listBits (qList h len) + listBits (O (qList h len))) }) :
    S23_Sp L O (.query l) h Q :=
  ⟨_, ⟨1, by simp only [exe, hl, if_true, hj, S23_ixOf, hjN]⟩, H⟩

theorem S23_Sp.ost {i x h Q} (j : ℕ) (hx : x < 32) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with out := P47.upd h.out j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    S23_Sp L O (.ost i x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, hi, and_self, if_true, hj, S23_ixOf, hjN]⟩, H⟩

theorem S23_Sp.olen {x h Q} (hx : x < 32)
    (H : Q { h with olen := h.sc x, w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    S23_Sp L O (.olen x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, if_true]⟩, H⟩

theorem S23_Sp.ite_t {x y s t h Q} (hx : x < 32) (hy : y < 32) (hc : h.sc x < h.sc y)
    (H : S23_Sp L O s (testW L h x y) Q) : S23_Sp L O (.ite x y s t) h Q := by
  obtain ⟨h', r, q⟩ := H; exact ⟨h', Runs.ite_t hx hy hc r, q⟩

theorem S23_Sp.ite_f {x y s t h Q} (hx : x < 32) (hy : y < 32) (hc : ¬ h.sc x < h.sc y)
    (H : S23_Sp L O t (testW L h x y) Q) : S23_Sp L O (.ite x y s t) h Q := by
  obtain ⟨h', r, q⟩ := H; exact ⟨h', Runs.ite_f hx hy hc r, q⟩

def S23_tC (L : Lay) (h : HS) (x y : ℕ) : ℕ := L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)

theorem S23_testW_eq (h : HS) (x y : ℕ) : testW L h x y = S23_bumpW h (S23_tC L h x y) := rfl

theorem S23_Sp.ifEq_eq {x y s t h Q} (hx : x < 32) (hy : y < 32) (he : h.sc x = h.sc y)
    (H : S23_Sp L O s (S23_bumpW h (2 * S23_tC L h x y)) Q) : S23_Sp L O (ifEq x y s t) h Q := by
  unfold ifEq
  refine S23_Sp.ite_f hx hy (by rw [he]; exact lt_irrefl _) (S23_Sp.ite_f hy hx ?_ ?_)
  · simp [testW, he]
  · have e : testW L (testW L h x y) y x = S23_bumpW h (2 * S23_tC L h x y) := by
      simp only [testW, S23_bumpW, S23_tC, he]; congr 1; ring
    rw [e]; exact H

theorem S23_Sp.ifEq_ne {x y s t h Q} (hx : x < 32) (hy : y < 32) (he : h.sc x ≠ h.sc y)
    (H : ∀ d, d ≤ 2 * S23_tC L h x y → S23_Sp L O t (S23_bumpW h d) Q) : S23_Sp L O (ifEq x y s t) h Q := by
  unfold ifEq
  rcases lt_or_gt_of_ne he with hl | hl
  · exact S23_Sp.ite_t hx hy hl (H _ (by unfold S23_tC; omega))
  · refine S23_Sp.ite_f hx hy (not_lt.mpr hl.le) (S23_Sp.ite_t hy hx (by simpa [testW] using hl) ?_)
    have e : testW L (testW L h x y) y x = S23_bumpW h (2 * S23_tC L h x y) := by
      simp only [testW, S23_bumpW, S23_tC]; congr 1; ring
    rw [e]; exact H _ le_rfl

theorem S23_Sp.forUp {i bnd body h0 Q} (N : ℕ) (hi : i < 32) (hb : bnd < 32) (hib : i ≠ bnd)
    (hi1 : i ≠ rONE) (hN : h0.sc bnd = (N : ℚ)) (h1 : h0.sc rONE = 1) (I : ℕ → HS → Prop)
    (hI0 : I 0 { h0 with sc := P47.upd h0.sc i 0, w := h0.w + (20 + bitSizeQ 0) })
    (hstep : ∀ j < N, ∀ h, I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) → h.sc rONE = 1 →
      S23_Sp L O body (S23_bumpW h (S23_tC L h i bnd)) (fun h1 => h1.sc i = (j : ℚ) ∧ h1.sc bnd = (N : ℚ) ∧
        h1.sc rONE = 1 ∧ I (j + 1) { h1 with sc := P47.upd h1.sc i ((j : ℚ) + 1), w := h1.w + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) }))
    (hQ : ∀ h, I N h → h.sc i = (N : ℚ) → h.sc bnd = (N : ℚ) → h.sc rONE = 1 →
      Q (S23_bumpW h (S23_tC L h i bnd))) :
    S23_Sp L O (P47.forUp i bnd body) h0 Q := by
  unfold P47.forUp
  apply S23_Sp.seq; apply S23_Sp.const hi

  have key : ∀ m j h, j + m = N → I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      h.sc rONE = 1 → S23_Sp L O (.loop i bnd (.seq body (.add i i rONE))) h Q := by
    intro m
    induction m with
    | zero =>
      intro j h hj hI hi' hb' h1'
      simp only [Nat.add_zero] at hj; subst hj
      refine ⟨_, Runs.loop_exit hi hb (by rw [hi', hb']; exact lt_irrefl _), hQ h hI hi' hb' h1'⟩
    | succ m ih =>
      intro j h hj hI hi' hb' h1'
      have hjN : j < N := by omega
      have hc : h.sc i < h.sc bnd := by rw [hi', hb']; exact_mod_cast hjN
      obtain ⟨h1, r1, hi1', hb1, h11, hI1⟩ := hstep j hjN h hI hi' hb' h1'
      have hadd : Runs L O (.add i i rONE) h1 { h1 with sc := P47.upd h1.sc i ((j : ℚ) + 1), w := h1.w + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) } := by
        refine ⟨1, ?_⟩
        simp only [exe, arith, hi, show rONE < 32 by decide, and_self, if_true, hi1', h11,
          S23_bQ_one]
      have hne : ∀ q : ℚ, P47.upd h1.sc i q bnd = h1.sc bnd := fun q => by simp [P47.upd, Ne.symm hib]
      have hne1 : ∀ q : ℚ, P47.upd h1.sc i q rONE = h1.sc rONE := fun q => by simp [P47.upd, Ne.symm hi1]
      obtain ⟨hf, rf, qf⟩ := ih (j + 1) _ (by omega) hI1 (by simp [P47.upd]) (by simp only [hne, hb1])
        (by simp only [hne1, h11])
      exact ⟨hf, Runs.loop_step hi hb hc (Runs.seq r1 hadd) rf, qf⟩
  have hne : P47.upd h0.sc i 0 bnd = h0.sc bnd := by simp [P47.upd, Ne.symm hib]
  have hne1 : P47.upd h0.sc i 0 rONE = h0.sc rONE := by simp [P47.upd, Ne.symm hi1]
  exact key N 0 _ (by omega) hI0 (by simp [P47.upd]) (by simp only [hne, hN]) (by simp only [hne1, h1])

end SpRules

theorem S23_bQc (q : ℚ) (j : ℕ) (h : q = (j : ℚ)) : bitSizeQ q ≤ j + 1 := h ▸ S23_bQ_nat_le j

theorem S23_Sp.pre {L : Lay} {O : Oracle} {S h Q} (P : HS → Prop) (hP : P h)
    (H : ∀ h', P h' → S23_Sp L O S h' Q) : S23_Sp L O S h Q := H h hP

theorem S23_leader_le {n k : ℕ} (owner : Fin n → Fin k) (e : Fin n) : leader owner e ≤ e :=
  Finset.min'_le _ _ (by simp)

theorem S23_leader_owner {n k : ℕ} (owner : Fin n → Fin k) (e : Fin n) :
    owner (leader owner e) = owner e := by
  unfold leader
  exact (Finset.mem_filter.mp (Finset.min'_mem (univ.filter (fun f => owner f = owner e)) ⟨e, by simp⟩)).2

theorem S23_leader_min {n k : ℕ} (owner : Fin n → Fin k) (e g : Fin n) (hg : owner g = owner e) :
    leader owner e ≤ g :=
  Finset.min'_le _ _ (by simp [hg])

theorem S23_Sp.ofEx {L : Lay} {O : Oracle} {S h} {Q : HS → Prop} (H : ∃ h', Runs L O S h h' ∧ Q h') :
    S23_Sp L O S h Q := H

theorem S23_leader_congr {n k : ℕ} (owner : Fin n → Fin k) (x e : Fin n) (h : owner x = owner e) :
    leader owner x = leader owner e := by
  unfold leader
  congr 1
  · ext f; simp [h]

theorem S23_split_leader {n k : ℕ} (owner : Fin n → Fin k) (r : Fin n → Bool) (e : Fin n) :
    splitOf owner r (owner e) = r (leader owner e) := by
  unfold splitOf
  have hx : ∃ x, owner x = owner e := ⟨e, rfl⟩
  rw [dif_pos hx, S23_leader_congr owner _ e hx.choose_spec]

theorem S23_Sp.loopUp {L : Lay} {O : Oracle} {i bnd body h0 Q} (N : ℕ) (hi : i < 32) (hb : bnd < 32)
    (I : ℕ → HS → Prop) (hI0 : I 0 h0) (h0i : h0.sc i = 0) (h0b : h0.sc bnd = (N : ℚ))
    (hstep : ∀ j < N, ∀ h, I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      S23_Sp L O body (S23_bumpW h (S23_tC L h i bnd)) (fun h1 => h1.sc i = (j : ℚ) + 1 ∧
        h1.sc bnd = (N : ℚ) ∧ I (j + 1) h1))
    (hQ : ∀ h, I N h → h.sc i = (N : ℚ) → h.sc bnd = (N : ℚ) → Q (S23_bumpW h (S23_tC L h i bnd))) :
    S23_Sp L O (.loop i bnd body) h0 Q := by
  have key : ∀ m j h, j + m = N → I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      S23_Sp L O (.loop i bnd body) h Q := by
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

theorem S23_outr_lo {n k : ℕ} (S : Finset (Fin n)) (f : Fin k → ℚ) (e : Fin n) :
    (encSet S ++ List.ofFn f).getD e 0 = if e ∈ S then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [encSet])]
  simp [encSet]

theorem S23_outr_hi {n k : ℕ} (S : Finset (Fin n)) (f : Fin k → ℚ) (i : Fin k) :
    (encSet S ++ List.ofFn f).getD (n + i) 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [encSet])]
  simp [encSet]

theorem S23_bQ_CW (L : Lay) (j : ℕ) (hj : j ≤ L.N) : bitSizeQ (j : ℚ) ≤ L.CW := by
  rw [S23_bQ_nat]
  have h1 : Nat.size j ≤ L.AW := by unfold Lay.AW; apply Nat.size_le_size; omega
  unfold Lay.CW; omega

set_option maxHeartbeats 1000000 in
theorem S23_coin (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (M : ℕ)
    (hLN : n + 8 ≤ L.N) (hnM : n ≤ M) (o : ℕ) (ho : o < 16) (hoLD : o ≠ aLD) (hoCN : o ≠ aCN)
    (h : HS) (h1 : h.sc rONE = 1) (hn : h.sc rN = n) (hLD : LeadArr h owner)
    (hCNb : ∀ e : Fin n, bitSizeQ (h.ar aCN e) ≤ 2) :
    S23_Sp L O (forUp rE rN (seqs [.ld rT1 aLD rE, .ld rT2 aCN rT1, .st o rE rT2])) h
      (fun h' => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → h'.sc x = h.sc x) ∧
        (∀ o', o' ≠ o → h'.ar o' = h.ar o') ∧
        (∀ e : Fin n, h'.ar o e = h.ar aCN (leader owner e)) ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧ h'.qb = h.qb ∧
        h'.w ≤ h.w + (n + 1) * (20 * (L.CW + M + 100))) := by
  apply S23_Sp.forUp n (by decide) (by decide) (by decide) (by decide) hn h1
    (fun j h' => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → h'.sc x = h.sc x) ∧
        (∀ o', o' ≠ o → h'.ar o' = h.ar o') ∧
        (∀ e : Fin n, (e : ℕ) < j → h'.ar o e = h.ar aCN (leader owner e)) ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧ h'.qb = h.qb ∧
        h'.w ≤ h.w + 21 + j * (20 * (L.CW + M + 100)))
  · refine ⟨fun x hx _ _ => by simp [P47.upd, hx], fun _ _ => rfl, fun e he => absurd he (by omega),
      rfl, rfl, rfl, by simp [S23_bQ_zero]⟩
  · intro j hj h' hI hj' hN' h1'
    obtain ⟨hsc, har, hset, hout, holen, hqb, hw⟩ := hI
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := S23_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := S23_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := S23_bQ_nat_le n; omega
    have ld' : h'.ar aLD j = ((leader owner (⟨j, hj⟩ : Fin n) : ℕ) : ℚ) := by
      rw [har _ (Ne.symm hoLD)]; exact hLD ⟨j, hj⟩
    have bl : bitSizeQ (((leader owner (⟨j, hj⟩ : Fin n) : ℕ) : ℚ)) ≤ M + 1 := by
      have := S23_bQ_nat_le (leader owner (⟨j, hj⟩ : Fin n) : ℕ)
      have := (leader owner (⟨j, hj⟩ : Fin n)).2; omega
    have cn' : h'.ar aCN (leader owner (⟨j, hj⟩ : Fin n) : ℕ) =
        h.ar aCN (leader owner (⟨j, hj⟩ : Fin n)) := by rw [har _ (Ne.symm hoCN)]
    have bc := hCNb (leader owner (⟨j, hj⟩ : Fin n))
    have hlt := (leader owner (⟨j, hj⟩ : Fin n)).2
    simp only [seqs]
    apply S23_Sp.seq
    apply S23_Sp.ld j (by decide) (by decide) (by decide) (by simp [S23_bumpW, hj']) (by omega)
    apply S23_Sp.seq
    apply S23_Sp.ld (leader owner (⟨j, hj⟩ : Fin n) : ℕ) (by decide) (by decide) (by decide)
      (by simp [P47.upd, S23_bumpW, ld']) (by omega)
    apply S23_Sp.st j (by decide) ho (by decide) (by simp [P47.upd, S23_bumpW, hj']) (by omega)
    refine ⟨by simp [P47.upd, S23_bumpW, hj'], by simp [P47.upd, S23_bumpW, hN'],
      by simp [P47.upd, S23_bumpW, h1'], ?_⟩
    refine ⟨fun x a b c => ?_, fun o' ho' => ?_, fun g hg => ?_, hout, holen, hqb, ?_⟩
    · simp only [P47.upd, a, b, c, if_false, S23_bumpW]; exact hsc x a b c
    · funext g; simp only [P47.upd2, ho', false_and, if_false, S23_bumpW]; rw [har o' ho']
    · simp only [P47.upd2, true_and, S23_bumpW]
      by_cases hgj : (g : ℕ) = j
      · rw [if_pos hgj]
        have : g = ⟨j, hj⟩ := Fin.ext hgj
        subst this
        simp [P47.upd, cn']
      · rw [if_neg hgj]; exact hset g (by omega)
    · simp only [S23_bumpW, S23_tC, P47.upd, hj', hN', if_true, if_false, ld', cn',
        show (rE : ℕ) ≠ rT1 by decide, show (rE : ℕ) ≠ rT2 by decide,
        show (rN : ℕ) ≠ rT1 by decide, show (rN : ℕ) ≠ rT2 by decide,
        show (rT2 : ℕ) ≠ rT1 by decide, show (rT1 : ℕ) ≠ rT2 by decide]
      rw [add_mul, one_mul]
      omega
  · intro h' hI hi hb h1'
    obtain ⟨hsc, har, hset, hout, holen, hqb, hw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := S23_bQ_nat_le n; omega
    refine ⟨fun x a b c => by simp [S23_bumpW, hsc x a b c], har, fun e => hset e e.2, hout, holen,
      hqb, ?_⟩
    show h'.w + (L.CW + bitSizeQ (h'.sc rE) + bitSizeQ (h'.sc rN)) ≤ _
    rw [hi, hb, add_mul, one_mul]
    omega

theorem S23_polyR (M n CW R e : ℕ) (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000) :
    (n + 1) * (20 * (CW + M + 100)) + 2 * (M + 1000) ^ (R + e + 14) + 10 * M + 1000 + 10 * CW ≤
      (M + 1000) ^ (R + e + 16) := by
  obtain ⟨X, hX⟩ : ∃ X, X = M + 1000 := ⟨_, rfl⟩
  rw [← hX]
  have hX1 : 1000 ≤ X := by omega
  have hnX : n + 1 ≤ X := by omega
  have h1 : (n + 1) * (20 * (CW + M + 100)) ≤ X * (20 * (101 * X)) :=
    Nat.mul_le_mul hnX (by omega)
  have hX3 : X ^ 3 ≤ X ^ (R + e + 14) := Nat.pow_le_pow_right (by omega) (by omega)
  have e16 : X ^ (R + e + 16) = X ^ (R + e + 14) * (X * X) := by ring
  have e3 : X ^ 3 = X * (X * X) := by ring
  rw [e16]
  rw [e3] at hX3
  have h4 : X ^ (R + e + 14) * 1000 ≤ X ^ (R + e + 14) * (X * X) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have h5 : 1000 * (X * X) ≤ X * (X * X) := Nat.mul_le_mul_right _ hX1
  have h6 : 1000 * X ≤ X * X := Nat.mul_le_mul_right _ hX1
  have h7 : X * (20 * (101 * X)) = 2020 * (X * X) := by ring
  have : CW ≤ 100 * X := by omega
  have : M ≤ X := by omega
  linarith

set_option maxHeartbeats 1000000 in
theorem S2a_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (hK : h.sc rK = (k : ℚ)) (hown : OwnArr h owner) (hld : LeadArr h owner)
    (r1 : Fin n → Bool) (hCN : ∀ e : Fin n, h.ar aCN e = if r1 e then 1 else 0)
    (hout : h.out = fun _ => 0) (holen : h.olen = 0)
    (B : ℚ) (hB : 0 < B) (hBr : h.sc rB = B) (R Dd : ℕ) (hDd : 0 < Dd)
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hR : R ≤ M) (hD : Dd ≤ M)
    (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M) (hO : OK O owner σ) (hcd : CDok n O)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O (S2a R Dd) h h' ∧ S2aPost L O owner B R Dd r1 h' ∧
      h'.w ≤ h.w + (M + 1000) ^ (R + 16) := by
  obtain ⟨hn, h1, h0, hN⟩ := hc
  have hCNb : ∀ e : Fin n, bitSizeQ (h.ar aCN e) ≤ 2 := fun e => by
    rw [hCN e]; split_ifs <;> simp [S23_bQ_one, S23_bQ_zero]
  suffices H : S23_Sp L O (S2a R Dd) h (fun h' => S2aPost L O owner B R Dd r1 h' ∧
      h'.w ≤ h.w + (M + 1000) ^ (R + 16)) by
    obtain ⟨h', r', p, w⟩ := H; exact ⟨h', r', p, w⟩
  simp only [S2a, seqs]
  apply S23_Sp.seq
  refine S23_Sp.mono (S23_coin L O owner M hN hM bW1 (by decide) (by decide) (by decide) h h1 hn
    hld hCNb) ?_
  intro s1 ⟨sc1, ar1, w1e, out1, olen1, _, ww1⟩
  have g1 : ∀ x, x ∉ brRegs → s1.sc x = h.sc x := fun x hx =>
    sc1 x (by rintro rfl; exact hx (by decide)) (by rintro rfl; exact hx (by decide))
      (by rintro rfl; exact hx (by decide))
  have hc1 : Ctx L n s1 := ⟨by rw [g1 _ (by decide), hn], by rw [g1 _ (by decide), h1],
    by rw [g1 _ (by decide), h0], hN⟩
  have hown1 : OwnArr s1 owner := fun e => by rw [ar1 _ (by decide)]; exact hown e
  have hld1 : LeadArr s1 owner := fun e => by rw [ar1 _ (by decide)]; exact hld e
  have hW1 : SplitArr s1 bW1 owner (splitOf owner r1) := fun e => by
    rw [w1e e, hCN, S23_split_leader]
  obtain ⟨s2, r2, hX1, hPA, ⟨fsc, far, fout, folen⟩, w2⟩ := partA_spec L O owner s1 hc1 hown1 hld1
    (splitOf owner r1) hW1 B hB (by rw [g1 _ (by decide), hBr]) R Dd hDd M σ hσ hM hR hD hCW hBb hO
    hcd hownb
  have g2 : ∀ x, x ∉ brRegs → s2.sc x = h.sc x := fun x hx => by rw [fsc x hx, g1 x hx]
  have a2 : ∀ o, o ∉ [bU, bDD, bSS, bT, bX1, bPA, bSV] → o ≠ bW1 → s2.ar o = h.ar o :=
    fun o ho ho' => by rw [far o ho, ar1 o ho']
  apply S23_Sp.seq
  refine ⟨s2, r2, ?_⟩
  apply S23_Sp.seq; apply S23_Sp.const (by decide)
  apply S23_Sp.add (by decide) (by decide) (by decide)
  have n2 : s2.sc rN = n := by rw [g2 _ (by decide), hn]
  have o2 : s2.sc rONE = 1 := by rw [g2 _ (by decide), h1]
  refine ⟨⟨⟨by simp [P47.upd, n2], by simp [P47.upd, o2], by simp [P47.upd, g2 rZERO (by decide), h0],
      hN⟩, by simp [P47.upd, g2 rK (by decide), hK], by simp [P47.upd, g2 rB (by decide), hBr],
      fun e => by simp only; rw [a2 _ (by decide) (by decide)]; exact hown e,
      fun e => by simp only; rw [a2 _ (by decide) (by decide)]; exact hld e,
      hX1, hPA, by simp [P47.upd], by simp [P47.upd, n2, o2], by simp only; rw [fout, out1, hout],
      by simp only; rw [folen, olen1, holen]⟩, ?_⟩
  simp only [P47.upd, n2, o2, if_true, if_false, show (rN : ℕ) ≠ 29 by decide,
    show (rONE : ℕ) ≠ 29 by decide, S23_bQ_zero, S23_bQ_one]
  have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := S23_bQ_nat_le n; omega
  have bn1 : bitSizeQ ((n : ℚ) + 1) ≤ M + 2 := by
    have := S23_bQc ((n : ℚ) + 1) (n + 1) (by push_cast; ring); omega
  have hp := S23_polyR M n L.CW R 0 hM hCW
  simp only [Nat.add_zero] at hp
  have : (M + 1000) ^ (R + 14) ≤ 2 * (M + 1000) ^ (R + 14) := by omega
  omega

set_option maxHeartbeats 1000000 in
theorem S2b_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (hK : h.sc rK = (k : ℚ)) (hown : OwnArr h owner) (hld : LeadArr h owner)
    (B : ℚ) (R Dd : ℕ) (r1 : Fin n → Bool) (r2 : Fin (n + 1) → Bool)
    (hX1 : SetArr h bX1 (allocA O owner B R Dd (splitOf owner r1)))
    (hPA : ∀ e : Fin n, leader owner e = e →
      h.ar bPA e = paysA O owner B R Dd (splitOf owner r1) (owner e))
    (hCN : ∀ j : Fin (n + 1), h.ar aCN j = if r2 j then 1 else 0)
    (hout : h.out = fun _ => 0) (holen : h.olen = 0) (hLN : n + 1 ≤ L.N)
    (hB : 0 < B) (hBr : h.sc rB = B) (hDd : 0 < Dd) (p : ℚ)
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hR : R ≤ M) (hD : Dd ≤ M)
    (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M) (hO : OK O owner σ) (hcd : CDok n O)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) (hpb : bitSizeQ p ≤ M) :
    ∃ h', Runs L O (S2b R Dd p) h h' ∧ S2Post L O owner B R Dd p r1 r2 h' ∧
      h'.w ≤ h.w + (M + 1000) ^ (R + 17) := by
  obtain ⟨hn, h1, h0, hN⟩ := hc
  have hCN' : ∀ e : Fin n, h.ar aCN e = if r2 e.castSucc then 1 else 0 := fun e => by
    have := hCN e.castSucc; rwa [Fin.val_castSucc] at this
  have hCNn : h.ar aCN n = if coinJ r2 then 1 else 0 := by
    have := hCN (Fin.last n); rwa [Fin.val_last] at this
  have hCNb : ∀ e : Fin n, bitSizeQ (h.ar aCN e) ≤ 2 := fun e => by
    rw [hCN' e]; split_ifs <;> simp [S23_bQ_one, S23_bQ_zero]
  have bJ : bitSizeQ (h.ar aCN n) ≤ 2 := by
    rw [hCNn]; split_ifs <;> simp [S23_bQ_one, S23_bQ_zero]
  suffices H : S23_Sp L O (S2b R Dd p) h (fun h' => S2Post L O owner B R Dd p r1 r2 h' ∧
      h'.w ≤ h.w + (M + 1000) ^ (R + 17)) by
    obtain ⟨h', r', p, w⟩ := H; exact ⟨h', r', p, w⟩
  simp only [S2b, seqs]
  apply S23_Sp.seq
  refine S23_Sp.mono (S23_coin L O owner M hN hM bW2 (by decide) (by decide) (by decide) h h1 hn
    hld hCNb) ?_
  intro s1 ⟨sc1, ar1, w1e, out1, olen1, _, ww1⟩
  have n1 : s1.sc rN = n := by rw [sc1 _ (by decide) (by decide) (by decide), hn]
  have cn1 : s1.ar aCN n = h.ar aCN n := by rw [ar1 _ (by decide)]
  apply S23_Sp.seq
  apply S23_Sp.ld n (by decide) (by decide) (by decide) n1 (by omega)
  apply S23_Sp.seq; apply S23_Sp.const (by decide)
  apply S23_Sp.seq
  apply S23_Sp.st 3 (by decide) (by decide) (by decide) (by simp [P47.upd]) (by omega)
  refine S23_Sp.pre (fun s => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → s.sc x = h.sc x) ∧
      (∀ o, o ≠ bW2 → o ≠ bSV → s.ar o = h.ar o) ∧
      (∀ e : Fin n, s.ar bW2 e = h.ar aCN (leader owner e)) ∧
      s.ar bSV 3 = (if coinJ r2 then 1 else 0) ∧ s.out = h.out ∧ s.olen = h.olen ∧
      s.w ≤ h.w + (n + 1) * (20 * (L.CW + M + 100)) + 2 * L.CW + 30) ⟨?_, ?_, ?_, ?_, out1, olen1, ?_⟩ ?_
  · intro x a b c; simp only [P47.upd, b, c, if_false]; exact sc1 x a b c
  · intro o ho ho'; funext g; simp only [P47.upd2, ho', false_and, if_false]; rw [ar1 o ho]
  · intro e; simp only [P47.upd2, show (bW2 : ℕ) ≠ bSV by decide, false_and, if_false]; exact w1e e
  · simp [P47.upd2, P47.upd, cn1, hCNn]
  · simp only [P47.upd, if_true, if_false, cn1, show (rT2 : ℕ) ≠ rT1 by decide]
    have : bitSizeQ ((3 : ℕ) : ℚ) ≤ 3 + 1 := S23_bQ_nat_le 3
    push_cast at this
    omega
  intro s1' ⟨sc1', ar1', w2e, sv3, out1', olen1', ww1'⟩
  have g1 : ∀ x, x ∉ brRegs → s1'.sc x = h.sc x := fun x hx =>
    sc1' x (by rintro rfl; exact hx (by decide)) (by rintro rfl; exact hx (by decide))
      (by rintro rfl; exact hx (by decide))
  have hc1 : Ctx L n s1' := ⟨by rw [g1 _ (by decide), hn], by rw [g1 _ (by decide), h1],
    by rw [g1 _ (by decide), h0], hN⟩
  have hown1 : OwnArr s1' owner := fun e => by rw [ar1' _ (by decide) (by decide)]; exact hown e
  have hld1 : LeadArr s1' owner := fun e => by rw [ar1' _ (by decide) (by decide)]; exact hld e
  have hW2 : SplitArr s1' bW2 owner (splitOf owner (coinB r2)) := fun e => by
    rw [w2e e, hCN', S23_split_leader]; rfl
  obtain ⟨s2, r2', hX2, hSV4, hSV52, ⟨fsc, far, fout, folen⟩, w2⟩ := partB_spec L O owner s1' hc1
    hown1 hld1 (splitOf owner (coinB r2)) (coinJ r2) hW2 sv3 B hB (by rw [g1 _ (by decide), hBr])
    R Dd hDd M σ hσ hM hR hD hCW hBb hO hcd hownb
  have g2 : ∀ x, x ∉ brRegs → s2.sc x = h.sc x := fun x hx => by rw [fsc x hx, g1 x hx]
  have a2 : ∀ o, o ∉ [bU, bDD, bSS, bT, bX2, bSV] → o ≠ bW2 → s2.ar o = h.ar o :=
    fun o ho ho' => by rw [far o ho, ar1' o ho' (by rintro rfl; exact ho (by decide))]
  apply S23_Sp.seq
  refine ⟨s2, r2', ?_⟩
  have n2 : s2.sc rN = n := by rw [g2 _ (by decide), hn]
  have o2 : s2.sc rONE = 1 := by rw [g2 _ (by decide), h1]
  have z2 : s2.sc rZERO = 0 := by rw [g2 _ (by decide), h0]
  apply S23_Sp.seq; apply S23_Sp.const (by decide)
  apply S23_Sp.seq; apply S23_Sp.qst 0 (by decide) (by decide) (by simp [P47.upd, z2]) (by omega)
  apply S23_Sp.seq; apply S23_Sp.const (by decide)
  apply S23_Sp.seq; apply S23_Sp.qst 1 (by decide) (by decide) (by simp [P47.upd, o2]) (by omega)
  apply S23_Sp.const (by decide)
  refine ⟨⟨⟨by simp [P47.upd, n2], by simp [P47.upd, o2], by simp [P47.upd, z2], hN⟩,
      by simp [P47.upd, g2 rK (by decide), hK], by simp [P47.upd, g2 rB (by decide), hBr],
      fun e => by simp only; rw [a2 _ (by decide) (by decide)]; exact hown e,
      fun e => by simp only; rw [a2 _ (by decide) (by decide)]; exact hld e,
      fun e => by simp only; rw [a2 _ (by decide) (by decide)]; exact hX1 e,
      fun e he => by simp only; rw [a2 _ (by decide) (by decide)]; exact hPA e he,
      hX2, hSV4, hSV52, by simp [P47.upd], by simp [P47.upd], by simp [P47.upd],
      by simp only; rw [fout, out1', hout], by simp only; rw [folen, olen1', holen]⟩, ?_⟩
  simp only [P47.upd, if_true, if_false, show (rT2 : ℕ) ≠ rT1 by decide]
  have b1p : bitSizeQ (1 - p) ≤ 2 * (2 + M) + 1 := by
    have := S23_bQ_sub 1 p; rw [S23_bQ_one] at this; omega
  have b2 : bitSizeQ (2 : ℚ) = 3 := S23_bQ_two
  have hp := S23_polyR M n L.CW R 1 hM hCW
  have e1 : R + 1 + 14 = R + 15 := by ring
  have e2 : R + 1 + 16 = R + 17 := by ring
  rw [e1, e2] at hp
  omega

set_option maxHeartbeats 1000000 in
theorem S23_outLoop (L : Lay) (O : Oracle) {n : ℕ} (M : ℕ) (o : ℕ) (ho : o < 16) (hLN : n + 8 ≤ L.N) (hnM : n ≤ M)
    (T : Finset (Fin n)) (h : HS) (h1 : h.sc rONE = 1) (hn : h.sc rN = n) (hTS : SetArr h o T) :
    S23_Sp L O (forUp rE rN (seqs [.ld rT1 o rE, .ost rE rT1])) h
      (fun h' => (∀ x, x ≠ rE → x ≠ rT1 → h'.sc x = h.sc x) ∧ h'.ar = h.ar ∧ h'.olen = h.olen ∧
        (∀ e : Fin n, h'.out e = if e ∈ T then 1 else 0) ∧ (∀ m, n ≤ m → h'.out m = h.out m) ∧
        h'.w ≤ h.w + (n + 1) * (20 * (L.CW + M + 100))) := by
  apply S23_Sp.forUp n (by decide) (by decide) (by decide) (by decide) hn h1
    (fun j h' => (∀ x, x ≠ rE → x ≠ rT1 → h'.sc x = h.sc x) ∧ h'.ar = h.ar ∧ h'.olen = h.olen ∧
        (∀ e : Fin n, (e : ℕ) < j → h'.out e = if e ∈ T then 1 else 0) ∧
        (∀ m, j ≤ m → h'.out m = h.out m) ∧ h'.w ≤ h.w + 21 + j * (20 * (L.CW + M + 100)))
  · refine ⟨fun x hx _ => by simp [P47.upd, hx], rfl, rfl, fun e he => absurd he (by omega),
      fun m _ => rfl, by simp [S23_bQ_zero]⟩
  · intro j hj h' hI hj' hN' h1'
    obtain ⟨hsc, har, holen, hlo, hhi, hw⟩ := hI
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := S23_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := S23_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := S23_bQ_nat_le n; omega
    have ts : h'.ar o j = if (⟨j, hj⟩ : Fin n) ∈ T then 1 else 0 := by rw [har]; exact hTS ⟨j, hj⟩
    have bt : bitSizeQ (h'.ar o j) ≤ 2 := by rw [ts]; split_ifs <;> simp [S23_bQ_one, S23_bQ_zero]
    simp only [seqs]
    apply S23_Sp.seq; apply S23_Sp.ld j (by decide) ho (by decide) (by simp [S23_bumpW, hj']) (by omega)
    apply S23_Sp.ost j (by decide) (by decide) (by simp [P47.upd, S23_bumpW, hj']) (by omega)
    refine ⟨by simp [P47.upd, S23_bumpW, hj'], by simp [P47.upd, S23_bumpW, hN'], by simp [P47.upd, S23_bumpW, h1'], ?_⟩
    refine ⟨fun x a b => ?_, har, holen, fun e he => ?_, fun m hm => ?_, ?_⟩
    · simp only [P47.upd, a, b, if_false]; exact hsc x a b
    · simp only [P47.upd]
      by_cases hej : (e : ℕ) = j
      · rw [if_pos hej]; simp only [if_true]
        have : e = ⟨j, hj⟩ := Fin.ext hej
        simp only [S23_bumpW]; rw [ts, this]
      · rw [if_neg hej]; exact hlo e (by omega)
    · simp only [P47.upd]; rw [if_neg (by omega)]; exact hhi m (by omega)
    · show h'.w + (L.CW + bitSizeQ (h'.sc rE) + bitSizeQ (h'.sc rN)) + (L.CW + bitSizeQ (h'.ar o j)) +
        (L.CW + bitSizeQ (h'.ar o j)) + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) ≤ _
      rw [hj', hN', add_mul, one_mul]
      omega
  · intro h' hI hi hb h1'
    obtain ⟨hsc, har, holen, hlo, hhi, hw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := S23_bQ_nat_le n; omega
    refine ⟨fun x a b => by simp [S23_bumpW, hsc x a b], har, holen, fun e => hlo e e.2, hhi, ?_⟩
    show h'.w + (L.CW + bitSizeQ (h'.sc rE) + bitSizeQ (h'.sc rN)) ≤ _
    rw [hi, hb, add_mul, one_mul]
    omega

theorem S23_ex_succ {n : ℕ} (P : Fin n → Prop) (j : ℕ) (hj : j < n) :
    (∃ e : Fin n, (e : ℕ) < j + 1 ∧ P e) ↔ ((∃ e : Fin n, (e : ℕ) < j ∧ P e) ∨ P ⟨j, hj⟩) := by
  constructor
  · rintro ⟨e, he, hp⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with h | h
    · exact Or.inl ⟨e, h, hp⟩
    · right; have : e = ⟨j, hj⟩ := Fin.ext h
      exact this ▸ hp
  · rintro (⟨e, he, hp⟩ | hp)
    · exact ⟨e, by omega, hp⟩
    · exact ⟨⟨j, hj⟩, by simp, hp⟩

set_option maxHeartbeats 1000000 in
theorem S23_ldrLoop (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (Y : ℕ)
    (hLN : n + k + 8 ≤ L.N) (P : Fin k → ℚ) (bP : ∀ i, bitSizeQ (P i) ≤ Y) (h : HS)
    (h1 : h.sc rONE = 1) (hn : h.sc rN = n) (hI0 : h.sc qI = 0)
    (hown : OwnArr h owner) (hLD : LeadArr h owner)
    (hPA : ∀ e : Fin n, leader owner e = e → h.ar bPA e = P (owner e))
    (hout0 : ∀ i : Fin k, h.out (n + i) = 0) :
    S23_Sp L O (.loop qI rN (seqs [.ld rT1 aLD qI,
        ifEq rT1 qI (seqs [.ld rT1 aOWN qI, .add rT1 rT1 rN, .ld rT2 bPA qI, .ost rT1 rT2]) .skip,
        .add qI qI rONE])) h
      (fun h' => (∀ x, x ≠ qI → x ≠ rT1 → x ≠ rT2 → h'.sc x = h.sc x) ∧ h'.ar = h.ar ∧
        h'.olen = h.olen ∧ (∀ m < n, h'.out m = h.out m) ∧
        (∀ i : Fin k, h'.out (n + i) =
          if ∃ e : Fin n, leader owner e = e ∧ owner e = i then P i else 0) ∧
        h'.w ≤ h.w + (n + 1) * (30 * L.CW + 2 * Y + 200)) := by
  apply S23_Sp.loopUp n (by decide) (by decide)
    (fun j s => (∀ x, x ≠ qI → x ≠ rT1 → x ≠ rT2 → s.sc x = h.sc x) ∧ s.ar = h.ar ∧
      s.olen = h.olen ∧ (∀ m < n, s.out m = h.out m) ∧
      (∀ i : Fin k, s.out (n + i) =
        if ∃ e : Fin n, (e : ℕ) < j ∧ leader owner e = e ∧ owner e = i then P i else 0) ∧
      s.w ≤ h.w + j * (30 * L.CW + 2 * Y + 200))
    ⟨fun _ _ _ _ => rfl, rfl, rfl, fun _ _ => rfl, fun i => by simp [hout0 i], by simp⟩ hI0 hn
  · intro j hj s hI hsj hsn
    obtain ⟨ssc, sar, solen, soutL, soutR, sw⟩ := hI
    have s1 : s.sc rONE = 1 := by rw [ssc _ (by decide) (by decide) (by decide), h1]
    have bj : bitSizeQ (j : ℚ) ≤ L.CW := S23_bQ_CW L j (by omega)
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ L.CW := by
      have := S23_bQ_CW L (j + 1) (by omega); push_cast at this; exact this
    have bn : bitSizeQ (n : ℚ) ≤ L.CW := S23_bQ_CW L n (by omega)
    have ld' : s.ar aLD j = ((leader owner (⟨j, hj⟩ : Fin n) : ℕ) : ℚ) := by
      rw [sar]; exact hLD ⟨j, hj⟩
    have bl : bitSizeQ (((leader owner (⟨j, hj⟩ : Fin n) : ℕ) : ℚ)) ≤ L.CW :=
      S23_bQ_CW L _ (by have := (leader owner (⟨j, hj⟩ : Fin n)).2; omega)
    simp only [seqs]
    apply S23_Sp.seq
    apply S23_Sp.ld j (by decide) (by decide) (by decide) (by simp [S23_bumpW, hsj]) (by omega)
    apply S23_Sp.seq
    refine S23_Sp.mono (Q := fun s3 => s3.sc qI = j ∧ s3.sc rN = n ∧ s3.sc rONE = 1 ∧
      (∀ x, x ≠ qI → x ≠ rT1 → x ≠ rT2 → s3.sc x = h.sc x) ∧ s3.ar = h.ar ∧
      s3.olen = h.olen ∧ (∀ m < n, s3.out m = h.out m) ∧
      (∀ i : Fin k, s3.out (n + i) =
        if ∃ e : Fin n, (e : ℕ) < j + 1 ∧ leader owner e = e ∧ owner e = i then P i else 0) ∧
      s3.w ≤ s.w + (26 * L.CW + 2 * Y + 150)) ?_ ?_
    · by_cases hl : leader owner (⟨j, hj⟩ : Fin n) = ⟨j, hj⟩
      · have hlq : ((leader owner (⟨j, hj⟩ : Fin n) : ℕ) : ℚ) = (j : ℚ) := by rw [hl]
        apply S23_Sp.ifEq_eq (by decide) (by decide) (by simp [P47.upd, S23_bumpW, ld', hsj, hlq])
        have ow : s.ar aOWN j = ((owner (⟨j, hj⟩ : Fin n) : ℕ) : ℚ) := by
          rw [sar]; exact hown ⟨j, hj⟩
        have pa : s.ar bPA j = P (owner (⟨j, hj⟩ : Fin n)) := by
          rw [sar]; exact hPA ⟨j, hj⟩ hl
        have bo : bitSizeQ (((owner (⟨j, hj⟩ : Fin n) : ℕ) : ℚ)) ≤ L.CW :=
          S23_bQ_CW L _ (by have := (owner (⟨j, hj⟩ : Fin n)).2; omega)
        have bno : bitSizeQ ((((owner (⟨j, hj⟩ : Fin n) : ℕ) : ℚ)) + (n : ℚ)) ≤ L.CW := by
          have := S23_bQ_CW L ((owner (⟨j, hj⟩ : Fin n) : ℕ) + n)
            (by have := (owner (⟨j, hj⟩ : Fin n)).2; omega)
          push_cast at this; exact this
        have bpa := bP (owner (⟨j, hj⟩ : Fin n))
        apply S23_Sp.seq
        apply S23_Sp.ld j (by decide) (by decide) (by decide)
          (by simp [P47.upd, S23_bumpW, hsj]) (by omega)
        apply S23_Sp.seq
        apply S23_Sp.add (by decide) (by decide) (by decide)
        apply S23_Sp.seq
        apply S23_Sp.ld j (by decide) (by decide) (by decide)
          (by simp [P47.upd, S23_bumpW, hsj]) (by omega)
        apply S23_Sp.ost (n + (owner (⟨j, hj⟩ : Fin n) : ℕ)) (by decide) (by decide)
          (by simp [P47.upd, S23_bumpW, hsn, ow]; ring)
          (by have := (owner (⟨j, hj⟩ : Fin n)).2; omega)
        refine ⟨by simp [P47.upd, S23_bumpW, hsj], by simp [P47.upd, S23_bumpW, hsn],
          by simp [P47.upd, S23_bumpW, s1], fun x a b c => ?_, sar, solen, fun m hm => ?_,
          fun i => ?_, ?_⟩
        · simp only [P47.upd, S23_bumpW, b, c, if_false]; exact ssc x a b c
        · simp only [P47.upd, S23_bumpW]; rw [if_neg (by omega)]; exact soutL m hm
        · simp only [P47.upd, S23_bumpW]
          by_cases hi : owner (⟨j, hj⟩ : Fin n) = i
          · subst hi
            have hex : ∃ e : Fin n, (e : ℕ) < j + 1 ∧ leader owner e = e ∧
                owner e = owner (⟨j, hj⟩ : Fin n) := ⟨⟨j, hj⟩, by simp, hl, rfl⟩
            rw [if_pos hex]
            simp [pa]
          · rw [if_neg (by intro hh; apply hi; exact Fin.ext (by omega)), soutR i]
            congr 1
            apply propext
            rw [S23_ex_succ (fun e' => leader owner e' = e' ∧ owner e' = i) j hj]
            constructor
            · intro hh; exact Or.inl hh
            · rintro (hh | ⟨_, hh⟩)
              · exact hh
              · exact absurd hh hi
        · simp only [S23_bumpW, S23_tC, P47.upd, hsj, hsn, ld', ow, pa, if_true, if_false,
            show (qI : ℕ) ≠ rT1 by decide, show (qI : ℕ) ≠ rT2 by decide,
            show (rN : ℕ) ≠ rT1 by decide, show (rT1 : ℕ) ≠ rT2 by decide,
            show (rT2 : ℕ) ≠ rT1 by decide, show (rN : ℕ) ≠ rT2 by decide] at hlq ⊢
          rw [hlq]
          omega
      · have hlq : ((leader owner (⟨j, hj⟩ : Fin n) : ℕ) : ℚ) ≠ (j : ℚ) := by
          intro hh; apply hl; exact Fin.ext (by exact_mod_cast hh)
        apply S23_Sp.ifEq_ne (by decide) (by decide) (by simp [P47.upd, S23_bumpW, ld', hsj, hlq])
        intro d hd
        apply S23_Sp.skip
        refine ⟨by simp [P47.upd, S23_bumpW, hsj], by simp [P47.upd, S23_bumpW, hsn],
          by simp [P47.upd, S23_bumpW, s1], fun x a b c => ?_, sar, solen, soutL, fun i => ?_, ?_⟩
        · simp only [P47.upd, S23_bumpW, b, if_false]; exact ssc x a b c
        · simp only [S23_bumpW]; rw [soutR i]
          congr 1; apply propext
          rw [S23_ex_succ (fun e' => leader owner e' = e' ∧ owner e' = i) j hj]
          constructor
          · intro hh; exact Or.inl hh
          · rintro (hh | ⟨hh, _⟩)
            · exact hh
            · exact absurd hh hl
        · simp only [S23_tC, P47.upd, S23_bumpW, if_true, if_false, hsj, hsn, ld',
            show (qI : ℕ) ≠ rT1 by decide] at hd ⊢
          omega
    · intro s3 ⟨m3, n3, o3, sc3, a3, l3, oL3, oR3, w3⟩
      apply S23_Sp.add (by decide) (by decide) (by decide)
      refine ⟨by simp [P47.upd, m3, o3], by simp [P47.upd, n3], ?_⟩
      refine ⟨fun x a b c => by simp only [P47.upd, a, if_false]; exact sc3 x a b c,
        a3, l3, oL3, oR3, ?_⟩
      show s3.w + (20 + bitSizeQ (s3.sc qI) + bitSizeQ (s3.sc rONE) +
        bitSizeQ (s3.sc qI + s3.sc rONE)) ≤ _
      rw [m3, o3, S23_bQ_one, add_mul, one_mul]
      omega
  · intro s hI hsi hsb
    obtain ⟨ssc, sar, solen, soutL, soutR, sw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ L.CW := S23_bQ_CW L n (by omega)
    refine ⟨fun x a b c => by simp [S23_bumpW, ssc x a b c], sar, solen, soutL, fun i => ?_, ?_⟩
    · simp only [S23_bumpW]; rw [soutR i]
      congr 1; apply propext
      constructor
      · rintro ⟨e, _, hh⟩; exact ⟨e, hh⟩
      · rintro ⟨e, hh⟩; exact ⟨e, e.2, hh⟩
    · simp only [S23_bumpW, S23_tC, hsi, hsb]
      rw [add_mul, one_mul]
      omega

def S23_payOf {n k : ℕ} (ob : Option (Fin k × Finset (Fin n) × ℚ)) (i : Fin k) : ℚ :=
  match ob with
  | some (w, _, q) => if w = i then q else 0
  | none => 0

theorem S23_paysB {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k)
    (j : Bool) (i : Fin k) :
    paysB O owner B R Dd ω j i = S23_payOf (outBR O owner B R Dd ω j) i := by
  unfold paysB S23_payOf
  rcases outBR O owner B R Dd ω j with _ | ⟨w, S, q⟩ <;> rfl

set_option maxHeartbeats 1000000 in
theorem S23_brB (L : Lay) (O : Oracle) {n k : ℕ} (Y : ℕ) (hLN : n + k + 8 ≤ L.N)
    (ob : Option (Fin k × Finset (Fin n) × ℚ)) (s : HS)
    (h1 : s.sc rONE = 1) (hn : s.sc rN = n)
    (h4 : s.ar bSV 4 = if ob = none then 0 else 1)
    (h52 : ∀ w S q, ob = some (w, S, q) → s.ar bSV 5 = ((w : ℕ) : ℚ) ∧ s.ar bSV 2 = q)
    (bq : ∀ w S q, ob = some (w, S, q) → bitSizeQ q ≤ Y)
    (hout0 : ∀ i : Fin k, s.out (n + i) = 0) :
    S23_Sp L O (seqs [.const rT1 4, .ld rT2 bSV rT1,
      ifEq rT2 rONE (seqs [.const rT1 5, .ld rT1 bSV rT1, .add rT1 rN rT1, .const rT2 2,
        .ld rT2 bSV rT2, .ost rT1 rT2]) .skip]) s
      (fun s' => (∀ x, x ≠ rT1 → x ≠ rT2 → s'.sc x = s.sc x) ∧ s'.olen = s.olen ∧
        (∀ m < n, s'.out m = s.out m) ∧
        (∀ i : Fin k, s'.out (n + i) = S23_payOf ob i) ∧
        s'.w ≤ s.w + (20 * L.CW + 2 * Y + 200)) := by
  have b4 : bitSizeQ (4 : ℚ) ≤ 5 := by have := S23_bQ_nat_le 4; push_cast at this; omega
  have b5 : bitSizeQ (5 : ℚ) ≤ 6 := by have := S23_bQ_nat_le 5; push_cast at this; omega
  have b2 : bitSizeQ (2 : ℚ) = 3 := S23_bQ_two
  simp only [seqs]
  apply S23_Sp.seq; apply S23_Sp.const (by decide)
  apply S23_Sp.seq
  apply S23_Sp.ld 4 (by decide) (by decide) (by decide) (by simp [P47.upd]) (by omega)
  rcases ob with _ | ⟨w, S, q⟩
  · have e4 : s.ar bSV 4 = 0 := by rw [h4]; simp
    apply S23_Sp.ifEq_ne (by decide) (by decide) (by simp [P47.upd, e4, h1])
    intro d hd
    apply S23_Sp.skip
    refine ⟨fun x a b => by simp [S23_bumpW, P47.upd, a, b], rfl, fun _ _ => rfl,
      fun i => by simp [S23_bumpW, hout0 i, S23_payOf], ?_⟩
    simp only [S23_tC, P47.upd, S23_bumpW, if_true, if_false, e4, h1,
      show (rONE : ℕ) ≠ rT2 by decide, show (rONE : ℕ) ≠ rT1 by decide,
      show (rT2 : ℕ) ≠ rT1 by decide, S23_bQ_zero, S23_bQ_one] at hd ⊢
    omega
  · have e4 : s.ar bSV 4 = 1 := by rw [h4]; simp
    obtain ⟨e5, e2⟩ := h52 w S q rfl
    have bq' := bq w S q rfl
    have bw : bitSizeQ (((w : ℕ) : ℚ)) ≤ L.CW := S23_bQ_CW L _ (by have := w.2; omega)
    have bnw : bitSizeQ ((n : ℚ) + ((w : ℕ) : ℚ)) ≤ L.CW := by
      have := S23_bQ_CW L (n + (w : ℕ)) (by have := w.2; omega); push_cast at this; exact this
    have bn : bitSizeQ (n : ℚ) ≤ L.CW := S23_bQ_CW L n (by omega)
    apply S23_Sp.ifEq_eq (by decide) (by decide) (by simp [P47.upd, e4, h1])
    simp only [seqs]
    apply S23_Sp.seq; apply S23_Sp.const (by decide)
    apply S23_Sp.seq
    apply S23_Sp.ld 5 (by decide) (by decide) (by decide) (by simp [P47.upd, S23_bumpW]) (by omega)
    apply S23_Sp.seq; apply S23_Sp.add (by decide) (by decide) (by decide)
    apply S23_Sp.seq; apply S23_Sp.const (by decide)
    apply S23_Sp.seq
    apply S23_Sp.ld 2 (by decide) (by decide) (by decide) (by simp [P47.upd, S23_bumpW]) (by omega)
    apply S23_Sp.ost (n + (w : ℕ)) (by decide) (by decide)
      (by simp [P47.upd, S23_bumpW, hn, e5]) (by have := w.2; omega)
    refine ⟨fun x a b => by simp [S23_bumpW, P47.upd, a, b], rfl, fun m hm => ?_, fun i => ?_, ?_⟩
    · simp only [P47.upd, S23_bumpW]; rw [if_neg (by omega)]
    · simp only [P47.upd, S23_bumpW]
      by_cases hi : w = i
      · subst hi; simp [e2, S23_payOf]
      · rw [if_neg (by intro hh; apply hi; exact Fin.ext (by omega)), hout0 i]
        simp [hi, S23_payOf]
    · simp only [S23_tC, P47.upd, S23_bumpW, if_true, if_false, e4, e5, e2, h1, hn,
        show (rONE : ℕ) ≠ rT2 by decide, show (rONE : ℕ) ≠ rT1 by decide,
        show (rT2 : ℕ) ≠ rT1 by decide, show (rT1 : ℕ) ≠ rT2 by decide,
        show (rN : ℕ) ≠ rT1 by decide, show (rN : ℕ) ≠ rT2 by decide,
        S23_bQ_zero, S23_bQ_one]
      omega

theorem S23_polyS3 (M n CW : ℕ) (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000) :
    2 * (CW + 3) + (n + 1) * (20 * (CW + M + 100)) + 21 +
      (n + 1) * (30 * CW + 2 * (M + 1000) ^ 4 + 200) + 20 * CW + 2 * (M + 1000) ^ 4 + 200 +
      10 * CW + 100 ≤ (M + 1000) ^ 10 := by
  obtain ⟨X, hX⟩ : ∃ X, X = M + 1000 := ⟨_, rfl⟩
  rw [← hX]
  have hX1 : 1000 ≤ X := by omega
  have hnX : n + 1 ≤ X := by omega
  have hCX : CW ≤ 100 * X := by omega
  have hMX : M ≤ X := by omega
  have p2 : 1000 * X ≤ X ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hX1
  have p4 : 1000 * X ^ 2 ≤ X ^ 4 := by
    have : 1000 * X ≤ X ^ 2 := p2
    calc 1000 * X ^ 2 ≤ X ^ 2 * X ^ 2 := Nat.mul_le_mul_right _ (le_trans (by omega) this)
      _ = X ^ 4 := by ring
  have p5 : 1000 * X ^ 4 ≤ X ^ 5 := by
    calc 1000 * X ^ 4 ≤ X * X ^ 4 := Nat.mul_le_mul_right _ hX1
      _ = X ^ 5 := by ring
  have p10 : 1000 * X ^ 5 ≤ X ^ 10 := by
    calc 1000 * X ^ 5 ≤ X ^ 5 * X ^ 5 :=
          Nat.mul_le_mul_right _ (le_trans (by omega) (le_trans p2 (by nlinarith)))
      _ = X ^ 10 := by ring
  have h1 : (n + 1) * (20 * (CW + M + 100)) ≤ X * (20 * (101 * X)) :=
    Nat.mul_le_mul hnX (by omega)
  have h2 : (n + 1) * (30 * CW + 2 * X ^ 4 + 200) ≤ X * (3 * X ^ 4) :=
    Nat.mul_le_mul hnX (by omega)
  have e1 : X * (20 * (101 * X)) = 2020 * X ^ 2 := by ring
  have e2 : X * (3 * X ^ 4) = 3 * X ^ 5 := by ring
  rw [e1] at h1; rw [e2] at h2
  omega

theorem S23_paysA {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k)
    (i : Fin k) : (if ∃ e : Fin n, leader owner e = e ∧ owner e = i then
      paysA O owner B R Dd ω i else 0) = paysA O owner B R Dd ω i := by
  split_ifs with hh
  · rfl
  · unfold paysA
    rw [if_neg]
    rintro ⟨_, e, he⟩
    exact hh ⟨leader owner e, S23_leader_congr owner _ e (S23_leader_owner owner e),
      by rw [S23_leader_owner owner e, he]⟩

set_option maxHeartbeats 1000000 in
theorem S3_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ)
    (p : ℚ) (r1 : Fin n → Bool) (r2 : Fin (n + 1) → Bool) (h : HS)
    (hpost : S2Post L O owner B R Dd p r1 r2 h)
    (t : ℤ) (ht : h.sc 31 = (t : ℚ)) (ht01 : t = 0 ∨ t = 1) (hLN : n + k + 8 ≤ L.N)
    (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hkb : bitSizeQ (k : ℚ) ≤ M)
    (hbits : ∀ j : ℕ, bitSizeQ ((outR O owner B R Dd (splitOf owner r1)
      (splitOf owner (coinB r2)) (coinJ r2) t).getD j 0) ≤ (M + 1000) ^ 4) :
    ∃ h', Runs L O S3 h h' ∧
      (∀ j < n + k, h'.out j = (outR O owner B R Dd (splitOf owner r1)
        (splitOf owner (coinB r2)) (coinJ r2) t).getD j 0) ∧
      h'.olen = ((n + k : ℕ) : ℚ) ∧ h'.w ≤ h.w + (M + 1000) ^ 10 := by
  obtain ⟨⟨hn, h1, h0, hN⟩, hK, _, hown, hLD, hX1, hPA, hX2, hSV4, hSV52, _, _, _, hout, holen⟩ :=
    hpost
  have bk : bitSizeQ ((k : ℕ) : ℚ) ≤ L.CW := S23_bQ_CW L k (by omega)
  have bnk : bitSizeQ (((n + k : ℕ)) : ℚ) ≤ L.CW := S23_bQ_CW L (n + k) (by omega)
  have bn : bitSizeQ (n : ℚ) ≤ L.CW := S23_bQ_CW L n (by omega)
  have bt : bitSizeQ (t : ℚ) ≤ 2 := by
    rcases ht01 with h' | h' <;> subst h' <;> simp [S23_bQ_zero, S23_bQ_one]
  have hP := S23_polyS3 M n L.CW hM hCW
  obtain ⟨OUT, hOUT⟩ : ∃ OUT, OUT = outR O owner B R Dd (splitOf owner r1)
      (splitOf owner (coinB r2)) (coinJ r2) t := ⟨_, rfl⟩
  rw [← hOUT] at hbits ⊢
  suffices H : S23_Sp L O P511.S3 h (fun h' => (∀ j < n + k, h'.out j = OUT.getD j 0) ∧
      h'.olen = ((n + k : ℕ) : ℚ) ∧ h'.w ≤ h.w + (M + 1000) ^ 10) by
    obtain ⟨h', r', p, q, w⟩ := H; exact ⟨h', r', p, q, w⟩
  simp only [P511.S3, seqs]
  apply S23_Sp.seq
  refine S23_Sp.mono (Q := fun s => (∀ j < n + k, s.out j = OUT.getD j 0) ∧ s.sc rN = n ∧
      s.sc rK = k ∧ s.olen = h.olen ∧
      s.w ≤ h.w + (2 * (L.CW + 3) + (n + 1) * (20 * (L.CW + M + 100)) + 21 +
        (n + 1) * (30 * L.CW + 2 * (M + 1000) ^ 4 + 200) + 20 * L.CW + 2 * (M + 1000) ^ 4 + 200))
    ?_ ?_
  · rcases ht01 with ht0 | ht1
    ·
      subst ht0
      have eO : OUT = encSet (allocA O owner B R Dd (splitOf owner r1)) ++
          List.ofFn (paysA O owner B R Dd (splitOf owner r1)) := by rw [hOUT]; simp [outR]
      rw [eO] at hbits ⊢
      have bP : ∀ i, bitSizeQ (paysA O owner B R Dd (splitOf owner r1) i) ≤ (M + 1000) ^ 4 :=
        fun i => by have := hbits (n + i); rwa [S23_outr_hi] at this
      apply S23_Sp.ifEq_eq (by decide) (by decide) (by rw [ht, h0]; simp)
      apply S23_Sp.seq
      refine S23_Sp.mono (S23_outLoop L O M bX1 (by decide) (by omega) hM _ _
        (by simp [S23_bumpW, h1]) (by simp [S23_bumpW, hn])
        (fun e => by simp only [S23_bumpW]; exact hX1 e)) ?_
      intro s1 ⟨sc1, ar1, olen1, outL1, outH1, w1⟩
      have g1 : ∀ x, x ≠ rE → x ≠ rT1 → s1.sc x = h.sc x := fun x a b => by rw [sc1 x a b]; rfl
      apply S23_Sp.seq; apply S23_Sp.const (by decide)
      refine S23_Sp.mono (S23_ldrLoop L O owner ((M + 1000) ^ 4) hLN
        (paysA O owner B R Dd (splitOf owner r1)) bP _
        (by simp only [P47.upd]; rw [g1 _ (by decide) (by decide), h1]; rfl)
        (by simp only [P47.upd]; rw [g1 _ (by decide) (by decide), hn]; rfl)
        (by simp [P47.upd])
        (fun e => by simp only; rw [ar1]; exact hown e)
        (fun e => by simp only; rw [ar1]; exact hLD e)
        (fun e he => by simp only; rw [ar1]; exact hPA e he)
        (fun i => by simp only; rw [outH1 _ (by omega)]; simp [S23_bumpW, hout])) ?_
      intro s2 ⟨sc2, ar2, olen2, outL2, outR2, w2⟩
      refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hjn : j < n
        · rw [outL2 j hjn]
          have := outL1 ⟨j, hjn⟩
          simp only at this
          simp only
          rw [this]
          exact (S23_outr_lo _ _ ⟨j, hjn⟩).symm
        · obtain ⟨i, rfl⟩ : ∃ i : Fin k, j = n + i := ⟨⟨j - n, by omega⟩, by simp; omega⟩
          rw [outR2 i, S23_outr_hi, S23_paysA]
      · rw [sc2 _ (by decide) (by decide) (by decide)]
        simp only [P47.upd]; rw [g1 _ (by decide) (by decide), hn]; rfl
      · rw [sc2 _ (by decide) (by decide) (by decide)]
        simp only [P47.upd]; rw [g1 _ (by decide) (by decide), hK]; rfl
      · rw [olen2]; simp only; rw [olen1]; rfl
      · simp only [S23_bumpW, S23_tC, ht, h0] at w1 w2 ⊢
        push_cast at w1
        rw [S23_bQ_zero] at w1
        have : bitSizeQ (0 : ℚ) = 1 := S23_bQ_zero
        omega
    ·
      subst ht1
      have eO : OUT = encSet (allocB O owner B R Dd (splitOf owner (coinB r2)) (coinJ r2)) ++
          List.ofFn (paysB O owner B R Dd (splitOf owner (coinB r2)) (coinJ r2)) := by
        rw [hOUT]; simp [outR]
      rw [eO] at hbits ⊢
      apply S23_Sp.ifEq_ne (by decide) (by decide) (by rw [ht, h0]; norm_num)
      intro d hd
      apply S23_Sp.seq
      refine S23_Sp.mono (S23_outLoop L O M bX2 (by decide) (by omega) hM _ _
        (by simp [S23_bumpW, h1]) (by simp [S23_bumpW, hn])
        (fun e => by simp only [S23_bumpW]; exact hX2 e)) ?_
      intro s1 ⟨sc1, ar1, olen1, outL1, outH1, w1⟩
      have g1 : ∀ x, x ≠ rE → x ≠ rT1 → s1.sc x = h.sc x := fun x a b => by rw [sc1 x a b]; rfl
      refine S23_Sp.mono (S23_brB L O ((M + 1000) ^ 4) hLN
        (outBR O owner B R Dd (splitOf owner (coinB r2)) (coinJ r2)) s1
        (by rw [g1 _ (by decide) (by decide), h1]) (by rw [g1 _ (by decide) (by decide), hn])
        (by rw [ar1]; exact hSV4)
        (fun w S q hw => by rw [ar1]; exact hSV52 w S q hw)
        (fun w S q hw => by
          have := hbits (n + w)
          rw [S23_outr_hi] at this
          unfold paysB at this; rw [hw] at this; simpa using this)
        (fun i => by rw [outH1 _ (by omega)]; simp [S23_bumpW, hout])) ?_
      intro s2 ⟨sc2, olen2, outL2, outR2, w2⟩
      refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hjn : j < n
        · rw [outL2 j hjn]
          have := outL1 ⟨j, hjn⟩
          simp only at this
          rw [this]
          exact (S23_outr_lo _ _ ⟨j, hjn⟩).symm
        · obtain ⟨i, rfl⟩ : ∃ i : Fin k, j = n + i := ⟨⟨j - n, by omega⟩, by simp; omega⟩
          rw [outR2 i, S23_outr_hi, S23_paysB]
      · rw [sc2 _ (by decide) (by decide), g1 _ (by decide) (by decide), hn]
      · rw [sc2 _ (by decide) (by decide), g1 _ (by decide) (by decide), hK]
      · rw [olen2, olen1]; rfl
      · simp only [S23_bumpW, S23_tC, ht, h0] at hd w1 ⊢
        push_cast at hd
        rw [S23_bQ_zero, S23_bQ_one] at hd
        omega
  intro s3 ⟨o3, n3, k3, ol3, w3⟩
  apply S23_Sp.seq; apply S23_Sp.add (by decide) (by decide) (by decide)
  apply S23_Sp.olen (by decide)
  refine ⟨fun j hj => o3 j hj, by simp [P47.upd, n3, k3], ?_⟩
  simp only [P47.upd, if_true, n3, k3]
  have e1 : ((n : ℚ) + (k : ℚ)) = (((n + k : ℕ)) : ℚ) := by push_cast; ring
  rw [e1]
  omega

end P511


def MBFM511_C6_marker : ℕ := 0


