-- Prove2me | Definitions.hex_38.hex_69.Def_MBFM511_C3
-- name    : MBFM511_C3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T05:29:42.66362+00:00
-- url     : https://prove2.me/theorems/386903be-a870-5772-9fcd-813cfaa8437a
-- title:
--   Theorem 5.11 program library (C3)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 5.11 mechanism (Multidimensional Budget-Feasible Mechanism Design, Sections 5 and 8). It contains the modified XOS-Gen mechanism with an approximate $V_1$ (universal budget feasibility and the value bound), the $(2+\varepsilon)$-approximation of $V^*(A)$ for superadditive costs and monotone XOS valuations (enumeration of small sets plus a constrained-demand sweep), the high-level program realizing the mixture, and the correctness, work bounds and output law of each program stage. It builds on the Theorem 4.7 library `MBFM47_C7` and is consumed by the proof of `MultidimBFM.theorem_5_11_v3_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Neogi–Pashkovich–Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.11 and Section 8.1 (polynomial-time implementation)

import Definitions.hex_f7.hex_c8.Def_MBFM511_C2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47

theorem KNP_size_mul (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

theorem KNP_size_add (x y : ℕ) : Nat.size (x + y) ≤ max (Nat.size x) (Nat.size y) + 1 := by
  rw [Nat.size_le, pow_succ]
  have h1 := Nat.lt_size_self x; have h2 := Nat.lt_size_self y
  have h3 : 2 ^ Nat.size x ≤ 2 ^ max (Nat.size x) (Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h4 : 2 ^ Nat.size y ≤ 2 ^ max (Nat.size x) (Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega

theorem KNP_bQ_frac (q : ℚ) (a : ℤ) (b : ℕ) (hb : 0 < b) (hq : q = (a : ℚ) / (b : ℚ)) :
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

theorem KNP_bQ_pos (q : ℚ) : 1 ≤ bitSizeQ q := by
  unfold bitSizeQ
  have : 1 ≤ Nat.size q.den := by
    rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]; exact q.den_nz
  omega

theorem KNP_bQ_mul (a b : ℚ) : bitSizeQ (a * b) ≤ bitSizeQ a + bitSizeQ b := by
  have := KNP_bQ_frac (a * b) (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos) (by
    push_cast
    rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den])
  rw [Int.natAbs_mul] at this
  have := KNP_size_mul a.num.natAbs b.num.natAbs
  have := KNP_size_mul a.den b.den
  unfold bitSizeQ at *; omega

theorem KNP_bQ_inv (a : ℚ) : bitSizeQ a⁻¹ ≤ bitSizeQ a := by
  have hb : bitSizeQ a = Nat.size a.num.natAbs + Nat.size a.den := rfl
  rw [hb]
  have e : a⁻¹ = (a.den : ℚ) / (a.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a]
    rw [inv_div]
  rcases lt_trichotomy a.num 0 with h | h | h
  · have := KNP_bQ_frac a⁻¹ (-(a.den : ℤ)) (a.num.natAbs) (by omega) (by
      have : ((a.num.natAbs : ℕ) : ℚ) = -(a.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
      rw [this, e]; push_cast; simp [neg_div, div_neg])
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at this; omega
  · have : a = 0 := Rat.zero_of_num_zero h
    subst this; simp [bitSizeQ]
  · have := KNP_bQ_frac a⁻¹ ((a.den : ℤ)) (a.num.natAbs) (by omega) (by
      have : ((a.num.natAbs : ℕ) : ℚ) = (a.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast h)]
      rw [this, e]; push_cast; rfl)
    simp only [Int.natAbs_natCast] at this; omega

theorem KNP_bQ_div (a b : ℚ) : bitSizeQ (a / b) ≤ bitSizeQ a + bitSizeQ b := by
  rw [div_eq_mul_inv]; have := KNP_bQ_mul a b⁻¹; have := KNP_bQ_inv b; omega

theorem KNP_bQ_add (a b : ℚ) : bitSizeQ (a + b) ≤ 2 * (bitSizeQ a + bitSizeQ b) + 1 := by
  have := KNP_bQ_frac (a + b) (a.num * b.den + b.num * a.den) (a.den * b.den)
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
  have := KNP_size_add (a.num.natAbs * b.den) (b.num.natAbs * a.den)
  have := KNP_size_mul a.num.natAbs b.den
  have := KNP_size_mul b.num.natAbs a.den
  have := KNP_size_mul a.den b.den
  unfold bitSizeQ at *; omega

theorem KNP_bQ_neg (a : ℚ) : bitSizeQ (-a) = bitSizeQ a := by
  simp [bitSizeQ]

theorem KNP_bQ_sub (a b : ℚ) : bitSizeQ (a - b) ≤ 2 * (bitSizeQ a + bitSizeQ b) + 1 := by
  rw [sub_eq_add_neg]; have := KNP_bQ_add a (-b); rw [KNP_bQ_neg] at this; exact this

theorem KNP_bQ_nat (j : ℕ) : bitSizeQ (j : ℚ) = Nat.size j + 1 := by
  simp [bitSizeQ]

theorem KNP_bQ_nat_le (j : ℕ) : bitSizeQ (j : ℚ) ≤ j + 1 := by
  rw [KNP_bQ_nat]; have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := j)); omega

theorem KNP_bQ_zero : bitSizeQ (0 : ℚ) = 1 := by simp [bitSizeQ]
theorem KNP_bQ_one : bitSizeQ (1 : ℚ) = 2 := by simp [bitSizeQ]
theorem KNP_bQ_two : bitSizeQ (2 : ℚ) = 3 := by
  have := KNP_bQ_nat 2; simp at this; rw [this]; decide

theorem KNP_ixOf (j : ℕ) : ixOf (j : ℚ) = some j := by
  simp [ixOf]

def KNP_Sp (L : Lay) (O : Oracle) (S : St) (h : HS) (Q : HS → Prop) : Prop := ∃ h', Runs L O S h h' ∧ Q h'

def KNP_bumpW (h : HS) (d : ℕ) : HS := { h with w := h.w + d }

section SpRules
variable {L : Lay} {O : Oracle}

theorem KNP_Sp.mono {S h Q Q'} (H : KNP_Sp L O S h Q) (hQ : ∀ h', Q h' → Q' h') : KNP_Sp L O S h Q' := by
  obtain ⟨h', r, q⟩ := H; exact ⟨h', r, hQ _ q⟩

theorem KNP_Sp.seq {s t h Q} (H : KNP_Sp L O s h (fun h1 => KNP_Sp L O t h1 Q)) : KNP_Sp L O (.seq s t) h Q := by
  obtain ⟨h1, r1, h2, r2, q⟩ := H; exact ⟨h2, Runs.seq r1 r2, q⟩

theorem KNP_Sp.skip {h Q} (H : Q h) : KNP_Sp L O .skip h Q := ⟨h, Runs.skip, H⟩

theorem KNP_Sp.const {x q h Q} (hx : x < 32)
    (H : Q { h with sc := P47.upd h.sc x q, w := h.w + (20 + bitSizeQ q) }) : KNP_Sp L O (.const x q) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, if_true]⟩, H⟩

theorem KNP_Sp.add {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := P47.upd h.sc x (h.sc y + h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y + h.sc z)) }) :
    KNP_Sp L O (.add x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem KNP_Sp.sub {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := P47.upd h.sc x (h.sc y - h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y - h.sc z)) }) :
    KNP_Sp L O (.sub x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem KNP_Sp.mul {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := P47.upd h.sc x (h.sc y * h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y * h.sc z)) }) :
    KNP_Sp L O (.mul x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem KNP_Sp.div {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := P47.upd h.sc x (h.sc y / h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y / h.sc z)) }) :
    KNP_Sp L O (.div x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem KNP_Sp.ld {x o i h Q} (j : ℕ) (hx : x < 32) (ho : o < 16) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with sc := P47.upd h.sc x (h.ar o j), w := h.w + (L.CW + bitSizeQ (h.ar o j)) }) :
    KNP_Sp L O (.ld x o i) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, ho, hi, and_self, if_true, hj, KNP_ixOf, hjN]⟩, H⟩

theorem KNP_Sp.st {o i x h Q} (j : ℕ) (hx : x < 32) (ho : o < 16) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with ar := upd2 h.ar o j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    KNP_Sp L O (.st o i x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, ho, hi, and_self, if_true, hj, KNP_ixOf, hjN]⟩, H⟩

theorem KNP_Sp.qst {i x h Q} (j : ℕ) (hx : x < 32) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with qb := P47.upd h.qb j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    KNP_Sp L O (.qst i x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, hi, and_self, if_true, hj, KNP_ixOf, hjN]⟩, H⟩

theorem KNP_Sp.rld {x i h Q} (j : ℕ) (hx : x < 32) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with sc := P47.upd h.sc x (h.rb j), w := h.w + (L.CW + bitSizeQ (h.rb j)) }) :
    KNP_Sp L O (.rld x i) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, hi, and_self, if_true, hj, KNP_ixOf, hjN]⟩, H⟩

theorem KNP_Sp.query {l h Q} (len : ℕ) (hl : l < 32) (hj : h.sc l = (len : ℚ)) (hjN : len ≤ L.N)
    (H : Q { h with rb := ansBuf h (O (qList h len)), w := h.w + (L.CW + bitSizeQ (h.sc l) + listBits (qList h len) + listBits (O (qList h len))) }) :
    KNP_Sp L O (.query l) h Q :=
  ⟨_, ⟨1, by simp only [exe, hl, if_true, hj, KNP_ixOf, hjN]⟩, H⟩

theorem KNP_Sp.ost {i x h Q} (j : ℕ) (hx : x < 32) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with out := P47.upd h.out j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    KNP_Sp L O (.ost i x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, hi, and_self, if_true, hj, KNP_ixOf, hjN]⟩, H⟩

theorem KNP_Sp.olen {x h Q} (hx : x < 32)
    (H : Q { h with olen := h.sc x, w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    KNP_Sp L O (.olen x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, if_true]⟩, H⟩

theorem KNP_Sp.ite_t {x y s t h Q} (hx : x < 32) (hy : y < 32) (hc : h.sc x < h.sc y)
    (H : KNP_Sp L O s (testW L h x y) Q) : KNP_Sp L O (.ite x y s t) h Q := by
  obtain ⟨h', r, q⟩ := H; exact ⟨h', Runs.ite_t hx hy hc r, q⟩

theorem KNP_Sp.ite_f {x y s t h Q} (hx : x < 32) (hy : y < 32) (hc : ¬ h.sc x < h.sc y)
    (H : KNP_Sp L O t (testW L h x y) Q) : KNP_Sp L O (.ite x y s t) h Q := by
  obtain ⟨h', r, q⟩ := H; exact ⟨h', Runs.ite_f hx hy hc r, q⟩

def KNP_tC (L : Lay) (h : HS) (x y : ℕ) : ℕ := L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)

theorem KNP_testW_eq (h : HS) (x y : ℕ) : testW L h x y = KNP_bumpW h (KNP_tC L h x y) := rfl

theorem KNP_Sp.ifEq_eq {x y s t h Q} (hx : x < 32) (hy : y < 32) (he : h.sc x = h.sc y)
    (H : KNP_Sp L O s (KNP_bumpW h (2 * KNP_tC L h x y)) Q) : KNP_Sp L O (ifEq x y s t) h Q := by
  unfold ifEq
  refine KNP_Sp.ite_f hx hy (by rw [he]; exact lt_irrefl _) (KNP_Sp.ite_f hy hx ?_ ?_)
  · simp [testW, he]
  · have e : testW L (testW L h x y) y x = KNP_bumpW h (2 * KNP_tC L h x y) := by
      simp only [testW, KNP_bumpW, KNP_tC, he]; congr 1; ring
    rw [e]; exact H

theorem KNP_Sp.ifEq_ne {x y s t h Q} (hx : x < 32) (hy : y < 32) (he : h.sc x ≠ h.sc y)
    (H : ∀ d, d ≤ 2 * KNP_tC L h x y → KNP_Sp L O t (KNP_bumpW h d) Q) : KNP_Sp L O (ifEq x y s t) h Q := by
  unfold ifEq
  rcases lt_or_gt_of_ne he with hl | hl
  · exact KNP_Sp.ite_t hx hy hl (H _ (by unfold KNP_tC; omega))
  · refine KNP_Sp.ite_f hx hy (not_lt.mpr hl.le) (KNP_Sp.ite_t hy hx (by simpa [testW] using hl) ?_)
    have e : testW L (testW L h x y) y x = KNP_bumpW h (2 * KNP_tC L h x y) := by
      simp only [testW, KNP_bumpW, KNP_tC]; congr 1; ring
    rw [e]; exact H _ le_rfl

theorem KNP_Sp.forUp {i bnd body h0 Q} (N : ℕ) (hi : i < 32) (hb : bnd < 32) (hib : i ≠ bnd)
    (hi1 : i ≠ rONE) (hN : h0.sc bnd = (N : ℚ)) (h1 : h0.sc rONE = 1) (I : ℕ → HS → Prop)
    (hI0 : I 0 { h0 with sc := P47.upd h0.sc i 0, w := h0.w + (20 + bitSizeQ 0) })
    (hstep : ∀ j < N, ∀ h, I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) → h.sc rONE = 1 →
      KNP_Sp L O body (KNP_bumpW h (KNP_tC L h i bnd)) (fun h1 => h1.sc i = (j : ℚ) ∧ h1.sc bnd = (N : ℚ) ∧
        h1.sc rONE = 1 ∧ I (j + 1) { h1 with sc := P47.upd h1.sc i ((j : ℚ) + 1), w := h1.w + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) }))
    (hQ : ∀ h, I N h → h.sc i = (N : ℚ) → h.sc bnd = (N : ℚ) → h.sc rONE = 1 →
      Q (KNP_bumpW h (KNP_tC L h i bnd))) :
    KNP_Sp L O (P47.forUp i bnd body) h0 Q := by
  unfold P47.forUp
  apply KNP_Sp.seq; apply KNP_Sp.const hi

  have key : ∀ m j h, j + m = N → I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      h.sc rONE = 1 → KNP_Sp L O (.loop i bnd (.seq body (.add i i rONE))) h Q := by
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
          KNP_bQ_one]
      have hne : ∀ q : ℚ, P47.upd h1.sc i q bnd = h1.sc bnd := fun q => by simp [P47.upd, Ne.symm hib]
      have hne1 : ∀ q : ℚ, P47.upd h1.sc i q rONE = h1.sc rONE := fun q => by simp [P47.upd, Ne.symm hi1]
      obtain ⟨hf, rf, qf⟩ := ih (j + 1) _ (by omega) hI1 (by simp [P47.upd]) (by simp only [hne, hb1])
        (by simp only [hne1, h11])
      exact ⟨hf, Runs.loop_step hi hb hc (Runs.seq r1 hadd) rf, qf⟩
  have hne : P47.upd h0.sc i 0 bnd = h0.sc bnd := by simp [P47.upd, Ne.symm hib]
  have hne1 : P47.upd h0.sc i 0 rONE = h0.sc rONE := by simp [P47.upd, Ne.symm hi1]
  exact key N 0 _ (by omega) hI0 (by simp [P47.upd]) (by simp only [hne, hN]) (by simp only [hne1, h1])

end SpRules

theorem KNP_Sp.pre {L : Lay} {O : Oracle} {S h Q} (P : HS → Prop) (hP : P h)
    (H : ∀ h', P h' → KNP_Sp L O S h' Q) : KNP_Sp L O S h Q := H h hP

theorem KNP_Sp.ofEx {L : Lay} {O : Oracle} {S h} {Q : HS → Prop} (H : ∃ h', Runs L O S h h' ∧ Q h') :
    KNP_Sp L O S h Q := H

theorem KNP_Sp.loopUp {L : Lay} {O : Oracle} {i bnd body h0 Q} (N : ℕ) (hi : i < 32) (hb : bnd < 32)
    (I : ℕ → HS → Prop) (hI0 : I 0 h0) (h0i : h0.sc i = 0) (h0b : h0.sc bnd = (N : ℚ))
    (hstep : ∀ j < N, ∀ h, I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      KNP_Sp L O body (KNP_bumpW h (KNP_tC L h i bnd)) (fun h1 => h1.sc i = (j : ℚ) + 1 ∧
        h1.sc bnd = (N : ℚ) ∧ I (j + 1) h1))
    (hQ : ∀ h, I N h → h.sc i = (N : ℚ) → h.sc bnd = (N : ℚ) → Q (KNP_bumpW h (KNP_tC L h i bnd))) :
    KNP_Sp L O (.loop i bnd body) h0 Q := by
  have key : ∀ m j h, j + m = N → I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      KNP_Sp L O (.loop i bnd body) h Q := by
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

theorem KNP_Runs_seq_inv {L : Lay} {O : Oracle} {s t h h2} (H : Runs L O (.seq s t) h h2) :
    ∃ h1, Runs L O s h h1 ∧ Runs L O t h1 h2 := by
  obtain ⟨f, e⟩ := H
  cases f with
  | zero => simp [exe] at e
  | succ f =>
    rw [exe_seq] at e
    cases e1 : exe L O f s h with
    | none => rw [e1] at e; simp at e
    | some h1 => rw [e1] at e; exact ⟨h1, ⟨f, e1⟩, ⟨f, e⟩⟩

theorem KNP_Sp.assoc {L : Lay} {O : Oracle} {a b c h Q} (H : KNP_Sp L O (.seq (.seq a b) c) h Q) :
    KNP_Sp L O (.seq a (.seq b c)) h Q := by
  obtain ⟨h3, r, q⟩ := H
  obtain ⟨h2, r12, r3⟩ := KNP_Runs_seq_inv r
  obtain ⟨h1, r1, r2⟩ := KNP_Runs_seq_inv r12
  exact ⟨h3, Runs.seq r1 (Runs.seq r2 r3), q⟩

theorem KNP_Sp.seqs_app {L : Lay} {O : Oracle} : ∀ (l1 l2 : List St), l1 ≠ [] → l2 ≠ [] → ∀ {h : HS} {Q : HS → Prop},
    KNP_Sp L O (seqs l1) h (fun h1 => KNP_Sp L O (seqs l2) h1 Q) → KNP_Sp L O (seqs (l1 ++ l2)) h Q
  | [], _, h1, _, _, _, _ => absurd rfl h1
  | [a], l2, _, h2, h, Q, H => by
      obtain ⟨b, l2', rfl⟩ := List.exists_cons_of_ne_nil h2
      exact KNP_Sp.seq H
  | a :: b :: l1, l2, _, h2, h, Q, H => by
      obtain ⟨h', r, q⟩ := H
      have r' : Runs L O (.seq a (seqs (b :: l1))) h h' := r
      obtain ⟨h1, r1, r2⟩ := KNP_Runs_seq_inv r'
      obtain ⟨h3, r3, q3⟩ := KNP_Sp.seqs_app (b :: l1) l2 (by simp) h2 ⟨h', r2, q⟩
      exact ⟨h3, Runs.seq r1 r3, q3⟩

theorem KNP_bQ_mono {a b : ℕ} (h : a ≤ b) : bitSizeQ (a : ℚ) ≤ bitSizeQ (b : ℚ) := by
  rw [KNP_bQ_nat, KNP_bQ_nat]; exact Nat.add_le_add_right (Nat.size_le_size h) 1

theorem KNP_bQ_three : bitSizeQ (3 : ℚ) = 3 := by
  have := KNP_bQ_nat 3; simp at this; rw [this]; decide

theorem KNP_loopW {L : Lay} {O : Oracle} {i bnd body h0 Q} (N : ℕ) (hi : i < 32) (hb : bnd < 32)
    (P : ℕ → HS → Prop) (Cb : ℕ) (hPw : ∀ j g (w' : ℕ), P j g → P j { g with w := w' })
    (hP0 : P 0 h0) (h0i : h0.sc i = 0) (h0b : h0.sc bnd = (N : ℚ))
    (hstep : ∀ j < N, ∀ g, P j g → g.sc i = (j : ℚ) → g.sc bnd = (N : ℚ) →
      KNP_Sp L O body g (fun g1 => g1.sc i = (j : ℚ) + 1 ∧ g1.sc bnd = (N : ℚ) ∧ P (j + 1) g1 ∧
        g1.w ≤ g.w + Cb))
    (hQ : ∀ g, P N g → g.sc i = (N : ℚ) → g.sc bnd = (N : ℚ) →
      g.w ≤ h0.w + (N + 1) * (Cb + L.CW + 2 * bitSizeQ (N : ℚ)) → Q g) :
    KNP_Sp L O (.loop i bnd body) h0 Q := by
  apply KNP_Sp.loopUp N hi hb
    (fun j g => P j g ∧ g.w ≤ h0.w + j * (Cb + L.CW + 2 * bitSizeQ (N : ℚ))) ⟨hP0, by simp⟩ h0i h0b
  · intro j hj g ⟨hP, hw⟩ hgi hgb
    have := hstep j hj (KNP_bumpW g (KNP_tC L g i bnd)) (hPw _ _ _ hP) hgi hgb
    refine KNP_Sp.mono this ?_
    intro g1 ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    have e1 : bitSizeQ (g.sc i) ≤ bitSizeQ (N : ℚ) := by rw [hgi]; exact KNP_bQ_mono hj.le
    have e2 : bitSizeQ (g.sc bnd) = bitSizeQ (N : ℚ) := by rw [hgb]
    simp only [KNP_bumpW, KNP_tC] at h4
    rw [add_mul, one_mul]
    omega
  · intro g ⟨hP, hw⟩ hgi hgb
    refine hQ (KNP_bumpW g (KNP_tC L g i bnd)) (hPw _ _ _ hP) hgi hgb ?_
    simp only [KNP_bumpW, KNP_tC, hgi, hgb]
    rw [add_mul, one_mul]; omega

theorem KNP_forW {L : Lay} {O : Oracle} {i bnd body h0 Q} (N : ℕ) (hi : i < 32) (hb : bnd < 32)
    (hib : i ≠ bnd) (hi1 : i ≠ rONE) (h0b : h0.sc bnd = (N : ℚ)) (h01 : h0.sc rONE = 1)
    (P : ℕ → HS → Prop) (Cb : ℕ) (hPw : ∀ j g (w' : ℕ), P j g → P j { g with w := w' })
    (hP0 : P 0 { h0 with sc := P47.upd h0.sc i 0 })
    (hstep : ∀ j < N, ∀ g, P j g → g.sc i = (j : ℚ) → g.sc bnd = (N : ℚ) → g.sc rONE = 1 →
      KNP_Sp L O body g (fun g1 => g1.sc i = (j : ℚ) ∧ g1.sc bnd = (N : ℚ) ∧ g1.sc rONE = 1 ∧
        P (j + 1) { g1 with sc := P47.upd g1.sc i ((j : ℚ) + 1) } ∧ g1.w ≤ g.w + Cb))
    (hQ : ∀ g, P N g → g.sc i = (N : ℚ) → g.sc bnd = (N : ℚ) → g.sc rONE = 1 →
      g.w ≤ h0.w + (N + 1) * (Cb + L.CW + 4 * bitSizeQ (N : ℚ) + 50) → Q g) :
    KNP_Sp L O (P47.forUp i bnd body) h0 Q := by
  unfold P47.forUp
  apply KNP_Sp.seq; apply KNP_Sp.const hi
  have hne : P47.upd h0.sc i 0 bnd = h0.sc bnd := by simp [P47.upd, Ne.symm hib]
  have hne1 : P47.upd h0.sc i 0 rONE = h0.sc rONE := by simp [P47.upd, Ne.symm hi1]
  apply KNP_loopW N hi hb (fun j g => P j g ∧ g.sc rONE = 1) (Cb + 2 * bitSizeQ (N : ℚ) + 25)
    (fun j g w' ⟨a, b⟩ => ⟨hPw _ _ _ a, b⟩) ⟨hPw _ _ _ hP0, by simp only [hne1, h01]⟩
    (by simp [P47.upd]) (by simp only [hne, h0b])
  · intro j hj g ⟨hP, h1⟩ hgi hgb
    apply KNP_Sp.seq
    refine KNP_Sp.mono (hstep j hj g hP hgi hgb h1) ?_
    intro g1 ⟨a, b, c, d, e⟩
    apply KNP_Sp.add hi hi (by decide)
    have hne' : ∀ q : ℚ, P47.upd g1.sc i q bnd = g1.sc bnd := fun q => by simp [P47.upd, Ne.symm hib]
    have hne1' : ∀ q : ℚ, P47.upd g1.sc i q rONE = g1.sc rONE := fun q => by
      simp [P47.upd, Ne.symm hi1]
    refine ⟨by simp [P47.upd, a, c], by simp only [hne', b], ⟨?_, by simp only [hne1', c]⟩, ?_⟩
    · rw [a, c]; exact hPw _ _ _ d
    · rw [a, c, KNP_bQ_one]
      have e1 : bitSizeQ (j : ℚ) ≤ bitSizeQ (N : ℚ) := KNP_bQ_mono hj.le
      have e2 : bitSizeQ ((j : ℚ) + 1) ≤ bitSizeQ (N : ℚ) := by
        have := KNP_bQ_mono (show j + 1 ≤ N by omega); push_cast at this; exact this
      simp only
      omega
  · intro g ⟨hP, h1⟩ hgi hgb hw
    apply hQ g hP hgi hgb h1
    simp only [KNP_bQ_zero] at hw
    have : (N + 1) * (Cb + 2 * bitSizeQ (N : ℚ) + 25 + L.CW + 2 * bitSizeQ (N : ℚ)) + 21 ≤
        (N + 1) * (Cb + L.CW + 4 * bitSizeQ (N : ℚ) + 50) := by
      have : Cb + 2 * bitSizeQ (N : ℚ) + 25 + L.CW + 2 * bitSizeQ (N : ℚ) + 21 ≤
          Cb + L.CW + 4 * bitSizeQ (N : ℚ) + 50 := by omega
      nlinarith
    omega

theorem KNP_bQ_ind (P : Prop) [Decidable P] : bitSizeQ (if P then (1 : ℚ) else 0) ≤ 2 := by
  split_ifs <;> simp [bitSizeQ]

theorem KNP_encSet_getD {n : ℕ} (S : Finset (Fin n)) (m : ℕ) (hm : m < n) :
    (encSet S).getD m 0 = if (⟨m, hm⟩ : Fin n) ∈ S then 1 else 0 := by
  unfold encSet
  rw [List.getD_eq_getElem _ _ (by simpa using hm)]
  simp

theorem KNP_encSet_length {n : ℕ} (S : Finset (Fin n)) : (encSet S).length = n := by
  simp [encSet]

theorem KNP_listBits_enc {n : ℕ} (S : Finset (Fin n)) : listBits (encSet S) ≤ 3 * n := by
  unfold listBits
  rw [KNP_encSet_length]
  have : ((encSet S).map bitSizeQ).sum ≤ ((encSet S).map bitSizeQ).length * 2 := by
    apply List.sum_le_card_nsmul
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    unfold encSet at hq
    simp only [List.mem_ofFn] at hq
    obtain ⟨e, rfl⟩ := hq
    exact KNP_bQ_ind _
  simp [KNP_encSet_length] at this
  omega

theorem KNP_qList3 {n : ℕ} (g : HS) (a b c : ℚ) (S : Finset (Fin n)) (h0 : g.qb 0 = a)
    (h1 : g.qb 1 = b) (h2 : g.qb 2 = c) (hS : ∀ e : Fin n, g.qb (3 + e) = if e ∈ S then 1 else 0) :
    qList g (n + 3) = a :: b :: c :: encSet S := by
  unfold qList encSet
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    match i with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | 2 => simpa using h2
    | j + 3 =>
      simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ, List.getElem_ofFn]
      have hj : j < n := by simp at hi1; omega
      have := hS ⟨j, hj⟩
      simp only at this
      rw [show j + 3 = 3 + j by omega, this]

theorem KNP_ansBuf_enc {n : ℕ} (g : HS) (S : Finset (Fin n)) (m : ℕ) (hm : m < n) :
    ansBuf g (encSet S) (m + 1) = if (⟨m, hm⟩ : Fin n) ∈ S then 1 else 0 := by
  unfold ansBuf
  rw [KNP_encSet_length, if_pos (by omega)]
  exact KNP_encSet_getD S m hm

theorem KNP_listBits_cons (a : ℚ) (l : List ℚ) : listBits (a :: l) = listBits l + 1 + bitSizeQ a := by
  simp [listBits]; ring

theorem KNP_SetArr_bQ {n : ℕ} {h : HS} {o : ℕ} {S : Finset (Fin n)} (hS : SetArr h o S)
    (m : ℕ) (hm : m < n) : bitSizeQ (h.ar o m) ≤ 2 := by
  rw [show h.ar o m = if (⟨m, hm⟩ : Fin n) ∈ S then 1 else 0 from hS ⟨m, hm⟩]; exact KNP_bQ_ind _

theorem KNP_cdq_poly (n M CW bk bv : ℕ) (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000)
    (hk : bk ≤ (M + 1000) ^ 4) (hv : bv ≤ (M + 1000) ^ 4) :
    3 * CW + 50 + bk + bv + (n + 1) * (3 * CW + 6 * n + 200) + (2 * CW + 10 * n + 100 + bk + bv)
      + (n + 1) * (3 * CW + 6 * n + 200) ≤ (M + 1000) ^ 6 := by
  have X4 : (M + 1000) ^ 4 = (M + 1000) ^ 2 * (M + 1000) ^ 2 := by ring
  have X6 : (M + 1000) ^ 6 = (M + 1000) ^ 4 * (M + 1000) ^ 2 := by ring
  have h2 : 1000000 ≤ (M + 1000) ^ 2 := by nlinarith
  have hl : (n + 1) * (3 * CW + 6 * n + 200) ≤ (M + 1000) ^ 2 * 400 := by nlinarith
  have h4 : (M + 1000) ^ 2 * 400 ≤ (M + 1000) ^ 4 := by rw [X4]; nlinarith
  have h6 : (M + 1000) ^ 4 * 100 ≤ (M + 1000) ^ 6 := by rw [X6]; nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
theorem cdq_spec (L : Lay) (O : Oracle) {n : ℕ} (h : HS) (hc : Ctx L n h)
    (A : Finset (Fin n)) (hA : SetArr h bU A) (κ V : ℚ) (hκ : h.sc qKAP = κ) (hV : h.sc qVAL = V)
    (D : Finset (Fin n)) (hD : O (3 :: κ :: V :: encSet A) = encSet D)
    (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hκb : bitSizeQ κ ≤ (M + 1000) ^ 4) (hVb : bitSizeQ V ≤ (M + 1000) ^ 4) :
    ∃ h', Runs L O cdq h h' ∧ SetArr h' bDD D ∧ Frame h h' [rE, rT1, rT2] [bDD] ∧
      h'.w ≤ h.w + (M + 1000) ^ 6 := by
  have hN := hc.hN
  have bn : bitSizeQ (n : ℚ) ≤ n + 1 := KNP_bQ_nat_le n
  show KNP_Sp L O cdq h _
  unfold cdq
  simp only [seqs]
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.qst 0 (by decide) (by decide) (by simp [P47.upd, hc.h0]) (by omega)
  apply KNP_Sp.seq; apply KNP_Sp.qst 1 (by decide) (by decide) (by simp [P47.upd, hc.h1]) (by omega)
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.qst 2 (by decide) (by decide) (by simp [P47.upd]) (by omega)
  refine KNP_Sp.pre (fun g => (∀ j, j ≠ rT1 → j ≠ rT2 → g.sc j = h.sc j) ∧ g.ar = h.ar ∧
      g.qb 0 = 3 ∧ g.qb 1 = κ ∧ g.qb 2 = V ∧ g.out = h.out ∧ g.olen = h.olen ∧
      g.w ≤ h.w + (3 * L.CW + 50 + bitSizeQ κ + bitSizeQ V)) ⟨?_, rfl, ?_, ?_, ?_, rfl, rfl, ?_⟩ ?_
  · intro j h1 h2; simp [P47.upd, h1, h2]
  · simp [P47.upd]
  · simp [P47.upd, hκ]
  · simp [P47.upd, hV]
  · simp only [P47.upd, if_true, show ¬ (rT1 = rT2) by decide, if_false, hκ, hV, KNP_bQ_three,
      show ¬ (qKAP = rT1) by decide, show ¬ (qVAL = rT2) by decide, show ¬ (qVAL = rT1) by decide,
      KNP_bQ_two]; omega
  intro g ⟨g1, g2, g3, g4, g5, g6, g7, gw⟩
  apply KNP_Sp.seq
  refine KNP_forW n (by decide) (by decide) (by decide) (by decide)
    (by rw [g1 rN (by decide) (by decide), hc.hn]) (by rw [g1 rONE (by decide) (by decide), hc.h1])
    (fun j s => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → s.sc x = h.sc x) ∧ s.ar = h.ar ∧
      s.qb 0 = 3 ∧ s.qb 1 = κ ∧ s.qb 2 = V ∧ (∀ e, e < j → s.qb (3 + e) = h.ar bU e) ∧
      s.out = h.out ∧ s.olen = h.olen) (2 * L.CW + 2 * n + 60)
    (fun j s w' hP => hP) ⟨fun x h1 h2 h3 => by simp [P47.upd, h1, g1 x h2 h3], g2, g3, g4, g5,
      fun e he => absurd he (Nat.not_lt_zero _), g6, g7⟩ ?_ ?_
  · intro j hj s ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ hsi hsn hs1
    simp only [seqs]
    apply KNP_Sp.seq; apply KNP_Sp.ld j (by decide) (by decide) (by decide) hsi (by omega)
    apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
    apply KNP_Sp.seq; apply KNP_Sp.add (by decide) (by decide) (by decide)
    apply KNP_Sp.qst (3 + j) (by decide) (by decide) (by simp [P47.upd, hsi]) (by omega)
    have e1 : bitSizeQ (s.ar bU j) ≤ 2 := by rw [p2]; exact KNP_SetArr_bQ hA j hj
    have e3 : bitSizeQ ((3 : ℚ) + (j : ℚ)) ≤ n + 4 := by
      have := KNP_bQ_nat_le (3 + j); push_cast at this; omega
    have e2 : bitSizeQ (j : ℚ) ≤ n + 1 := by have := KNP_bQ_nat_le j; omega
    refine ⟨by simp [P47.upd, hsi], by simp [P47.upd, hsn], by simp [P47.upd, hs1], ?_, ?_⟩
    · refine ⟨fun x h1 h2 h3 => by simp [P47.upd, h1, h2, h3, p1 x h1 h2 h3], p2, ?_, ?_, ?_,
        fun e he => ?_, p7, p8⟩
      · simp only [P47.upd]; rw [if_neg (by omega)]; exact p3
      · simp only [P47.upd]; rw [if_neg (by omega)]; exact p4
      · simp only [P47.upd]; rw [if_neg (by omega)]; exact p5
      · simp only [P47.upd, if_true, show ¬ (rT1 = rT2) by decide, if_false, hsi, p2]
        by_cases hem : e = j
        · subst hem; simp
        · rw [if_neg (by omega)]
          exact p6 e (by omega)
    · simp only [P47.upd, if_true, show ¬ (rT1 = rT2) by decide, if_false, hsi, KNP_bQ_three,
        show ¬ (rE = rT2) by decide, show ¬ (rE = rT1) by decide]
      omega
  intro s ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ hsi hsn hs1 hsw
  have hq : qList s (n + 3) = 3 :: κ :: V :: encSet A :=
    KNP_qList3 s 3 κ V A p3 p4 p5 (fun e => by rw [p6 e e.2]; exact hA e)
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.add (by decide) (by decide) (by decide)
  apply KNP_Sp.seq
  apply KNP_Sp.query (n + 3) (by decide) (by simp [P47.upd, p1 rN (by decide) (by decide) (by decide), hc.hn]; ring)
    (by omega)
  refine KNP_Sp.pre (fun t => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → t.sc x = h.sc x) ∧ t.ar = h.ar ∧
      (∀ m (hm : m < n), t.rb (m + 1) = if (⟨m, hm⟩ : Fin n) ∈ D then 1 else 0) ∧
      t.out = h.out ∧ t.olen = h.olen ∧
      t.w ≤ s.w + (2 * L.CW + 10 * n + 100 + bitSizeQ κ + bitSizeQ V))
    ⟨fun x h1 h2 h3 => by simp [P47.upd, h3, p1 x h1 h2 h3], p2, fun m hm => ?_, p7, p8, ?_⟩ ?_
  · have hq' : ∀ w' (f : ℕ → ℚ), qList { s with sc := f, w := w' } (n + 3) = 3 :: κ :: V :: encSet A :=
      fun _ _ => hq
    simp only [hq', hD]; exact KNP_ansBuf_enc _ D m hm
  · have hq' : ∀ w' (f : ℕ → ℚ), qList { s with sc := f, w := w' } (n + 3) = 3 :: κ :: V :: encSet A :=
      fun _ _ => hq
    simp only [hq', hD, P47.upd, if_true, show ¬ (rN = rT2) by decide, if_false,
      p1 rN (by decide) (by decide) (by decide), hc.hn, KNP_listBits_cons, KNP_bQ_three]
    have e1 := KNP_listBits_enc A
    have e2 := KNP_listBits_enc D
    have e3 : bitSizeQ ((3 : ℚ) + (n : ℚ)) ≤ n + 4 := by
      have := KNP_bQ_nat_le (3 + n); push_cast at this; omega
    have e4 : bitSizeQ ((n : ℚ) + 3) ≤ n + 4 := by rw [add_comm]; exact e3
    have e5 : bitSizeQ (((n + 3 : ℕ) : ℚ)) ≤ n + 4 := KNP_bQ_nat_le (n + 3)
    push_cast at e5
    omega
  intro t ⟨t1, t2, t3, t4, t5, tw⟩
  refine KNP_forW n (by decide) (by decide) (by decide) (by decide)
    (by rw [t1 rN (by decide) (by decide) (by decide), hc.hn])
    (by rw [t1 rONE (by decide) (by decide) (by decide), hc.h1])
    (fun j u => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → u.sc x = h.sc x) ∧
      (∀ o, o ≠ bDD → u.ar o = h.ar o) ∧ u.rb = t.rb ∧
      (∀ e (he : e < j) (hen : e < n), u.ar bDD e = if (⟨e, hen⟩ : Fin n) ∈ D then 1 else 0) ∧
      u.out = h.out ∧ u.olen = h.olen) (2 * L.CW + 2 * n + 60)
    (fun j u w' hP => hP) ⟨fun x h1 h2 h3 => by simp [P47.upd, h1, t1 x h1 h2 h3],
      fun o _ => by simp [t2], rfl, fun e he => absurd he (Nat.not_lt_zero _), t4, t5⟩ ?_ ?_
  · intro j hj u ⟨p1, p2, p3, p4, p5, p6⟩ hui hun hu1
    simp only [seqs]
    have hv : u.rb (j + 1) = if (⟨j, hj⟩ : Fin n) ∈ D then 1 else 0 := by rw [p3]; exact t3 j hj
    apply KNP_Sp.seq; apply KNP_Sp.add (by decide) (by decide) (by decide)
    apply KNP_Sp.seq; apply KNP_Sp.rld (j + 1) (by decide) (by decide)
      (by simp [P47.upd, hui, hu1]) (by omega)
    apply KNP_Sp.st j (by decide) (by decide) (by decide) (by simp [P47.upd, hui]) (by omega)
    have e1 : bitSizeQ (u.rb (j + 1)) ≤ 2 := by rw [hv]; exact KNP_bQ_ind _
    have e2 : bitSizeQ (j : ℚ) ≤ n + 1 := by have := KNP_bQ_nat_le j; omega
    have e3 : bitSizeQ ((j : ℚ) + 1) ≤ n + 1 := by
      have := KNP_bQ_nat_le (j + 1); push_cast at this; omega
    refine ⟨by simp [P47.upd, hui], by simp [P47.upd, hun], by simp [P47.upd, hu1], ?_, ?_⟩
    · refine ⟨fun x h1 h2 h3 => by simp [P47.upd, h1, h2, h3, p1 x h1 h2 h3],
        fun o ho => ?_, p3, fun e he hen => ?_, p5, p6⟩
      · funext m; simp [upd2, ho, p2 o ho]
      · simp only [upd2, P47.upd, if_true]
        by_cases hem : e = j
        · subst hem; simp [hv]
        · simp only [hem, and_false, if_false]
          exact p4 e (by omega) hen
    · simp only [P47.upd, if_true, show ¬ (rT1 = rT2) by decide, if_false, hui, hu1, KNP_bQ_one,
        show ¬ (rE = rT2) by decide, show ¬ (rE = rT1) by decide]
      omega
  intro u ⟨p1, p2, p3, p4, p5, p6⟩ hui hun hu1 huw
  refine ⟨fun e => p4 e e.2 e.2, ⟨fun x hx => ?_, fun o ho => ?_, p5, p6⟩, ?_⟩
  · simp at hx; exact p1 x hx.1 hx.2.1 hx.2.2
  · simp at ho; exact p2 o ho
  · have bnn : bitSizeQ (n : ℚ) ≤ n + 1 := KNP_bQ_nat_le n
    have hp := KNP_cdq_poly n M L.CW (bitSizeQ κ) (bitSizeQ V) hM hCW hκb hVb
    have m1 : (n + 1) * (2 * L.CW + 2 * n + 60 + L.CW + 4 * bitSizeQ (n : ℚ) + 50) ≤
        (n + 1) * (3 * L.CW + 6 * n + 200) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem KNP_Xpow (M : ℕ) {a b : ℕ} (hab : a ≤ b) : (M + 1000) ^ a ≤ (M + 1000) ^ b :=
  Nat.pow_le_pow_right (by omega) hab

theorem KNP_Xabs (M k c : ℕ) (hc : c ≤ 1000) : c * (M + 1000) ^ k ≤ (M + 1000) ^ (k + 1) := by
  rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

theorem KNP_X2 (M : ℕ) : 100 * M + 1100 ≤ (M + 1000) ^ 2 := by nlinarith

theorem KNP_MM (M : ℕ) : 10 * M * M + 10 * M + 200 ≤ (M + 1000) ^ 3 := by
  have e : (M + 1000) ^ 3 = (M + 1000) * (M * M + 2000 * M + 1000000) := by ring
  rw [e]; nlinarith

theorem KNP_X1 (M k : ℕ) (hk : 1 ≤ k) : M + 1000 ≤ (M + 1000) ^ k := by
  have := KNP_Xpow M hk; simpa using this

theorem KNP_Fr_refl (h : HS) (rs as : List ℕ) : Frame h h rs as :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem KNP_Fr_trans {h g g' : HS} {rs as rs' as' : List ℕ} (H1 : Frame h g rs as)
    (H2 : Frame g g' rs' as') (hr : ∀ x ∈ rs', x ∈ rs) (ha : ∀ o ∈ as', o ∈ as) :
    Frame h g' rs as :=
  ⟨fun j hj => by rw [H2.1 j (fun hh => hj (hr j hh)), H1.1 j hj],
   fun o ho => by rw [H2.2.1 o (fun hh => ho (ha o hh)), H1.2.1 o ho],
   by rw [H2.2.2.1, H1.2.2.1], by rw [H2.2.2.2, H1.2.2.2]⟩

theorem KNP_Fr_mono {h g : HS} {rs as rs' as' : List ℕ} (H : Frame h g rs as)
    (hr : ∀ x ∈ rs, x ∈ rs') (ha : ∀ o ∈ as, o ∈ as') : Frame h g rs' as' :=
  KNP_Fr_trans (KNP_Fr_refl h rs' as') H hr ha

theorem KNP_Fr_upd {h g : HS} {rs as : List ℕ} (H : Frame h g rs as) (x : ℕ) (hx : x ∈ rs)
    (v : ℚ) (w' : ℕ) : Frame h { g with sc := P47.upd g.sc x v, w := w' } rs as :=
  ⟨fun j hj => by
    have : j ≠ x := fun e => hj (e ▸ hx)
    simp only [P47.upd, this, if_false]; exact H.1 j hj, H.2.1, H.2.2.1, H.2.2.2⟩

theorem KNP_Fr_upd2 {h g : HS} {rs as : List ℕ} (H : Frame h g rs as) (o : ℕ) (ho : o ∈ as)
    (j : ℕ) (v : ℚ) (w' : ℕ) : Frame h { g with ar := upd2 g.ar o j v, w := w' } rs as :=
  ⟨H.1, fun o' ho' => by
    have : o' ≠ o := fun e => ho' (e ▸ ho)
    funext m; simp only [upd2, this, false_and, if_false]; exact congrFun (H.2.1 o' ho') m,
   H.2.2.1, H.2.2.2⟩

theorem KNP_Fr_w {h g : HS} {rs as : List ℕ} (H : Frame h g rs as) (w' : ℕ) :
    Frame h { g with w := w' } rs as := H

theorem KNP_Fr_qb {h g : HS} {rs as : List ℕ} (H : Frame h g rs as) (q : ℕ → ℚ) (w' : ℕ) :
    Frame h { g with qb := q, w := w' } rs as := H

theorem KNP_ctx_w {L : Lay} {n : ℕ} {g : HS} (hc : Ctx L n g) (w' : ℕ) : Ctx L n { g with w := w' } :=
  ⟨hc.hn, hc.h1, hc.h0, hc.hN⟩

theorem KNP_ctx_fr {L : Lay} {n : ℕ} {g g' : HS} {rs as : List ℕ} (hc : Ctx L n g) (H : Frame g g' rs as)
    (h1 : rN ∉ rs) (h2 : rONE ∉ rs) (h3 : rZERO ∉ rs) : Ctx L n g' :=
  ⟨by rw [H.1 _ h1]; exact hc.hn, by rw [H.1 _ h2]; exact hc.h1, by rw [H.1 _ h3]; exact hc.h0, hc.hN⟩

theorem KNP_set_fr {n : ℕ} {g g' : HS} {rs as : List ℕ} {o : ℕ} {S : Finset (Fin n)} (hS : SetArr g o S)
    (H : Frame g g' rs as) (ho : o ∉ as) : SetArr g' o S := fun e => by rw [H.2.1 o ho]; exact hS e

theorem KNP_own_fr {n k : ℕ} {owner : Fin n → Fin k} {g g' : HS} {rs as : List ℕ}
    (hS : OwnArr g owner) (H : Frame g g' rs as) (ho : aOWN ∉ as) : OwnArr g' owner :=
  fun e => by rw [H.2.1 aOWN ho]; exact hS e

theorem KNP_valQ_eq {n : ℕ} (O : Oracle) (S : Finset (Fin n)) (r : ℚ) (hr : O (1 :: encSet S) = [r]) :
    valQ O S = r := by simp [valQ, hr]

set_option maxHeartbeats 1000000 in
theorem KNP_updx (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (M σ : ℕ) (hσ : σ ≤ M)
    (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hO : OK O owner σ)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (x o : ℕ) (hx : x < 32) (hxs : x ∉ [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, rB, rZERO])
    (ho : o < 16) (hoo : o ≠ aOWN) (S : Finset (Fin n)) (B q : ℚ) (g : HS) (hc : Ctx L n g)
    (hown : OwnArr g owner) (hS : SetArr g o S) (hBr : g.sc rB = B) (hBb : bitSizeQ B ≤ M)
    (hq : g.sc x = q) (hqb : bitSizeQ q ≤ M) :
    KNP_Sp L O (seqs [evalC o, .ite rB rCD .skip (seqs [evalV o, .ite x rVD (.add x rVD rZERO) .skip])]) g
      (fun g' => g'.sc x = stepQ O owner B q S ∧ bitSizeQ (g'.sc x) ≤ M ∧
        Frame g g' [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, x] [] ∧ g'.w ≤ g.w + 2 * (M + 1000) ^ 6) := by
  have hcost : ∀ (i : Fin k) (S : Finset (Fin n)), ∃ r : ℚ,
      O (2 :: ((i : ℕ) : ℚ) :: encSet S) = [r] ∧ bitSizeQ r ≤ M := fun i S => by
    obtain ⟨r, h1, h2⟩ := hO.cost i S; exact ⟨r, h1, by omega⟩
  simp only [List.mem_cons, List.not_mem_nil, not_or] at hxs
  obtain ⟨hxE, hxF, hx1, hx2, hxC, hxP, hxL, hxV, hxB, hxZ, -⟩ := hxs
  have X3 : 8 * (M + 1000) ^ 3 ≤ (M + 1000) ^ 6 :=
    (KNP_Xabs M 3 8 (by norm_num)).trans (KNP_Xpow M (by norm_num))
  have X2 : 100 * M + 1100 ≤ (M + 1000) ^ 3 := (KNP_X2 M).trans (KNP_Xpow M (by norm_num))
  obtain ⟨r, hr, hrb⟩ := hO.val S
  have hv : valQ O S = r := KNP_valQ_eq O S r hr
  simp only [seqs]
  apply KNP_Sp.seq
  refine KNP_Sp.mono (KNP_Sp.ofEx (evalC_spec L O owner g hc hown o ho hoo S hS M hM hCW hcost hownb)) ?_
  intro g1 ⟨hcd, hfr1, hcdb, hw1⟩
  have g1B : g1.sc rB = B := by rw [hfr1.1 rB (by decide)]; exact hBr
  have g1x : g1.sc x = q := by rw [hfr1.1 x (by simp [hxE, hxF, hx1, hx2, hxC, hxP, hxL])]; exact hq
  by_cases hcB : B < costTot O owner S
  · apply KNP_Sp.ite_t (by decide) (by decide) (by rw [g1B, hcd]; exact hcB)
    apply KNP_Sp.skip
    have hst : stepQ O owner B q S = q := by simp [stepQ, not_le.mpr hcB]
    refine ⟨by simp only [testW]; rw [g1x, hst], by simp only [testW]; rw [g1x]; exact hqb,
      KNP_Fr_mono (KNP_Fr_w hfr1 _) (by simp) (by simp), ?_⟩
    simp only [testW]; rw [g1B]; omega
  · apply KNP_Sp.ite_f (by decide) (by decide) (by rw [g1B, hcd]; exact hcB)
    have hc1 : Ctx L n (testW L g1 rB rCD) :=
      KNP_ctx_w (KNP_ctx_fr hc hfr1 (by decide) (by decide) (by decide)) _
    apply KNP_Sp.seq
    refine KNP_Sp.mono (KNP_Sp.ofEx (evalV_spec L O (testW L g1 rB rCD) hc1 o ho S
      (fun e => by simp only [testW]; rw [hfr1.2.1 o (by simp)]; exact hS e) r hr M hM hCW (by omega))) ?_
    intro g2 ⟨hvd, hfr2, hw2⟩
    have g2x : g2.sc x = q := by
      rw [hfr2.1 x (by simp [hxE, hx1, hx2, hxV])]; simp only [testW]; exact g1x
    have g2z : g2.sc rZERO = 0 := by
      rw [hfr2.1 rZERO (by decide)]; simp only [testW]; rw [hfr1.1 rZERO (by decide)]; exact hc.h0
    have hfr12 : Frame g g2 [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, x] [] :=
      KNP_Fr_trans (KNP_Fr_mono (KNP_Fr_w hfr1 _) (by simp) (by simp)) hfr2
        (by simp) (by simp)
    have hwB : bitSizeQ (B) + bitSizeQ (costTot O owner S) ≤ M + (M + 1000) ^ 3 := by
      rw [← hcd]; omega
    by_cases hlt : q < r
    · apply KNP_Sp.ite_t hx (by decide) (by rw [g2x, hvd]; exact hlt)
      apply KNP_Sp.add hx (by decide) (by decide)
      have hst : stepQ O owner B q S = r := by simp [stepQ, not_lt.mp hcB, hv, hlt]
      simp only [testW, P47.upd, if_true, hvd, g2z, add_zero]
      refine ⟨hst.symm, by omega, KNP_Fr_upd (KNP_Fr_w hfr12 _) x (by simp) _ _, ?_⟩
      simp only [testW] at hw2
      rw [g2x, KNP_bQ_zero]
      rw [g1B, hcd] at hw2
      omega
    · apply KNP_Sp.ite_f hx (by decide) (by rw [g2x, hvd]; exact hlt)
      apply KNP_Sp.skip
      have hst : stepQ O owner B q S = q := by simp [stepQ, not_lt.mp hcB, hv, hlt]
      simp only [testW]
      refine ⟨by rw [g2x, hst], by rw [g2x]; exact hqb, KNP_Fr_w hfr12 _, ?_⟩
      simp only [testW] at hw2
      rw [g2x, hvd]
      rw [g1B, hcd] at hw2
      omega

structure KNP_G (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (A : Finset (Fin n)) (B : ℚ) (R Dd M σ : ℕ) : Prop where
  hc : Ctx L n h
  hown : OwnArr h owner
  hA : SetArr h bU A
  hB : 0 < B
  hBr : h.sc rB = B
  hDd : 0 < Dd
  hσ : σ ≤ M
  hM : n ≤ M
  hR : R ≤ M
  hD : Dd ≤ M
  hCW : L.CW ≤ 100 * M + 1000
  hBb : bitSizeQ B ≤ M
  hO : OK O owner σ
  hcd : CDok n O
  hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M

section G
variable {L : Lay} {O : Oracle} {n k : ℕ} {owner : Fin n → Fin k} {h : HS}
  {A : Finset (Fin n)} {B : ℚ} {R Dd M σ : ℕ}

theorem KNP_G.ctx (G : KNP_G L O owner h A B R Dd M σ) {g : HS}
    (hF : Frame h g knapRegs [bSS, bDD]) : Ctx L n g :=
  KNP_ctx_fr G.hc hF (by decide) (by decide) (by decide)

theorem KNP_G.own (G : KNP_G L O owner h A B R Dd M σ) {g : HS}
    (hF : Frame h g knapRegs [bSS, bDD]) : OwnArr g owner := KNP_own_fr G.hown hF (by decide)

theorem KNP_G.setU (G : KNP_G L O owner h A B R Dd M σ) {g : HS}
    (hF : Frame h g knapRegs [bSS, bDD]) : SetArr g bU A := KNP_set_fr G.hA hF (by decide)

theorem KNP_G.regB (G : KNP_G L O owner h A B R Dd M σ) {g : HS}
    (hF : Frame h g knapRegs [bSS, bDD]) : g.sc rB = B := by rw [hF.1 P47.rB (by decide)]; exact G.hBr

theorem KNP_G.M1 (G : KNP_G L O owner h A B R Dd M σ) : 1 ≤ M := by
  have := G.hDd; have := G.hD; omega

end G

def KNP_digBody : St := seqs [
  .div rT1 qX qNP1, .floor rT2 rT1,
  .mul rT1 rT2 qNP1, .sub qD qX rT1,
  .add qX rT2 rZERO,
  .ite qD rN (seqs [.ld rT1 bU qD, .st bSS qD rT1]) .skip,
  .add qDG qDG rONE]

def KNP_encBody : St := seqs [
  zeroArr bSS,
  .add qX qC rZERO, .const qDG 0,
  .loop qDG qR KNP_digBody,
  upd bSS,
  .add qC qC rONE]

def KNP_sgBody : St := seqs [
  .ld rT1 bU qI,
  ifEq rT1 rONE (seqs [zeroArr bSS, .st bSS qI rONE, evalC bSS,
    .ite rB rCD .skip (seqs [evalV bSS, .ite qL rVD (.add qL rVD rZERO) .skip])]) .skip,
  .add qI qI rONE]

def KNP_swBody (Dd : ℕ) : St := seqs [
  .const rT1 (2 / (Dd : ℚ)), .mul rT1 rT1 qW, .div qKAP rT1 rB,
  .add qVAL qW rZERO,
  cdq,
  upd bDD,
  .const rT1 (1 + 1 / (Dd : ℚ)), .mul qW qW rT1,
  .add qI qI rONE]

def KNP_sweep (Dd : ℕ) : St := seqs [
  .const rT1 3, .div qW qL rT1,
  .const qI 0, .const qTOT ((3 * Dd : ℕ) : ℚ), .mul qTOT qTOT rN,
  .loop qI qTOT (KNP_swBody Dd)]

theorem KNP_knapSt_eq (R Dd : ℕ) : knapSt R Dd = seqs [
    .const qQ 0,
    .add qNP1 rN rONE, .const qTOT 1, .const qR (R : ℚ), .const qDG 0,
    .loop qDG qR (seqs [.mul qTOT qTOT qNP1, .add qDG qDG rONE]),
    .const qC 0,
    .loop qC qTOT KNP_encBody,
    .const qL 0,
    .const qI 0,
    .loop qI rN KNP_sgBody,
    .ite rZERO qL (KNP_sweep Dd) .skip] := rfl

theorem KNP_size_pow (n R m : ℕ) (hm : m ≤ (n + 1) ^ R) : Nat.size m ≤ R * (n + 1) + 1 := by
  rw [Nat.size_le]
  calc m ≤ (n + 1) ^ R := hm
    _ ≤ (2 ^ (n + 1)) ^ R := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le R
    _ = 2 ^ (R * (n + 1)) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ (R * (n + 1) + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem KNP_bits_pow (n R M m : ℕ) (hn : n ≤ M) (hR : R ≤ M) (hm : m ≤ (n + 1) ^ R) :
    bitSizeQ (m : ℚ) ≤ (M + 1000) ^ 2 := by
  rw [KNP_bQ_nat]
  have := KNP_size_pow n R m hm
  have : R * (n + 1) ≤ M * (M + 1) := Nat.mul_le_mul hR (by omega)
  nlinarith

theorem KNP_ansCD_eq {n : ℕ} (O : Oracle) (κ V : ℚ) (A D : Finset (Fin n))
    (hD : O (3 :: κ :: V :: encSet A) = encSet D) : ansCD O κ V A = D := by
  ext e
  simp only [ansCD, hD, Finset.mem_filter, Finset.mem_univ, true_and, KNP_encSet_getD D e e.2]
  simp

theorem KNP_Sp.floor {L : Lay} {O : Oracle} {x y : ℕ} {h : HS} {Q : HS → Prop} (hx : x < 32) (hy : y < 32)
    (H : Q { h with sc := P47.upd h.sc x ((⌊h.sc y⌋ : ℤ) : ℚ), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ ((⌊h.sc y⌋ : ℤ) : ℚ)) }) :
    KNP_Sp L O (.floor x y) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, hy, and_self, if_true]⟩, H⟩

theorem KNP_floor_div (x m : ℕ) : ⌊((x : ℚ) / (m : ℚ))⌋ = ((x / m : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  constructor
  · rw [le_div_iff₀ hm']; exact_mod_cast Nat.div_mul_le_self x m
  · rw [div_lt_iff₀ hm']
    have := Nat.lt_div_mul_add (a := x) hm
    have h2 : x < (x / m + 1) * m := by rw [add_mul, one_mul]; exact this
    exact_mod_cast h2

theorem KNP_dec_succ (n j C : ℕ) (e : Fin n) :
    e ∈ decodeSet n (j + 1) C ↔ e ∈ decodeSet n j C ∨ C / (n + 1) ^ j % (n + 1) = (e : ℕ) := by
  simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j', hj', hh⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h1 | h1
    · exact Or.inl ⟨j', h1, hh⟩
    · subst h1; exact Or.inr hh
  · rintro (⟨j', hj', hh⟩ | hh)
    · exact ⟨j', by omega, hh⟩
    · exact ⟨j, by omega, hh⟩

theorem KNP_dec_zero (n C : ℕ) : decodeSet n 0 C = ∅ := by
  ext e; simp [decodeSet]

section G2
variable {L : Lay} {O : Oracle} {n k : ℕ} {owner : Fin n → Fin k} {h : HS}
  {A : Finset (Fin n)} {B : ℚ} {R Dd M σ : ℕ}

set_option maxHeartbeats 1000000 in
theorem KNP_digits (G : KNP_G L O owner h A B R Dd M σ) (C : ℕ) (hC : C < (n + 1) ^ R) (g : HS)
    (hF : Frame h g knapRegs [bSS, bDD]) (hNP1 : g.sc qNP1 = ((n + 1 : ℕ) : ℚ))
    (hRr : g.sc qR = (R : ℚ)) (hX : g.sc qX = (C : ℚ)) (hDG : g.sc qDG = 0)
    (hSS : SetArr g bSS (∅ : Finset (Fin n))) :
    KNP_Sp L O (.loop qDG qR KNP_digBody) g (fun g' =>
      Frame g g' [rT1, rT2, qD, qX, qDG] [bSS] ∧ SetArr g' bSS (decodeSet n R C ∩ A) ∧
      g'.w ≤ g.w + (R + 1) * (4 * L.CW + 40 * (M + 1000) ^ 2 + 400)) := by
  have hc := G.ctx hF
  have hU := G.setU hF
  have hN := hc.hN
  have hM := G.hM
  have hR := G.hR
  have hY : M + 2 ≤ (M + 1000) ^ 2 := by have := KNP_X2 M; omega
  have bnp : bitSizeQ (((n + 1 : ℕ) : ℚ)) ≤ (M + 1000) ^ 2 := by
    have := KNP_bQ_nat_le (n + 1); omega
  have bR : bitSizeQ ((R : ℚ)) ≤ (M + 1000) ^ 2 := by have := KNP_bQ_nat_le R; omega
  have bn : bitSizeQ ((n : ℚ)) ≤ (M + 1000) ^ 2 := by have := KNP_bQ_nat_le n; omega
  apply KNP_loopW R (by decide) (by decide)
    (fun j s => Frame g s [rT1, rT2, qD, qX, qDG] [bSS] ∧ s.sc qX = ((C / (n + 1) ^ j : ℕ) : ℚ) ∧
      SetArr s bSS (decodeSet n j C ∩ A)) (3 * L.CW + 38 * (M + 1000) ^ 2 + 398)
    (fun j s w' hP => hP) ⟨KNP_Fr_refl _ _ _, by simp [hX], by rw [KNP_dec_zero]; simpa using hSS⟩
    hDG hRr
  · intro j hj s ⟨sF, sX, sS⟩ hsj hsR
    have s1 : s.sc qNP1 = ((n + 1 : ℕ) : ℚ) := by rw [sF.1 qNP1 (by decide)]; exact hNP1
    have sN : s.sc rN = (n : ℚ) := by rw [sF.1 rN (by decide)]; exact hc.hn
    have sO : s.sc rONE = 1 := by rw [sF.1 rONE (by decide)]; exact hc.h1
    have sZ : s.sc rZERO = 0 := by rw [sF.1 rZERO (by decide)]; exact hc.h0
    have sU : SetArr s bU A := KNP_set_fr hU sF (by decide)
    set x := C / (n + 1) ^ j with hx
    set x' := x / (n + 1) with hx'
    set d := x % (n + 1) with hd
    have hxC : x ≤ (n + 1) ^ R := (Nat.div_le_self _ _).trans hC.le
    have hx'x : x' ≤ x := Nat.div_le_self _ _
    have hdn : d < n + 1 := Nat.mod_lt _ (by omega)
    have bx : bitSizeQ (x : ℚ) ≤ (M + 1000) ^ 2 := KNP_bits_pow n R M x hM hR hxC
    have bx' : bitSizeQ (x' : ℚ) ≤ (M + 1000) ^ 2 := KNP_bits_pow n R M x' hM hR (hx'x.trans hxC)
    have bd : bitSizeQ (d : ℚ) ≤ (M + 1000) ^ 2 := by have := KNP_bQ_nat_le d; omega
    have bxm : bitSizeQ (((x' * (n + 1) : ℕ) : ℚ)) ≤ (M + 1000) ^ 2 :=
      KNP_bits_pow n R M _ hM hR ((Nat.div_mul_le_self x (n + 1)).trans hxC)
    have bdiv : bitSizeQ ((x : ℚ) / ((n + 1 : ℕ) : ℚ)) ≤ 2 * (M + 1000) ^ 2 := by
      have := KNP_bQ_div (x : ℚ) ((n + 1 : ℕ) : ℚ); omega
    have hfl : ((⌊(x : ℚ) / ((n + 1 : ℕ) : ℚ)⌋ : ℤ) : ℚ) = (x' : ℚ) := by
      rw [KNP_floor_div, Int.cast_natCast]
    have hmul : (x' : ℚ) * ((n + 1 : ℕ) : ℚ) = ((x' * (n + 1) : ℕ) : ℚ) := by push_cast; ring
    have hsub : (x : ℚ) - ((x' * (n + 1) : ℕ) : ℚ) = (d : ℚ) := by
      have e : x' * (n + 1) + d = x := Nat.div_add_mod' x (n + 1)
      have e' : ((x' * (n + 1) : ℕ) : ℚ) + (d : ℚ) = (x : ℚ) := by exact_mod_cast e
      linarith
    have hxx : x' = C / (n + 1) ^ (j + 1) := by
      rw [hx', hx, Nat.div_div_eq_div_mul, pow_succ]
    unfold KNP_digBody
    simp only [seqs]
    apply KNP_Sp.seq; apply KNP_Sp.div (by decide) (by decide) (by decide)
    apply KNP_Sp.seq; apply KNP_Sp.floor (by decide) (by decide)
    apply KNP_Sp.seq; apply KNP_Sp.mul (by decide) (by decide) (by decide)
    apply KNP_Sp.seq; apply KNP_Sp.sub (by decide) (by decide) (by decide)
    apply KNP_Sp.seq; apply KNP_Sp.add (by decide) (by decide) (by decide)
    refine KNP_Sp.pre (fun t => Frame g t [rT1, rT2, qD, qX, qDG] [bSS] ∧ t.ar = s.ar ∧
        t.sc qD = (d : ℚ) ∧ t.sc qX = (x' : ℚ) ∧ t.sc qDG = (j : ℚ) ∧ t.sc rN = (n : ℚ) ∧
        t.sc rONE = 1 ∧ t.w ≤ s.w + (200 + 16 * (M + 1000) ^ 2)) ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
    · exact KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd sF _ (by decide) _ _) _
        (by decide) _ _) _ (by decide) _ _) _ (by decide) _ _) _ (by decide) _ _
    · simp only [P47.upd, if_true, show ¬ (qD = rT1) by decide, show ¬ (qD = rT2) by decide,
        show ¬ (qX = rT1) by decide, show ¬ (qX = rT2) by decide, show ¬ (rT2 = rT1) by decide,
        show ¬ (qD = qX) by decide, show ¬ (qNP1 = rT1) by decide, show ¬ (qNP1 = rT2) by decide,
        if_false, sX, s1, hfl, hmul, hsub]
    · simp only [P47.upd, if_true, show ¬ (qD = rT1) by decide, show ¬ (qD = rT2) by decide,
        show ¬ (qX = rT1) by decide, show ¬ (qX = rT2) by decide, show ¬ (rT2 = rT1) by decide,
        show ¬ (qX = qD) by decide, show ¬ (rT2 = qD) by decide, show ¬ (rZERO = rT1) by decide,
        show ¬ (rZERO = rT2) by decide, show ¬ (rZERO = qD) by decide, show ¬ (rT2 = rT1) by decide,
        if_false, sX, s1, hfl, sZ, add_zero]
    · simp [P47.upd, hsj]
    · simp [P47.upd, sN]
    · simp [P47.upd, sO]
    · simp only [P47.upd, if_true, show ¬ (qD = rT1) by decide, show ¬ (qD = rT2) by decide,
        show ¬ (qX = rT1) by decide, show ¬ (qX = rT2) by decide, show ¬ (rT2 = rT1) by decide,
        show ¬ (qX = qD) by decide, show ¬ (rT2 = qD) by decide, show ¬ (rZERO = rT1) by decide,
        show ¬ (rZERO = rT2) by decide, show ¬ (rZERO = qD) by decide, show ¬ (qD = qX) by decide,
        show ¬ (qNP1 = rT1) by decide, show ¬ (qNP1 = rT2) by decide, show ¬ (rT1 = rT2) by decide,
        show ¬ (rT1 = qD) by decide, show ¬ (rT2 = qX) by decide,
        if_false, sX, s1, hfl, sZ, add_zero, hmul, hsub, KNP_bQ_zero]
      omega
    intro t ⟨tF, tar, tD, tX, tDG, tN, tO, tw⟩
    have hdA : ∀ (hdn' : d < n), t.ar bU d = if (⟨d, hdn'⟩ : Fin n) ∈ A then 1 else 0 := fun hdn' => by
      rw [tar]; exact sU ⟨d, hdn'⟩
    have tS : SetArr t bSS (decodeSet n j C ∩ A) := fun e => by rw [tar]; exact sS e
    apply KNP_Sp.seq
    refine KNP_Sp.mono (Q := fun u => Frame g u [rT1, rT2, qD, qX, qDG] [bSS] ∧
        u.sc qDG = (j : ℚ) ∧ u.sc rONE = 1 ∧ u.sc qX = (x' : ℚ) ∧
        SetArr u bSS (decodeSet n (j + 1) C ∩ A) ∧
        u.w ≤ t.w + (3 * L.CW + 2 * (M + 1000) ^ 2 + 10)) ?_ ?_
    · by_cases hdn' : d < n
      · apply KNP_Sp.ite_t (by decide) (by decide) (by rw [tD, tN]; exact_mod_cast hdn')
        apply KNP_Sp.seq
        apply KNP_Sp.ld d (by decide) (by decide) (by decide) (by simp only [testW]; exact tD) (by omega)
        apply KNP_Sp.st d (by decide) (by decide) (by decide)
          (by simp only [testW, P47.upd, show ¬ (qD = rT1) by decide, if_false]; exact tD) (by omega)
        refine ⟨KNP_Fr_upd2 (KNP_Fr_upd (KNP_Fr_w tF _) _ (by decide) _ _) _ (by decide) _ _ _,
          by simp [P47.upd, testW, tDG], by simp [P47.upd, testW, tO], by simp [P47.upd, testW, tX],
          fun e => ?_, ?_⟩
        · simp only [upd2, P47.upd, testW, if_true]
          rw [hdA hdn']
          by_cases hed : (e : ℕ) = d
          · have he : e = ⟨d, hdn'⟩ := Fin.ext hed
            subst he
            simp only [and_self, if_true]
            have : (⟨d, hdn'⟩ : Fin n) ∈ decodeSet n (j + 1) C :=
              (KNP_dec_succ n j C _).2 (Or.inr rfl)
            simp [Finset.mem_inter, this]
          · rw [if_neg (by simp only [true_and]; exact hed), tS e]
            have : e ∈ decodeSet n (j + 1) C ↔ e ∈ decodeSet n j C := by
              rw [KNP_dec_succ]; constructor
              · rintro (hh | hh)
                · exact hh
                · exact absurd hh.symm hed
              · exact Or.inl
            simp only [Finset.mem_inter, this]
        · simp only [testW, P47.upd, show ¬ (qD = rT1) by decide, if_false, if_true, tD, tN]
          have : bitSizeQ (t.ar bU d) ≤ 2 := by rw [hdA hdn']; exact KNP_bQ_ind _
          omega
      · apply KNP_Sp.ite_f (by decide) (by decide) (by rw [tD, tN]; exact_mod_cast hdn')
        apply KNP_Sp.skip
        refine ⟨KNP_Fr_w tF _, tDG, tO, tX, fun e => ?_, ?_⟩
        · simp only [testW]
          rw [tS e]
          have : e ∈ decodeSet n (j + 1) C ↔ e ∈ decodeSet n j C := by
            rw [KNP_dec_succ]; constructor
            · rintro (hh | hh)
              · exact hh
              · exfalso; apply hdn'; have : d = (e : ℕ) := hh
                have := e.2; omega
            · exact Or.inl
          simp only [Finset.mem_inter, this]
        · simp only [testW, tD, tN]; omega
    · intro u ⟨uF, uDG, uO, uX, uS, uw⟩
      apply KNP_Sp.add (by decide) (by decide) (by decide)
      refine ⟨by simp [P47.upd, uDG, uO], ?_, ⟨KNP_Fr_upd uF _ (by decide) _ _, ?_, fun e => uS e⟩, ?_⟩
      · simp only [P47.upd, show ¬ (qR = qDG) by decide, if_false]
        rw [uF.1 qR (by decide)]; exact hRr
      · simp only [P47.upd, show ¬ (qX = qDG) by decide, if_false]
        rw [uX, hxx]
      · simp only [uDG, uO, KNP_bQ_one]
        have e1 : bitSizeQ (j : ℚ) ≤ (M + 1000) ^ 2 := by have := KNP_bQ_nat_le j; omega
        have e2 : bitSizeQ ((j : ℚ) + 1) ≤ (M + 1000) ^ 2 := by
          have := KNP_bQ_nat_le (j + 1); push_cast at this; omega
        omega
  · intro s ⟨sF, sX, sS⟩ hsj hsR hw
    refine ⟨sF, sS, ?_⟩
    have : (R + 1) * (3 * L.CW + 38 * (M + 1000) ^ 2 + 398 + L.CW + 2 * bitSizeQ (R : ℚ)) ≤
        (R + 1) * (4 * L.CW + 40 * (M + 1000) ^ 2 + 400) := Nat.mul_le_mul_left _ (by omega)
    omega

def KNP_enumF (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R : ℕ) (A : Finset (Fin n)) (C : ℕ) : ℚ :=
  (List.range C).foldl (fun q C => stepQ O owner B q (decodeSet n R C ∩ A)) 0

theorem KNP_enumF_succ (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R : ℕ) (A : Finset (Fin n))
    (C : ℕ) : KNP_enumF O owner B R A (C + 1) =
      stepQ O owner B (KNP_enumF O owner B R A C) (decodeSet n R C ∩ A) := by
  simp [KNP_enumF, List.range_succ, List.foldl_append]

set_option maxHeartbeats 1000000 in
theorem KNP_enum (G : KNP_G L O owner h A B R Dd M σ) (g : HS)
    (hF : Frame h g knapRegs [bSS, bDD]) (hNP1 : g.sc qNP1 = ((n + 1 : ℕ) : ℚ))
    (hRr : g.sc qR = (R : ℚ)) (hTOT : g.sc qTOT = (((n + 1) ^ R : ℕ) : ℚ)) (hC0 : g.sc qC = 0)
    (hQ0 : g.sc qQ = 0) :
    KNP_Sp L O (.loop qC qTOT KNP_encBody) g (fun g' => Frame h g' knapRegs [bSS, bDD] ∧
      g'.sc qQ = enumR O owner B R A ∧ bitSizeQ (g'.sc qQ) ≤ M ∧
      g'.w ≤ g.w + ((n + 1) ^ R + 1) * (4 * (M + 1000) ^ 6)) := by
  have hM := G.hM
  have hR := G.hR
  have hCW := G.hCW
  have M1 := G.M1
  have X2 := KNP_X2 M
  have X23 : (M + 1000) ^ 2 ≤ (M + 1000) ^ 3 := KNP_Xpow M (by norm_num)
  have X36 : 1000 * (M + 1000) ^ 3 ≤ (M + 1000) ^ 4 := KNP_Xabs M 3 1000 (by norm_num)
  have X46 : (M + 1000) ^ 4 ≤ (M + 1000) ^ 6 := KNP_Xpow M (by norm_num)
  have hin : (R + 1) * (4 * L.CW + 40 * (M + 1000) ^ 2 + 400) ≤ 100 * (M + 1000) ^ 3 := by
    have e1 : R + 1 ≤ M + 1000 := by omega
    have e2 : 4 * L.CW + 40 * (M + 1000) ^ 2 + 400 ≤ 100 * (M + 1000) ^ 2 := by omega
    calc (R + 1) * (4 * L.CW + 40 * (M + 1000) ^ 2 + 400) ≤ (M + 1000) * (100 * (M + 1000) ^ 2) :=
          Nat.mul_le_mul e1 e2
      _ = 100 * (M + 1000) ^ 3 := by ring
  apply KNP_loopW ((n + 1) ^ R) (by decide) (by decide)
    (fun C s => Frame h s knapRegs [bSS, bDD] ∧ s.sc qNP1 = ((n + 1 : ℕ) : ℚ) ∧
      s.sc qR = (R : ℚ) ∧ s.sc qTOT = (((n + 1) ^ R : ℕ) : ℚ) ∧
      s.sc qQ = KNP_enumF O owner B R A C ∧ bitSizeQ (s.sc qQ) ≤ M) (3 * (M + 1000) ^ 6)
    (fun j s w' hP => hP) ⟨hF, hNP1, hRr, hTOT, by rw [hQ0]; rfl, by rw [hQ0, KNP_bQ_zero]; exact M1⟩
    hC0 hTOT
  · intro C hC s ⟨sF, s1, sR, sT, sQ, sQb⟩ hsC hsT
    have sc := G.ctx sF
    have bC : bitSizeQ (C : ℚ) ≤ (M + 1000) ^ 2 := KNP_bits_pow n R M C hM hR hC.le
    have bC1 : bitSizeQ ((C : ℚ) + 1) ≤ (M + 1000) ^ 2 := by
      have := KNP_bits_pow n R M (C + 1) hM hR hC; push_cast at this; exact this
    unfold KNP_encBody
    simp only [seqs]
    apply KNP_Sp.seq
    refine KNP_Sp.mono (KNP_Sp.ofEx (zeroArr_spec L O s sc bSS (by decide) M hM hCW)) ?_
    rintro s1' ⟨z1, z2, -, -, z5⟩
    apply KNP_Sp.seq; apply KNP_Sp.add (by decide) (by decide) (by decide)
    apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
    refine KNP_Sp.pre (fun t => Frame h t knapRegs [bSS, bDD] ∧ t.sc qNP1 = ((n + 1 : ℕ) : ℚ) ∧
        t.sc qR = (R : ℚ) ∧ t.sc qTOT = (((n + 1) ^ R : ℕ) : ℚ) ∧ t.sc qQ = KNP_enumF O owner B R A C ∧
        t.sc qC = (C : ℚ) ∧ t.sc qX = (C : ℚ) ∧ t.sc qDG = 0 ∧ SetArr t bSS (∅ : Finset (Fin n)) ∧
        t.w ≤ s.w + ((M + 1000) ^ 3 + 50 + 2 * (M + 1000) ^ 2))
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e => z1 e, ?_⟩ ?_
    · exact KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_trans sF z2 (by decide) (by decide)) _ (by decide) _ _) _
        (by decide) _ _
    · simp only [P47.upd, show ¬ (qNP1 = qDG) by decide, show ¬ (qNP1 = qX) by decide, if_false]
      rw [z2.1 _ (by decide)]; exact s1
    · simp only [P47.upd, show ¬ (qR = qDG) by decide, show ¬ (qR = qX) by decide, if_false]
      rw [z2.1 _ (by decide)]; exact sR
    · simp only [P47.upd, show ¬ (qTOT = qDG) by decide, show ¬ (qTOT = qX) by decide, if_false]
      rw [z2.1 _ (by decide)]; exact sT
    · simp only [P47.upd, show ¬ (qQ = qDG) by decide, show ¬ (qQ = qX) by decide, if_false]
      rw [z2.1 _ (by decide)]; exact sQ
    · simp only [P47.upd, show ¬ (qC = qDG) by decide, show ¬ (qC = qX) by decide, if_false]
      rw [z2.1 _ (by decide)]; exact hsC
    · simp only [P47.upd, show ¬ (qX = qDG) by decide, if_true, if_false]
      rw [z2.1 _ (by decide), z2.1 _ (by decide), hsC, sc.h0, add_zero]
    · simp [P47.upd]
    · simp only [P47.upd, show ¬ (qX = qDG) by decide, if_true, if_false, KNP_bQ_zero]
      rw [z2.1 _ (by decide), z2.1 _ (by decide), hsC, sc.h0, add_zero, KNP_bQ_zero]
      omega
    intro t ⟨tF, t1, tR, tT, tQ, tC, tX, tDG, tS, tw⟩
    apply KNP_Sp.seq
    refine KNP_Sp.mono (KNP_digits G C hC t tF t1 tR tX tDG tS) ?_
    intro t2 ⟨d1, d2, d3⟩
    have t2F : Frame h t2 knapRegs [bSS, bDD] := KNP_Fr_trans tF d1 (by decide) (by decide)
    have t2Q : t2.sc qQ = KNP_enumF O owner B R A C := by rw [d1.1 _ (by decide)]; exact tQ
    apply KNP_Sp.seq
    refine KNP_Sp.mono (KNP_updx L O owner M σ G.hσ hM hCW G.hO G.hownb qQ bSS (by decide)
      (by decide) (by decide) (by decide) _ B _ t2 (G.ctx t2F) (G.own t2F) d2 (G.regB t2F) G.hBb t2Q
      (by rw [← sQ]; exact sQb)) ?_
    intro t3 ⟨u1, u2, u3, u4⟩
    have t3F : Frame h t3 knapRegs [bSS, bDD] := KNP_Fr_trans t2F u3 (by decide) (by decide)
    have t3C : t3.sc qC = (C : ℚ) := by rw [u3.1 _ (by decide), d1.1 _ (by decide)]; exact tC
    have t3O : t3.sc rONE = 1 := (G.ctx t3F).h1
    apply KNP_Sp.add (by decide) (by decide) (by decide)
    refine ⟨by simp [P47.upd, t3C, t3O], ?_, ⟨KNP_Fr_upd t3F _ (by decide) _ _, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [P47.upd, show ¬ (qTOT = qC) by decide, if_false]
      rw [u3.1 _ (by decide), d1.1 _ (by decide)]; exact tT
    · simp only [P47.upd, show ¬ (qNP1 = qC) by decide, if_false]
      rw [u3.1 _ (by decide), d1.1 _ (by decide)]; exact t1
    · simp only [P47.upd, show ¬ (qR = qC) by decide, if_false]
      rw [u3.1 _ (by decide), d1.1 _ (by decide)]; exact tR
    · simp only [P47.upd, show ¬ (qTOT = qC) by decide, if_false]
      rw [u3.1 _ (by decide), d1.1 _ (by decide)]; exact tT
    · simp only [P47.upd, show ¬ (qQ = qC) by decide, if_false]
      rw [u1, KNP_enumF_succ]
    · simp only [P47.upd, show ¬ (qQ = qC) by decide, if_false]; exact u2
    · simp only [t3C, t3O, KNP_bQ_one]
      omega
  · intro s ⟨sF, s1, sR, sT, sQ, sQb⟩ hsC hsT hw
    refine ⟨sF, sQ, sQb, ?_⟩
    have bN : bitSizeQ ((((n + 1) ^ R : ℕ) : ℚ)) ≤ (M + 1000) ^ 2 := KNP_bits_pow n R M _ hM hR le_rfl
    have : ((n + 1) ^ R + 1) * (3 * (M + 1000) ^ 6 + L.CW + 2 * bitSizeQ ((((n + 1) ^ R : ℕ) : ℚ))) ≤
        ((n + 1) ^ R + 1) * (4 * (M + 1000) ^ 6) := Nat.mul_le_mul_left _ (by omega)
    omega

def KNP_LRp (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (A : Finset (Fin n)) (j : ℕ) : ℚ :=
  ((List.finRange n).take j).foldl (fun l e =>
    if e ∈ A ∧ costTot O owner {e} ≤ B ∧ l < valQ O {e} then valQ O {e} else l) 0

theorem KNP_LRp_succ (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (A : Finset (Fin n)) (j : ℕ)
    (hj : j < n) : KNP_LRp O owner B A (j + 1) =
      (if (⟨j, hj⟩ : Fin n) ∈ A ∧ costTot O owner {⟨j, hj⟩} ≤ B ∧
          KNP_LRp O owner B A j < valQ O {⟨j, hj⟩}
        then valQ O {⟨j, hj⟩} else KNP_LRp O owner B A j) := by
  unfold KNP_LRp
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hj)]
  simp [List.foldl_append]

theorem KNP_LRp_n (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (A : Finset (Fin n)) :
    KNP_LRp O owner B A n = LR O owner B A := by
  unfold KNP_LRp LR
  rw [List.take_of_length_le (by simp)]

set_option maxHeartbeats 1000000 in
theorem KNP_single (G : KNP_G L O owner h A B R Dd M σ) (g : HS)
    (hF : Frame h g knapRegs [bSS, bDD]) (qv : ℚ) (hQ : g.sc qQ = qv) (hL0 : g.sc qL = 0)
    (hI0 : g.sc qI = 0) :
    KNP_Sp L O (.loop qI rN KNP_sgBody) g (fun g' => Frame h g' knapRegs [bSS, bDD] ∧
      g'.sc qQ = qv ∧ g'.sc qL = LR O owner B A ∧ bitSizeQ (g'.sc qL) ≤ M ∧
      g'.w ≤ g.w + (n + 1) * (4 * (M + 1000) ^ 6)) := by
  have hM := G.hM
  have hCW := G.hCW
  have M1 := G.M1
  have hc := G.ctx hF
  have hN := hc.hN
  have X2 := KNP_X2 M
  have X23 : (M + 1000) ^ 2 ≤ (M + 1000) ^ 3 := KNP_Xpow M (by norm_num)
  have X36 : 1000 * (M + 1000) ^ 3 ≤ (M + 1000) ^ 4 := KNP_Xabs M 3 1000 (by norm_num)
  have X46 : (M + 1000) ^ 4 ≤ (M + 1000) ^ 6 := KNP_Xpow M (by norm_num)
  apply KNP_loopW n (by decide) (by decide)
    (fun j s => Frame h s knapRegs [bSS, bDD] ∧ s.sc qQ = qv ∧ s.sc qL = KNP_LRp O owner B A j ∧
      bitSizeQ (s.sc qL) ≤ M) (3 * (M + 1000) ^ 6)
    (fun j s w' hP => hP) ⟨hF, hQ, by rw [hL0]; rfl, by rw [hL0, KNP_bQ_zero]; exact M1⟩
    hI0 hc.hn
  · intro j hj s ⟨sF, sQ, sL, sLb⟩ hsI hsN
    have sc := G.ctx sF
    have sU := G.setU sF
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := KNP_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 1 := by
      have := KNP_bQ_nat_le (j + 1); push_cast at this; omega
    unfold KNP_sgBody
    simp only [seqs]
    apply KNP_Sp.seq
    apply KNP_Sp.ld j (by decide) (by decide) (by decide) hsI (by omega)
    have hUj : s.ar bU j = if (⟨j, hj⟩ : Fin n) ∈ A then 1 else 0 := sU ⟨j, hj⟩
    apply KNP_Sp.seq
    refine KNP_Sp.mono (Q := fun u => Frame h u knapRegs [bSS, bDD] ∧ u.sc qQ = qv ∧
        u.sc qL = KNP_LRp O owner B A (j + 1) ∧ bitSizeQ (u.sc qL) ≤ M ∧ u.sc qI = (j : ℚ) ∧
        u.w ≤ s.w + (2 * (M + 1000) ^ 6 + 6 * (M + 1000) ^ 3)) ?_ ?_
    · by_cases hjA : (⟨j, hj⟩ : Fin n) ∈ A
      · apply KNP_Sp.ifEq_eq (by decide) (by decide)
          (by simp only [P47.upd, if_true, show ¬ (rONE = rT1) by decide, if_false, hUj, hjA, sc.h1])
        apply KNP_Sp.seq
        refine KNP_Sp.mono (KNP_Sp.ofEx (zeroArr_spec L O _ (KNP_ctx_w (KNP_ctx_fr sc
          (KNP_Fr_upd (KNP_Fr_refl s [rT1] []) rT1 (by decide) _ _) (by decide) (by decide)
          (by decide)) _) bSS (by decide) M hM hCW)) ?_
        rintro z ⟨z1, z2, -, -, z5⟩
        apply KNP_Sp.seq
        apply KNP_Sp.st j (by decide) (by decide) (by decide)
          (by rw [z2.1 _ (by decide)]; simp [KNP_bumpW, P47.upd, hsI]) (by omega)
        have zF : Frame h z knapRegs [bSS, bDD] :=
          KNP_Fr_trans (KNP_Fr_w (KNP_Fr_upd sF rT1 (by decide) _ _) _) z2 (by decide) (by decide)
        have zO : z.sc rONE = 1 := (G.ctx zF).h1
        have zF' := KNP_Fr_upd2 zF bSS (by decide) j (z.sc rONE) (z.w + (L.CW + bitSizeQ (z.sc rONE)))
        have zL : z.sc qL = KNP_LRp O owner B A j := by
          rw [z2.1 _ (by decide)]; simp [KNP_bumpW, P47.upd, sL]
        refine KNP_Sp.mono (KNP_updx L O owner M σ G.hσ hM hCW G.hO G.hownb qL bSS (by decide)
          (by decide) (by decide) (by decide) {⟨j, hj⟩} B _ _ (G.ctx zF') (G.own zF')
          (fun e => ?_) (G.regB zF') G.hBb zL (by rw [← sL]; exact sLb)) ?_
        · simp only [upd2, if_true, zO]
          by_cases he : e = ⟨j, hj⟩
          · subst he; simp
          · have : (e : ℕ) ≠ j := fun hh => he (Fin.ext hh)
            simp only [this, and_false, if_false, Finset.mem_singleton, he]
            rw [z1 e]; simp
        intro u ⟨u1, u2, u3, u4⟩
        have uF : Frame h u knapRegs [bSS, bDD] := KNP_Fr_trans zF' u3 (by decide) (by decide)
        refine ⟨uF, ?_, ?_, u2, ?_, ?_⟩
        · rw [u3.1 _ (by decide)]; simp only; rw [z2.1 _ (by decide)]
          simp [KNP_bumpW, P47.upd, sQ]
        · rw [u1, KNP_LRp_succ O owner B A j hj]
          by_cases h1 : costTot O owner {⟨j, hj⟩} ≤ B <;>
            by_cases h2 : KNP_LRp O owner B A j < valQ O {⟨j, hj⟩} <;> simp [stepQ, hjA, h1, h2]
        · rw [u3.1 _ (by decide)]; simp only; rw [z2.1 _ (by decide)]
          simp [KNP_bumpW, P47.upd, hsI]
        · simp only [KNP_bumpW, KNP_tC, P47.upd, if_true, show ¬ (rONE = rT1) by decide, if_false,
            zO, hUj, hjA, sc.h1, KNP_bQ_one] at u4 z5 ⊢
          omega
      · apply KNP_Sp.ifEq_ne (by decide) (by decide)
          (by simp only [P47.upd, if_true, show ¬ (rONE = rT1) by decide, if_false, hUj, hjA, sc.h1]; simp)
        intro d hd
        apply KNP_Sp.skip
        refine ⟨KNP_Fr_w (KNP_Fr_upd sF rT1 (by decide) _ _) _, by simp [KNP_bumpW, P47.upd, sQ], ?_, ?_,
          by simp [KNP_bumpW, P47.upd, hsI], ?_⟩
        · simp only [KNP_bumpW, P47.upd, show ¬ (qL = rT1) by decide, if_false]
          rw [KNP_LRp_succ O owner B A j hj, if_neg (by simp [hjA]), sL]
        · simp only [KNP_bumpW, P47.upd, show ¬ (qL = rT1) by decide, if_false]
          exact sLb
        · simp only [KNP_bumpW, KNP_tC, P47.upd, if_true, show ¬ (rONE = rT1) by decide, if_false,
            hUj, hjA, sc.h1, KNP_bQ_one, KNP_bQ_zero] at hd ⊢
          omega
    · intro u ⟨uF, uQ, uL, uLb, uI, uw⟩
      have uO : u.sc rONE = 1 := (G.ctx uF).h1
      apply KNP_Sp.add (by decide) (by decide) (by decide)
      refine ⟨by simp [P47.upd, uI, uO], by simp [P47.upd, (G.ctx uF).hn],
        ⟨KNP_Fr_upd uF _ (by decide) _ _, by simp [P47.upd, uQ], by simp [P47.upd, uL],
          by simp [P47.upd]; exact uLb⟩, ?_⟩
      simp only [uI, uO, KNP_bQ_one]
      omega
  · intro s ⟨sF, sQ, sL, sLb⟩ hsI hsN hw
    refine ⟨sF, sQ, by rw [sL, KNP_LRp_n], sLb, ?_⟩
    have bN : bitSizeQ ((n : ℚ)) ≤ M + 1 := by have := KNP_bQ_nat_le n; omega
    have : (n + 1) * (3 * (M + 1000) ^ 6 + L.CW + 2 * bitSizeQ ((n : ℚ))) ≤
        (n + 1) * (4 * (M + 1000) ^ 6) := Nat.mul_le_mul_left _ (by omega)
    omega

def KNP_swF (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (Dd : ℕ) (A : Finset (Fin n)) (Lv qv : ℚ)
    (i : ℕ) : ℚ :=
  (List.range i).foldl (fun q i =>
    stepQ O owner B q (ansCD O (2 / (Dd : ℚ) * wR Lv Dd i / B) (wR Lv Dd i) A)) qv

theorem KNP_swF_succ (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (Dd : ℕ) (A : Finset (Fin n))
    (Lv qv : ℚ) (i : ℕ) : KNP_swF O owner B Dd A Lv qv (i + 1) =
      stepQ O owner B (KNP_swF O owner B Dd A Lv qv i)
        (ansCD O (2 / (Dd : ℚ) * wR Lv Dd i / B) (wR Lv Dd i) A) := by
  simp [KNP_swF, List.range_succ, List.foldl_append]

theorem KNP_bQ_pow (x : ℚ) (i : ℕ) : bitSizeQ (x ^ i) ≤ i * bitSizeQ x + 2 := by
  induction i with
  | zero => simp [KNP_bQ_one]
  | succ i ih =>
    rw [pow_succ]; have := KNP_bQ_mul (x ^ i) x; rw [add_mul, one_mul]; omega

theorem KNP_bQ_invD (Dd M : ℕ) (hD : Dd ≤ M) : bitSizeQ (1 + 1 / (Dd : ℚ)) ≤ 2 * M + 11 := by
  have h1 := KNP_bQ_add 1 (1 / (Dd : ℚ))
  have h2 := KNP_bQ_div 1 (Dd : ℚ)
  have h3 := KNP_bQ_nat_le Dd
  rw [KNP_bQ_one] at h1 h2
  omega

theorem KNP_bQ_twoD (Dd M : ℕ) (hD : Dd ≤ M) : bitSizeQ (2 / (Dd : ℚ)) ≤ M + 4 := by
  have h2 := KNP_bQ_div 2 (Dd : ℚ)
  have h3 := KNP_bQ_nat_le Dd
  rw [KNP_bQ_two] at h2
  omega

theorem KNP_wR_bits (Lv : ℚ) (Dd n M i : ℕ) (hLb : bitSizeQ Lv ≤ M) (hD : Dd ≤ M) (hn : n ≤ M)
    (hi : i ≤ 3 * Dd * n) : bitSizeQ (wR Lv Dd i) ≤ 10 * (M + 1000) ^ 3 := by
  unfold wR
  have h1 := KNP_bQ_mul (Lv / 3) ((1 + 1 / (Dd : ℚ)) ^ i)
  have h2 := KNP_bQ_div Lv 3
  have h3 := KNP_bQ_pow (1 + 1 / (Dd : ℚ)) i
  have h4 := KNP_bQ_invD Dd M hD
  rw [KNP_bQ_three] at h2
  have h5 : i * bitSizeQ (1 + 1 / (Dd : ℚ)) ≤ (3 * M * M) * (2 * M + 11) := by
    have : i ≤ 3 * M * M := hi.trans (by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hD) hn; linarith)
    exact Nat.mul_le_mul this h4
  have h6 : (3 * M * M) * (2 * M + 11) + M + 10 ≤ 10 * (M + 1000) ^ 3 := by nlinarith
  omega

theorem KNP_wR_succ (Lv : ℚ) (Dd i : ℕ) : wR Lv Dd i * (1 + 1 / (Dd : ℚ)) = wR Lv Dd (i + 1) := by
  unfold wR; rw [pow_succ]; ring

theorem KNP_wR_zero (Lv : ℚ) (Dd : ℕ) : Lv / 3 = wR Lv Dd 0 := by
  unfold wR; simp

theorem KNP_wR_nonneg (Lv : ℚ) (Dd i : ℕ) (hL : 0 ≤ Lv) : 0 ≤ wR Lv Dd i := by
  unfold wR; exact mul_nonneg (div_nonneg hL (by norm_num)) (pow_nonneg (by positivity) _)

set_option maxHeartbeats 1000000 in
theorem KNP_sweepL (G : KNP_G L O owner h A B R Dd M σ) (g : HS)
    (hF : Frame h g knapRegs [bSS, bDD]) (Lv : ℚ) (hL : g.sc qL = Lv) (hLb : bitSizeQ Lv ≤ M)
    (hLpos : 0 < Lv) (qv : ℚ) (hQ : g.sc qQ = qv) (hqb : bitSizeQ qv ≤ M) :
    KNP_Sp L O (KNP_sweep Dd) g (fun g' => Frame h g' knapRegs [bSS, bDD] ∧
      g'.sc qQ = KNP_swF O owner B Dd A Lv qv (3 * Dd * n) ∧ bitSizeQ (g'.sc qQ) ≤ M ∧
      g'.w ≤ g.w + (M + 1000) ^ 10) := by
  have hM := G.hM
  have hD := G.hD
  have hCW := G.hCW
  have M1 := G.M1
  have hc := G.ctx hF
  have hN := hc.hN
  have X2 := KNP_X2 M
  have X23 : (M + 1000) ^ 2 ≤ (M + 1000) ^ 3 := KNP_Xpow M (by norm_num)
  have X34 : 1000 * (M + 1000) ^ 3 ≤ (M + 1000) ^ 4 := KNP_Xabs M 3 1000 (by norm_num)
  have X46 : 1000 * (M + 1000) ^ 4 ≤ (M + 1000) ^ 5 := KNP_Xabs M 4 1000 (by norm_num)
  have X56 : 1000 * (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := KNP_Xabs M 5 1000 (by norm_num)
  have hMM0 := KNP_MM M
  have hMM : 3 * M * M + 1 ≤ (M + 1000) ^ 3 := by
    have : 3 * M * M ≤ 10 * M * M := by
      have := Nat.mul_le_mul_right M (show 3 * M ≤ 10 * M by omega); linarith
    omega
  have hNb : 3 * Dd * n ≤ 3 * M * M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hD) hM; linarith
  have bL3 : bitSizeQ (Lv / 3) ≤ M + 3 := by
    have := KNP_bQ_div Lv 3; rw [KNP_bQ_three] at this; omega
  have bN : bitSizeQ (((3 * Dd * n : ℕ) : ℚ)) ≤ 3 * M * M + 1 := by
    have := KNP_bQ_nat_le (3 * Dd * n); omega
  have b3D : bitSizeQ (((3 * Dd : ℕ) : ℚ)) ≤ 3 * M + 1 := by
    have := KNP_bQ_nat_le (3 * Dd); omega
  have bn : bitSizeQ ((n : ℚ)) ≤ M + 1 := by have := KNP_bQ_nat_le n; omega
  have b2D := KNP_bQ_twoD Dd M hD
  have b1D := KNP_bQ_invD Dd M hD
  unfold KNP_sweep
  simp only [seqs]
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.div (by decide) (by decide) (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.mul (by decide) (by decide) (by decide)
  refine KNP_Sp.pre (fun t => Frame h t knapRegs [bSS, bDD] ∧ t.sc qW = wR Lv Dd 0 ∧ t.sc qQ = qv ∧
      t.sc qI = 0 ∧ t.sc qTOT = ((3 * Dd * n : ℕ) : ℚ) ∧ t.w ≤ g.w + (200 + 10 * M * M + 10 * M))
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
  · exact KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd hF _ (by decide) _ _) _
      (by decide) _ _) _ (by decide) _ _) _ (by decide) _ _) _ (by decide) _ _
  · simp [P47.upd, hL]; exact KNP_wR_zero Lv Dd
  · simp [P47.upd, hQ]
  · simp [P47.upd]
  · simp [P47.upd, hc.hn]
  · simp only [P47.upd, if_true, if_false, show ¬ (qL = rT1) by decide, show ¬ (rN = qTOT) by decide,
      show ¬ (rN = qI) by decide, show ¬ (rN = qW) by decide, show ¬ (rN = rT1) by decide,
      hL, hc.hn, KNP_bQ_three, KNP_bQ_zero]
    have e1 : bitSizeQ (((3 * Dd : ℕ) : ℚ) * (n : ℚ)) ≤ 3 * M * M + 1 := by
      have : ((3 * Dd : ℕ) : ℚ) * (n : ℚ) = ((3 * Dd * n : ℕ) : ℚ) := by push_cast; ring
      rw [this]; exact bN
    have e2 : 3 * M * M = 3 * (M * M) := by ring
    have e3 : 10 * M * M = 10 * (M * M) := by ring
    omega
  intro t ⟨tF, tW, tQ, tI, tT, tw⟩
  apply KNP_loopW (3 * Dd * n) (by decide) (by decide)
    (fun i s => Frame h s knapRegs [bSS, bDD] ∧ s.sc qW = wR Lv Dd i ∧
      s.sc qQ = KNP_swF O owner B Dd A Lv qv i ∧ bitSizeQ (s.sc qQ) ≤ M) (4 * (M + 1000) ^ 6)
    (fun j s w' hP => hP) ⟨tF, tW, by rw [tQ]; rfl, by rw [tQ]; exact hqb⟩ tI tT
  · intro i hi s ⟨sF, sW, sQ, sQb⟩ hsI hsT
    have sc := G.ctx sF
    have sU := G.setU sF
    have sB := G.regB sF
    have bW := KNP_wR_bits Lv Dd n M i hLb hD hM hi.le
    have bW1 := KNP_wR_bits Lv Dd n M (i + 1) hLb hD hM hi
    have bi : bitSizeQ (i : ℚ) ≤ 3 * M * M + 1 := by have := KNP_bQ_nat_le i; omega
    have bi1 : bitSizeQ ((i : ℚ) + 1) ≤ 3 * M * M + 1 := by
      have := KNP_bQ_nat_le (i + 1); push_cast at this; omega
    set W := wR Lv Dd i with hW
    set κ := 2 / (Dd : ℚ) * W / B with hκ
    have bm : bitSizeQ (2 / (Dd : ℚ) * W) ≤ M + 4 + 10 * (M + 1000) ^ 3 := by
      have := KNP_bQ_mul (2 / (Dd : ℚ)) W; omega
    have bκ : bitSizeQ κ ≤ 2 * M + 4 + 10 * (M + 1000) ^ 3 := by
      have := KNP_bQ_div (2 / (Dd : ℚ) * W) B; rw [← hκ] at this; have := G.hBb; omega
    have bκ' : bitSizeQ (2 / (Dd : ℚ) * W / B) ≤ 2 * M + 4 + 10 * (M + 1000) ^ 3 := bκ
    have bW1' : bitSizeQ (W * (1 + 1 / (Dd : ℚ))) ≤ 10 * (M + 1000) ^ 3 := by
      rw [hW, KNP_wR_succ]; exact bW1
    have hW0 : 0 ≤ W := KNP_wR_nonneg Lv Dd i hLpos.le
    have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg (by positivity) hW0) G.hB.le
    obtain ⟨D, -, hDq⟩ := G.hcd κ W A hκ0 hW0
    unfold KNP_swBody
    simp only [seqs]
    apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
    apply KNP_Sp.seq; apply KNP_Sp.mul (by decide) (by decide) (by decide)
    apply KNP_Sp.seq; apply KNP_Sp.div (by decide) (by decide) (by decide)
    apply KNP_Sp.seq; apply KNP_Sp.add (by decide) (by decide) (by decide)
    refine KNP_Sp.pre (fun u => Frame h u knapRegs [bSS, bDD] ∧ u.sc qKAP = κ ∧ u.sc qVAL = W ∧
        u.sc qW = W ∧ u.sc qQ = KNP_swF O owner B Dd A Lv qv i ∧ u.sc qI = (i : ℚ) ∧
        u.sc qTOT = ((3 * Dd * n : ℕ) : ℚ) ∧ u.w ≤ s.w + (100 + 80 * (M + 1000) ^ 3))
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
    · exact KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd sF _ (by decide) _ _) _
        (by decide) _ _) _ (by decide) _ _) _ (by decide) _ _
    · simp [P47.upd, sW, sB, hκ]
    · simp [P47.upd, sW, sc.h0]
    · simp [P47.upd, sW]
    · simp [P47.upd, sQ]
    · simp [P47.upd, hsI]
    · simp [P47.upd, hsT]
    · simp only [P47.upd, if_true, if_false, show ¬ (qW = rT1) by decide, show ¬ (rB = rT1) by decide,
        show ¬ (qW = qKAP) by decide, show ¬ (rT1 = qKAP) by decide, show ¬ (rB = qKAP) by decide,
        show ¬ (qW = qVAL) by decide, show ¬ (rZERO = qVAL) by decide, show ¬ (rZERO = qKAP) by decide,
        show ¬ (rZERO = rT1) by decide, sW, sB, sc.h0, add_zero, KNP_bQ_zero]
      have := G.hBb
      omega
    intro u ⟨uF, uK, uV, uW, uQ, uI, uT, uw⟩
    apply KNP_Sp.seq
    refine KNP_Sp.mono (KNP_Sp.ofEx (cdq_spec L O u (G.ctx uF) A (G.setU uF) κ W uK uV D hDq
      M hM hCW (by omega) (by omega))) ?_
    intro u2 ⟨c1, c2, c3⟩
    have u2F : Frame h u2 knapRegs [bSS, bDD] := KNP_Fr_trans uF c2 (by decide) (by decide)
    have u2Q : u2.sc qQ = KNP_swF O owner B Dd A Lv qv i := by rw [c2.1 _ (by decide)]; exact uQ
    apply KNP_Sp.seq
    refine KNP_Sp.mono (KNP_updx L O owner M σ G.hσ hM hCW G.hO G.hownb qQ bDD (by decide)
      (by decide) (by decide) (by decide) D B _ u2 (G.ctx u2F) (G.own u2F) c1 (G.regB u2F) G.hBb u2Q
      (by rw [← sQ]; exact sQb)) ?_
    intro u3 ⟨d1, d2, d3, d4⟩
    have u3F : Frame h u3 knapRegs [bSS, bDD] := KNP_Fr_trans u2F d3 (by decide) (by decide)
    have u3W : u3.sc qW = W := by rw [d3.1 _ (by decide), c2.1 _ (by decide)]; exact uW
    have u3I : u3.sc qI = (i : ℚ) := by rw [d3.1 _ (by decide), c2.1 _ (by decide)]; exact uI
    have u3T : u3.sc qTOT = ((3 * Dd * n : ℕ) : ℚ) := by
      rw [d3.1 _ (by decide), c2.1 _ (by decide)]; exact uT
    have u3O : u3.sc rONE = 1 := (G.ctx u3F).h1
    apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
    apply KNP_Sp.seq; apply KNP_Sp.mul (by decide) (by decide) (by decide)
    apply KNP_Sp.add (by decide) (by decide) (by decide)
    refine ⟨by simp [P47.upd, u3I, u3O], by simp [P47.upd, u3T],
      ⟨KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd u3F _ (by decide) _ _) _ (by decide) _ _) _ (by decide) _ _,
        ?_, ?_, ?_⟩, ?_⟩
    · simp only [P47.upd, if_true, show ¬ (qW = qI) by decide, show ¬ (qW = rT1) by decide, if_false,
        u3W]
      exact KNP_wR_succ Lv Dd i
    · simp only [P47.upd, show ¬ (qQ = qI) by decide, show ¬ (qQ = qW) by decide,
        show ¬ (qQ = rT1) by decide, if_false]
      rw [d1, KNP_swF_succ, KNP_ansCD_eq O κ W A D hDq]
    · simp only [P47.upd, show ¬ (qQ = qI) by decide, show ¬ (qQ = qW) by decide,
        show ¬ (qQ = rT1) by decide, if_false]
      exact d2
    · simp only [P47.upd, if_true, if_false, show ¬ (qW = rT1) by decide, show ¬ (qI = qW) by decide,
        show ¬ (qI = rT1) by decide, show ¬ (rONE = qW) by decide, show ¬ (rONE = rT1) by decide,
        u3W, u3I, u3O, KNP_wR_succ, KNP_bQ_one]
      omega
  · intro s ⟨sF, sW, sQ, sQb⟩ hsI hsT hw
    refine ⟨sF, sQ, sQb, ?_⟩
    have e1 : 3 * Dd * n + 1 ≤ (M + 1000) ^ 3 := by omega
    have e2 : 4 * (M + 1000) ^ 6 + L.CW + 2 * bitSizeQ (((3 * Dd * n : ℕ) : ℚ)) ≤ 5 * (M + 1000) ^ 6 := by
      omega
    have e3 : (3 * Dd * n + 1) * (4 * (M + 1000) ^ 6 + L.CW + 2 * bitSizeQ (((3 * Dd * n : ℕ) : ℚ))) ≤
        (M + 1000) ^ 3 * (5 * (M + 1000) ^ 6) := Nat.mul_le_mul e1 e2
    have e4 : (M + 1000) ^ 3 * (5 * (M + 1000) ^ 6) = 5 * (M + 1000) ^ 9 := by ring
    have e5 : 5 * (M + 1000) ^ 9 ≤ (M + 1000) ^ 10 := KNP_Xabs M 9 5 (by norm_num)
    have e6 : 200 + 10 * M * M + 10 * M ≤ (M + 1000) ^ 9 := by
      have := KNP_Xpow M (show 3 ≤ 9 by norm_num); omega
    have e7 : 10 * (M + 1000) ^ 9 ≤ (M + 1000) ^ 10 := KNP_Xabs M 9 10 (by norm_num)
    omega

set_option maxHeartbeats 1000000 in
theorem KNP_power (G : KNP_G L O owner h A B R Dd M σ) (g : HS)
    (hF : Frame h g knapRegs [bSS, bDD]) (hNP1 : g.sc qNP1 = ((n + 1 : ℕ) : ℚ)) (hT : g.sc qTOT = 1)
    (hRr : g.sc qR = (R : ℚ)) (hDG : g.sc qDG = 0) (hQ : g.sc qQ = 0) :
    KNP_Sp L O (.loop qDG qR (.seq (.mul qTOT qTOT qNP1) (.add qDG qDG rONE))) g (fun g' =>
      Frame h g' knapRegs [bSS, bDD] ∧ g'.sc qNP1 = ((n + 1 : ℕ) : ℚ) ∧
      g'.sc qTOT = (((n + 1) ^ R : ℕ) : ℚ) ∧ g'.sc qR = (R : ℚ) ∧ g'.sc qQ = 0 ∧
      g'.w ≤ g.w + 10 * (M + 1000) ^ 3) := by
  have hM := G.hM
  have hR := G.hR
  have hCW := G.hCW
  have X2 := KNP_X2 M
  have X23 : 1000 * (M + 1000) ^ 2 ≤ (M + 1000) ^ 3 := KNP_Xabs M 2 1000 (by norm_num)
  apply KNP_loopW R (by decide) (by decide)
    (fun j s => Frame h s knapRegs [bSS, bDD] ∧ s.sc qNP1 = ((n + 1 : ℕ) : ℚ) ∧
      s.sc qTOT = (((n + 1) ^ j : ℕ) : ℚ) ∧ s.sc qQ = 0) (50 + 4 * (M + 1000) ^ 2)
    (fun j s w' hP => hP) ⟨hF, hNP1, by rw [hT]; simp, hQ⟩ hDG hRr
  · intro j hj s ⟨sF, s1, sT, sQ⟩ hsj hsR
    have sO : s.sc rONE = 1 := (G.ctx sF).h1
    have b1 : bitSizeQ ((((n + 1) ^ j : ℕ) : ℚ)) ≤ (M + 1000) ^ 2 :=
      KNP_bits_pow n R M _ hM hR (Nat.pow_le_pow_right (by omega) hj.le)
    have b2 : bitSizeQ ((((n + 1) ^ (j + 1) : ℕ) : ℚ)) ≤ (M + 1000) ^ 2 :=
      KNP_bits_pow n R M _ hM hR (Nat.pow_le_pow_right (by omega) hj)
    have b3 : bitSizeQ (((n + 1 : ℕ) : ℚ)) ≤ M + 2 := by have := KNP_bQ_nat_le (n + 1); omega
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := KNP_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 1 := by
      have := KNP_bQ_nat_le (j + 1); push_cast at this; omega
    have hpw : (((n + 1) ^ j : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) = (((n + 1) ^ (j + 1) : ℕ) : ℚ) := by
      push_cast; ring
    apply KNP_Sp.seq; apply KNP_Sp.mul (by decide) (by decide) (by decide)
    apply KNP_Sp.add (by decide) (by decide) (by decide)
    refine ⟨by simp [P47.upd, hsj, sO], by simp [P47.upd, hsR],
      ⟨KNP_Fr_upd (KNP_Fr_upd sF _ (by decide) _ _) _ (by decide) _ _, by simp [P47.upd, s1],
        by simp only [P47.upd, if_true, show ¬ (qTOT = qDG) by decide, if_false, sT, s1, hpw],
        by simp [P47.upd, sQ]⟩, ?_⟩
    simp only [P47.upd, if_true, if_false, show ¬ (qDG = qTOT) by decide,
      show ¬ (rONE = qTOT) by decide, show ¬ (qNP1 = qTOT) by decide, sT, s1, hpw, hsj, sO, KNP_bQ_one]
    omega
  · intro s ⟨sF, s1, sT, sQ⟩ hsj hsR hw
    refine ⟨sF, s1, sT, hsR, sQ, ?_⟩
    have bR : bitSizeQ ((R : ℚ)) ≤ M + 1 := by have := KNP_bQ_nat_le R; omega
    have e1 : (R + 1) * (50 + 4 * (M + 1000) ^ 2 + L.CW + 2 * bitSizeQ ((R : ℚ))) ≤
        (M + 1000) * (6 * (M + 1000) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
    have e2 : (M + 1000) * (6 * (M + 1000) ^ 2) = 6 * (M + 1000) ^ 3 := by ring
    omega

theorem KNP_final_poly (M n R : ℕ) (hn : n ≤ M) :
    ((n + 1) ^ R + 1) * (4 * (M + 1000) ^ 6) + (n + 1) * (4 * (M + 1000) ^ 6) +
      2 * (M + 1000) ^ 10 + 1000 * (M + 1000) ^ 3 ≤ (M + 1000) ^ (R + 12) := by
  have p1 : (n + 1) ^ R ≤ (M + 1000) ^ R := Nat.pow_le_pow_left (by omega) R
  have p0 : 1 ≤ (M + 1000) ^ R := Nat.one_le_pow _ _ (by omega)
  have q1 : ((n + 1) ^ R + 1) * (4 * (M + 1000) ^ 6) ≤ (M + 1000) ^ R * (8 * (M + 1000) ^ 6) := by
    have : (n + 1) ^ R + 1 ≤ 2 * (M + 1000) ^ R := by omega
    calc ((n + 1) ^ R + 1) * (4 * (M + 1000) ^ 6) ≤ (2 * (M + 1000) ^ R) * (4 * (M + 1000) ^ 6) :=
          Nat.mul_le_mul_right _ this
      _ = (M + 1000) ^ R * (8 * (M + 1000) ^ 6) := by ring
  have q2 : (n + 1) * (4 * (M + 1000) ^ 6) ≤ 4 * (M + 1000) ^ 7 := by
    calc (n + 1) * (4 * (M + 1000) ^ 6) ≤ (M + 1000) * (4 * (M + 1000) ^ 6) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 4 * (M + 1000) ^ 7 := by ring
  have q3 : (M + 1000) ^ R * (8 * (M + 1000) ^ 6) = 8 * (M + 1000) ^ (R + 6) := by ring
  have q4 : 8 * (M + 1000) ^ (R + 6) ≤ (M + 1000) ^ (R + 7) := KNP_Xabs M (R + 6) 8 (by norm_num)
  have q5 : (M + 1000) ^ 7 ≤ (M + 1000) ^ (R + 10) := KNP_Xpow M (by omega)
  have q6 : (M + 1000) ^ 10 ≤ (M + 1000) ^ (R + 10) := KNP_Xpow M (by omega)
  have q7 : (M + 1000) ^ (R + 7) ≤ (M + 1000) ^ (R + 10) := KNP_Xpow M (by omega)
  have q10 : 1000 * (M + 1000) ^ 3 ≤ (M + 1000) ^ 4 := KNP_Xabs M 3 1000 (by norm_num)
  have q11 : (M + 1000) ^ 4 ≤ (M + 1000) ^ (R + 10) := KNP_Xpow M (by omega)
  have q8 : 100 * (M + 1000) ^ (R + 10) ≤ (M + 1000) ^ (R + 11) := KNP_Xabs M (R + 10) 100 (by norm_num)
  have q9 : 2 * (M + 1000) ^ (R + 11) ≤ (M + 1000) ^ (R + 12) := KNP_Xabs M (R + 11) 2 (by norm_num)
  omega

end G2

set_option maxHeartbeats 1000000 in
theorem knap_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (A : Finset (Fin n)) (hA : SetArr h bU A)
    (B : ℚ) (hB : 0 < B) (hBr : h.sc rB = B) (R Dd : ℕ) (hDd : 0 < Dd)
    (M σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hR : R ≤ M) (hD : Dd ≤ M)
    (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M) (hO : OK O owner σ) (hcd : CDok n O)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O (knapSt R Dd) h h' ∧ h'.sc qQ = knapR O owner B R Dd A ∧
      Frame h h' knapRegs [bSS, bDD] ∧ bitSizeQ (h'.sc qQ) ≤ M ∧
      h'.w ≤ h.w + (M + 1000) ^ (R + 12) := by
  have G : KNP_G L O owner h A B R Dd M σ :=
    ⟨hc, hown, hA, hB, hBr, hDd, hσ, hM, hR, hD, hCW, hBb, hO, hcd, hownb⟩
  have M1 := G.M1
  have X2 := KNP_X2 M
  have X23 : 1000 * (M + 1000) ^ 2 ≤ (M + 1000) ^ 3 := KNP_Xabs M 2 1000 (by norm_num)
  have X3R : (M + 1000) ^ 3 ≤ (M + 1000) ^ (R + 10) := KNP_Xpow M (by omega)
  have X10 : 1000 * (M + 1000) ^ (R + 10) ≤ (M + 1000) ^ (R + 11) :=
    KNP_Xabs M (R + 10) 1000 (by norm_num)
  have bn : bitSizeQ ((n : ℚ)) ≤ M + 1 := by have := KNP_bQ_nat_le n; omega
  have bn1 : bitSizeQ ((n : ℚ) + 1) ≤ M + 2 := by
    have := KNP_bQ_nat_le (n + 1); push_cast at this; omega
  have bR : bitSizeQ ((R : ℚ)) ≤ M + 1 := by have := KNP_bQ_nat_le R; omega
  show KNP_Sp L O (knapSt R Dd) h _
  rw [KNP_knapSt_eq]
  simp only [seqs]
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.add (by decide) (by decide) (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  refine KNP_Sp.pre (fun t => Frame h t knapRegs [bSS, bDD] ∧ t.sc qNP1 = ((n + 1 : ℕ) : ℚ) ∧
      t.sc qTOT = 1 ∧ t.sc qR = (R : ℚ) ∧ t.sc qDG = 0 ∧ t.sc qQ = 0 ∧
      t.w ≤ h.w + (200 + 4 * M)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
  · exact KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_upd (KNP_Fr_refl _ _ _) _
      (by decide) _ _) _ (by decide) _ _) _ (by decide) _ _) _ (by decide) _ _) _ (by decide) _ _
  · simp [P47.upd, hc.hn, hc.h1]
  · simp [P47.upd]
  · simp [P47.upd]
  · simp [P47.upd]
  · simp [P47.upd]
  · simp only [P47.upd, if_true, if_false, show ¬ (rN = qQ) by decide, show ¬ (rONE = qQ) by decide,
      hc.hn, hc.h1, KNP_bQ_zero, KNP_bQ_one]
    omega
  intro t ⟨tF, t1, tT, tR, tDG, tQ, tw⟩
  apply KNP_Sp.seq
  refine KNP_Sp.mono (KNP_power G t tF t1 tT tR tDG tQ) ?_
  intro t2 ⟨pF, p1, pT, pR, pQ, pw⟩
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq
  refine KNP_Sp.mono (KNP_enum G _ (KNP_Fr_upd pF _ (by decide) _ _) (by simp [P47.upd, p1])
    (by simp [P47.upd, pR]) (by simp [P47.upd, pT]) (by simp [P47.upd]) (by simp [P47.upd, pQ])) ?_
  intro t3 ⟨eF, eQ, eQb, ew⟩
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq; apply KNP_Sp.const (by decide)
  apply KNP_Sp.seq
  refine KNP_Sp.mono (KNP_single G _ (KNP_Fr_upd (KNP_Fr_upd eF _ (by decide) _ _) _ (by decide) _ _)
    (enumR O owner B R A) (by simp [P47.upd, eQ]) (by simp [P47.upd]) (by simp [P47.upd])) ?_
  intro t4 ⟨sF, sQ, sL, sLb, sw⟩
  have t4Z : t4.sc rZERO = 0 := (G.ctx sF).h0
  have bLR : bitSizeQ (LR O owner B A) ≤ M := by rw [← sL]; exact sLb
  have bQ4 : bitSizeQ (t4.sc qQ) ≤ M := by rw [sQ, ← eQ]; exact eQb
  have X210 : (M + 1000) ^ 2 ≤ (M + 1000) ^ 10 := KNP_Xpow M (by norm_num)
  simp only [P47.upd, KNP_bQ_zero] at ew sw
  by_cases hpos : 0 < LR O owner B A
  · apply KNP_Sp.ite_t (by decide) (by decide) (by rw [t4Z, sL]; exact hpos)
    refine KNP_Sp.mono (KNP_sweepL G (testW L t4 rZERO qL) (KNP_Fr_w sF _) _ sL bLR hpos _ sQ
      (by rw [← sQ]; exact bQ4)) ?_
    intro t5 ⟨wF, wQ, wQb, ww⟩
    refine ⟨?_, wF, wQb, ?_⟩
    · rw [wQ, knapR, if_pos hpos]; rfl
    · simp only [testW, t4Z, sL, KNP_bQ_zero] at ww
      have := KNP_final_poly M n R hM
      omega
  · apply KNP_Sp.ite_f (by decide) (by decide) (by rw [t4Z, sL]; exact hpos)
    apply KNP_Sp.skip
    refine ⟨?_, KNP_Fr_w sF _, ?_, ?_⟩
    · simp only [testW]; rw [sQ, knapR, if_neg hpos]
    · simp only [testW]; exact bQ4
    · simp only [testW, t4Z, sL, KNP_bQ_zero]
      have := KNP_final_poly M n R hM
      omega

end P511


def MBFM511_C3_marker : ℕ := 0


