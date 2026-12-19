-- Prove2me | Definitions.hex_62.hex_74.Def_MBFM47_C5
-- name    : MBFM47_C5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T03:15:31.412153+00:00
-- url     : https://prove2.me/theorems/6274fab3-6155-51bb-af11-00444ad71c8c
-- title:
--   Theorem 4.7 program library (C5)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 4.7 mechanism (Multidimensional Budget-Feasible Mechanism Design, Section 4). It contains machine-level semantics lemmas, a high-level language with a verified compiler to the oracle RAM, the parametric LP solver for $\mathrm{BFLP}$/$\mathrm{CDLP}$ (two-constraint linear programs solved with demand queries), and the correctness, work bounds, and output law of each program stage. It is consumed by the proof of `MultidimBFM.theorem_4_7_v2_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design, Theorem 4.7 and Lemma 4.9 (polynomial-time implementation)

import Definitions.hex_f6.hex_ce.Def_MBFM47_C4


set_option linter.unusedSimpArgs false

namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

theorem MnF_size_mul (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

theorem MnF_size_add (x y : ℕ) : Nat.size (x + y) ≤ max (Nat.size x) (Nat.size y) + 1 := by
  rw [Nat.size_le, pow_succ]
  have h1 := Nat.lt_size_self x; have h2 := Nat.lt_size_self y
  have h3 : 2 ^ Nat.size x ≤ 2 ^ max (Nat.size x) (Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h4 : 2 ^ Nat.size y ≤ 2 ^ max (Nat.size x) (Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega

theorem MnF_bQ_frac (q : ℚ) (a : ℤ) (b : ℕ) (hb : 0 < b) (hq : q = (a : ℚ) / (b : ℚ)) :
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

theorem MnF_bQ_pos (q : ℚ) : 1 ≤ bitSizeQ q := by
  unfold bitSizeQ
  have : 1 ≤ Nat.size q.den := by
    rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]; exact q.den_nz
  omega

theorem MnF_bQ_mul (a b : ℚ) : bitSizeQ (a * b) ≤ bitSizeQ a + bitSizeQ b := by
  have := MnF_bQ_frac (a * b) (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos) (by
    push_cast
    rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den])
  rw [Int.natAbs_mul] at this
  have := MnF_size_mul a.num.natAbs b.num.natAbs
  have := MnF_size_mul a.den b.den
  unfold bitSizeQ at *; omega

theorem MnF_bQ_inv (a : ℚ) : bitSizeQ a⁻¹ ≤ bitSizeQ a := by
  have hb : bitSizeQ a = Nat.size a.num.natAbs + Nat.size a.den := rfl
  rw [hb]
  have e : a⁻¹ = (a.den : ℚ) / (a.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a]
    rw [inv_div]
  rcases lt_trichotomy a.num 0 with h | h | h
  · have := MnF_bQ_frac a⁻¹ (-(a.den : ℤ)) (a.num.natAbs) (by omega) (by
      have : ((a.num.natAbs : ℕ) : ℚ) = -(a.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
      rw [this, e]; push_cast; simp [neg_div, div_neg])
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at this; omega
  · have : a = 0 := Rat.zero_of_num_zero h
    subst this; simp [bitSizeQ]
  · have := MnF_bQ_frac a⁻¹ ((a.den : ℤ)) (a.num.natAbs) (by omega) (by
      have : ((a.num.natAbs : ℕ) : ℚ) = (a.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast h)]
      rw [this, e]; push_cast; rfl)
    simp only [Int.natAbs_natCast] at this; omega

theorem MnF_bQ_div (a b : ℚ) : bitSizeQ (a / b) ≤ bitSizeQ a + bitSizeQ b := by
  rw [div_eq_mul_inv]; have := MnF_bQ_mul a b⁻¹; have := MnF_bQ_inv b; omega

theorem MnF_bQ_add (a b : ℚ) : bitSizeQ (a + b) ≤ 2 * (bitSizeQ a + bitSizeQ b) + 1 := by
  have := MnF_bQ_frac (a + b) (a.num * b.den + b.num * a.den) (a.den * b.den)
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
  have := MnF_size_add (a.num.natAbs * b.den) (b.num.natAbs * a.den)
  have := MnF_size_mul a.num.natAbs b.den
  have := MnF_size_mul b.num.natAbs a.den
  have := MnF_size_mul a.den b.den
  unfold bitSizeQ at *; omega

theorem MnF_bQ_neg (a : ℚ) : bitSizeQ (-a) = bitSizeQ a := by
  simp [bitSizeQ]

theorem MnF_bQ_sub (a b : ℚ) : bitSizeQ (a - b) ≤ 2 * (bitSizeQ a + bitSizeQ b) + 1 := by
  rw [sub_eq_add_neg]; have := MnF_bQ_add a (-b); rw [MnF_bQ_neg] at this; exact this

theorem MnF_bQ_nat (j : ℕ) : bitSizeQ (j : ℚ) = Nat.size j + 1 := by
  simp [bitSizeQ]

theorem MnF_bQ_nat_le (j : ℕ) : bitSizeQ (j : ℚ) ≤ j + 1 := by
  rw [MnF_bQ_nat]; have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := j)); omega

theorem MnF_bQ_zero : bitSizeQ (0 : ℚ) = 1 := by simp [bitSizeQ]
theorem MnF_bQ_one : bitSizeQ (1 : ℚ) = 2 := by simp [bitSizeQ]
theorem MnF_bQ_two : bitSizeQ (2 : ℚ) = 3 := by
  have := MnF_bQ_nat 2; simp at this; rw [this]; decide

theorem MnF_ixOf (j : ℕ) : ixOf (j : ℚ) = some j := by
  simp [ixOf]

def MnF_Sp (L : Lay) (O : Oracle) (S : St) (h : HS) (Q : HS → Prop) : Prop := ∃ h', Runs L O S h h' ∧ Q h'

def MnF_bumpW (h : HS) (d : ℕ) : HS := { h with w := h.w + d }

section SpRules
variable {L : Lay} {O : Oracle}

theorem MnF_Sp.mono {S h Q Q'} (H : MnF_Sp L O S h Q) (hQ : ∀ h', Q h' → Q' h') : MnF_Sp L O S h Q' := by
  obtain ⟨h', r, q⟩ := H; exact ⟨h', r, hQ _ q⟩

theorem MnF_Sp.seq {s t h Q} (H : MnF_Sp L O s h (fun h1 => MnF_Sp L O t h1 Q)) : MnF_Sp L O (.seq s t) h Q := by
  obtain ⟨h1, r1, h2, r2, q⟩ := H; exact ⟨h2, Runs.seq r1 r2, q⟩

theorem MnF_Sp.skip {h Q} (H : Q h) : MnF_Sp L O .skip h Q := ⟨h, Runs.skip, H⟩

theorem MnF_Sp.const {x q h Q} (hx : x < 32)
    (H : Q { h with sc := upd h.sc x q, w := h.w + (20 + bitSizeQ q) }) : MnF_Sp L O (.const x q) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, if_true]⟩, H⟩

theorem MnF_Sp.add {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := upd h.sc x (h.sc y + h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y + h.sc z)) }) :
    MnF_Sp L O (.add x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem MnF_Sp.sub {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := upd h.sc x (h.sc y - h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y - h.sc z)) }) :
    MnF_Sp L O (.sub x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem MnF_Sp.mul {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := upd h.sc x (h.sc y * h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y * h.sc z)) }) :
    MnF_Sp L O (.mul x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem MnF_Sp.div {x y z h Q} (hx : x < 32) (hy : y < 32) (hz : z < 32)
    (H : Q { h with sc := upd h.sc x (h.sc y / h.sc z), w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y / h.sc z)) }) :
    MnF_Sp L O (.div x y z) h Q :=
  ⟨_, ⟨1, by simp only [exe, arith, hx, hy, hz, and_self, if_true]⟩, H⟩

theorem MnF_Sp.ld {x o i h Q} (j : ℕ) (hx : x < 32) (ho : o < 16) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with sc := upd h.sc x (h.ar o j), w := h.w + (L.CW + bitSizeQ (h.ar o j)) }) :
    MnF_Sp L O (.ld x o i) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, ho, hi, and_self, if_true, hj, MnF_ixOf, hjN]⟩, H⟩

theorem MnF_Sp.st {o i x h Q} (j : ℕ) (hx : x < 32) (ho : o < 16) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with ar := upd2 h.ar o j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    MnF_Sp L O (.st o i x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, ho, hi, and_self, if_true, hj, MnF_ixOf, hjN]⟩, H⟩

theorem MnF_Sp.qst {i x h Q} (j : ℕ) (hx : x < 32) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with qb := upd h.qb j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    MnF_Sp L O (.qst i x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, hi, and_self, if_true, hj, MnF_ixOf, hjN]⟩, H⟩

theorem MnF_Sp.rld {x i h Q} (j : ℕ) (hx : x < 32) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with sc := upd h.sc x (h.rb j), w := h.w + (L.CW + bitSizeQ (h.rb j)) }) :
    MnF_Sp L O (.rld x i) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, hi, and_self, if_true, hj, MnF_ixOf, hjN]⟩, H⟩

theorem MnF_Sp.query {l h Q} (len : ℕ) (hl : l < 32) (hj : h.sc l = (len : ℚ)) (hjN : len ≤ L.N)
    (H : Q { h with rb := ansBuf h (O (qList h len)), w := h.w + (L.CW + bitSizeQ (h.sc l) + listBits (qList h len) + listBits (O (qList h len))) }) :
    MnF_Sp L O (.query l) h Q :=
  ⟨_, ⟨1, by simp only [exe, hl, if_true, hj, MnF_ixOf, hjN]⟩, H⟩

theorem MnF_Sp.ost {i x h Q} (j : ℕ) (hx : x < 32) (hi : i < 32) (hj : h.sc i = (j : ℚ))
    (hjN : j < L.N)
    (H : Q { h with out := upd h.out j (h.sc x), w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    MnF_Sp L O (.ost i x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, hi, and_self, if_true, hj, MnF_ixOf, hjN]⟩, H⟩

theorem MnF_Sp.olen {x h Q} (hx : x < 32)
    (H : Q { h with olen := h.sc x, w := h.w + (L.CW + bitSizeQ (h.sc x)) }) :
    MnF_Sp L O (.olen x) h Q :=
  ⟨_, ⟨1, by simp only [exe, hx, if_true]⟩, H⟩

theorem MnF_Sp.ite_t {x y s t h Q} (hx : x < 32) (hy : y < 32) (hc : h.sc x < h.sc y)
    (H : MnF_Sp L O s (testW L h x y) Q) : MnF_Sp L O (.ite x y s t) h Q := by
  obtain ⟨h', r, q⟩ := H; exact ⟨h', Runs.ite_t hx hy hc r, q⟩

theorem MnF_Sp.ite_f {x y s t h Q} (hx : x < 32) (hy : y < 32) (hc : ¬ h.sc x < h.sc y)
    (H : MnF_Sp L O t (testW L h x y) Q) : MnF_Sp L O (.ite x y s t) h Q := by
  obtain ⟨h', r, q⟩ := H; exact ⟨h', Runs.ite_f hx hy hc r, q⟩

def MnF_tC (L : Lay) (h : HS) (x y : ℕ) : ℕ := L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)

theorem MnF_testW_eq (h : HS) (x y : ℕ) : testW L h x y = MnF_bumpW h (MnF_tC L h x y) := rfl

theorem MnF_Sp.ifEq_eq {x y s t h Q} (hx : x < 32) (hy : y < 32) (he : h.sc x = h.sc y)
    (H : MnF_Sp L O s (MnF_bumpW h (2 * MnF_tC L h x y)) Q) : MnF_Sp L O (ifEq x y s t) h Q := by
  unfold ifEq
  refine MnF_Sp.ite_f hx hy (by rw [he]; exact lt_irrefl _) (MnF_Sp.ite_f hy hx ?_ ?_)
  · simp [testW, he]
  · have e : testW L (testW L h x y) y x = MnF_bumpW h (2 * MnF_tC L h x y) := by
      simp only [testW, MnF_bumpW, MnF_tC, he]; congr 1; ring
    rw [e]; exact H

theorem MnF_Sp.ifEq_ne {x y s t h Q} (hx : x < 32) (hy : y < 32) (he : h.sc x ≠ h.sc y)
    (H : ∀ d, d ≤ 2 * MnF_tC L h x y → MnF_Sp L O t (MnF_bumpW h d) Q) : MnF_Sp L O (ifEq x y s t) h Q := by
  unfold ifEq
  rcases lt_or_gt_of_ne he with hl | hl
  · exact MnF_Sp.ite_t hx hy hl (H _ (by unfold MnF_tC; omega))
  · refine MnF_Sp.ite_f hx hy (not_lt.mpr hl.le) (MnF_Sp.ite_t hy hx (by simpa [testW] using hl) ?_)
    have e : testW L (testW L h x y) y x = MnF_bumpW h (2 * MnF_tC L h x y) := by
      simp only [testW, MnF_bumpW, MnF_tC]; congr 1; ring
    rw [e]; exact H _ le_rfl

theorem MnF_Sp.forUp {i bnd body h0 Q} (N : ℕ) (hi : i < 32) (hb : bnd < 32) (hib : i ≠ bnd)
    (hi1 : i ≠ rONE) (hN : h0.sc bnd = (N : ℚ)) (h1 : h0.sc rONE = 1) (I : ℕ → HS → Prop)
    (hI0 : I 0 { h0 with sc := upd h0.sc i 0, w := h0.w + (20 + bitSizeQ 0) })
    (hstep : ∀ j < N, ∀ h, I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) → h.sc rONE = 1 →
      MnF_Sp L O body (MnF_bumpW h (MnF_tC L h i bnd)) (fun h1 => h1.sc i = (j : ℚ) ∧ h1.sc bnd = (N : ℚ) ∧
        h1.sc rONE = 1 ∧ I (j + 1) { h1 with sc := upd h1.sc i ((j : ℚ) + 1), w := h1.w + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) }))
    (hQ : ∀ h, I N h → h.sc i = (N : ℚ) → h.sc bnd = (N : ℚ) → h.sc rONE = 1 →
      Q (MnF_bumpW h (MnF_tC L h i bnd))) :
    MnF_Sp L O (P47.forUp i bnd body) h0 Q := by
  unfold P47.forUp
  apply MnF_Sp.seq; apply MnF_Sp.const hi

  have key : ∀ m j h, j + m = N → I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      h.sc rONE = 1 → MnF_Sp L O (.loop i bnd (.seq body (.add i i rONE))) h Q := by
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
      have hadd : Runs L O (.add i i rONE) h1 { h1 with sc := upd h1.sc i ((j : ℚ) + 1), w := h1.w + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) } := by
        refine ⟨1, ?_⟩
        simp only [exe, arith, hi, show rONE < 32 by decide, and_self, if_true, hi1', h11,
          MnF_bQ_one]
      have hne : ∀ q : ℚ, upd h1.sc i q bnd = h1.sc bnd := fun q => by simp [upd, Ne.symm hib]
      have hne1 : ∀ q : ℚ, upd h1.sc i q rONE = h1.sc rONE := fun q => by simp [upd, Ne.symm hi1]
      obtain ⟨hf, rf, qf⟩ := ih (j + 1) _ (by omega) hI1 (by simp [upd]) (by simp only [hne, hb1])
        (by simp only [hne1, h11])
      exact ⟨hf, Runs.loop_step hi hb hc (Runs.seq r1 hadd) rf, qf⟩
  have hne : upd h0.sc i 0 bnd = h0.sc bnd := by simp [upd, Ne.symm hib]
  have hne1 : upd h0.sc i 0 rONE = h0.sc rONE := by simp [upd, Ne.symm hi1]
  exact key N 0 _ (by omega) hI0 (by simp [upd]) (by simp only [hne, hN]) (by simp only [hne1, h1])

end SpRules

theorem MnF_bQc (q : ℚ) (j : ℕ) (h : q = (j : ℚ)) : bitSizeQ q ≤ j + 1 := h ▸ MnF_bQ_nat_le j

theorem MnF_Sp.pre {L : Lay} {O : Oracle} {S h Q} (P : HS → Prop) (hP : P h)
    (H : ∀ h', P h' → MnF_Sp L O S h' Q) : MnF_Sp L O S h Q := H h hP

theorem MnF_leader_le {n k : ℕ} (owner : Fin n → Fin k) (e : Fin n) : leader owner e ≤ e :=
  Finset.min'_le _ _ (by simp)

theorem MnF_leader_owner {n k : ℕ} (owner : Fin n → Fin k) (e : Fin n) :
    owner (leader owner e) = owner e := by
  unfold leader
  exact (Finset.mem_filter.mp (Finset.min'_mem (univ.filter (fun f => owner f = owner e)) ⟨e, by simp⟩)).2

theorem MnF_leader_min {n k : ℕ} (owner : Fin n → Fin k) (e g : Fin n) (hg : owner g = owner e) :
    leader owner e ≤ g :=
  Finset.min'_le _ _ (by simp [hg])

theorem MnF_S1_own (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (M : ℕ)
    (hLN : n + 8 ≤ L.N) (hbo : ∀ e : Fin n, bitSizeQ (((owner e : ℕ)) : ℚ) ≤ M) (hnM : n ≤ M)
    (h : HS) (h1 : h.sc rONE = 1) (hn : h.sc rN = n)
    (hin : ∀ e : Fin n, h.ar aIN (3 + e) = ((owner e : ℕ) : ℚ)) :
    MnF_Sp L O (forUp rE rN (seqs [.const rT1 3, .add rT1 rT1 rE, .ld rT2 aIN rT1, .st aOWN rE rT2])) h
      (fun h' => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → h'.sc x = h.sc x) ∧
        (∀ o, o ≠ aOWN → h'.ar o = h.ar o) ∧ OwnArr h' owner ∧ h'.out = h.out ∧
        h'.olen = h.olen ∧ h'.w ≤ h.w + (n + 1) * (10 * (L.CW + M + 100))) := by
  have b3 : bitSizeQ (3 : ℚ) ≤ 4 := by simpa using MnF_bQ_nat_le 3
  apply MnF_Sp.forUp n (by decide) (by decide) (by decide) (by decide) hn h1
    (fun j h' => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → h'.sc x = h.sc x) ∧
        (∀ o, o ≠ aOWN → h'.ar o = h.ar o) ∧ (∀ e : Fin n, (e : ℕ) < j → h'.ar aOWN e = owner e) ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧ h'.w ≤ h.w + 21 + j * (10 * (L.CW + M + 100)))
  · refine ⟨fun x hx _ _ => by simp [upd, hx], fun o _ => rfl, fun e he => absurd he (by omega),
      rfl, rfl, by simp [MnF_bQ_zero]⟩
  · intro j hj h' hI hj' hN' h1'
    obtain ⟨hsc, har, hown, hout, holen, hw⟩ := hI
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
    apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
    apply MnF_Sp.seq; apply MnF_Sp.ld (3 + j) (by decide) (by decide) (by decide)
      (by simp [upd, MnF_bumpW, hj']) (by omega)
    apply MnF_Sp.st j (by decide) (by decide) (by decide) (by simp [upd, MnF_bumpW, hj']) (by omega)
    have hin' : h'.ar aIN (3 + j) = ((owner ⟨j, hj⟩ : ℕ) : ℚ) := by
      rw [har _ (by decide)]; exact hin ⟨j, hj⟩
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := MnF_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have bj3 : bitSizeQ ((3 : ℚ) + j) ≤ M + 4 := by
      have := MnF_bQc ((3 : ℚ) + j) (3 + j) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    have bo := hbo ⟨j, hj⟩
    refine ⟨by simp [upd, MnF_bumpW, hj'], by simp [upd, MnF_bumpW, hN'], by simp [upd, MnF_bumpW, h1'], ?_⟩
    refine ⟨fun x hx hx1 hx2 => by simp [upd, MnF_bumpW, hx, hx1, hx2, hsc x hx hx1 hx2],
      fun o ho => by ext i; simp [upd2, MnF_bumpW, ho, har o ho], fun e he => ?_, by simp [MnF_bumpW, hout],
      by simp [MnF_bumpW, holen], ?_⟩
    · by_cases hej : (e : ℕ) = j
      · simp [upd2, MnF_bumpW, upd, hej, hin']
        congr 2; exact Fin.ext hej.symm
      · simp only [upd2, MnF_bumpW, hej, and_false, if_false]
        exact hown e (by omega)
    · simp only [MnF_bumpW, upd, MnF_tC, hj', hN', if_true, show (5 : ℕ) ≠ 3 by decide,
        show (6 : ℕ) ≠ 5 by decide, if_false, hin', show (3 : ℕ) ≠ 5 by decide,
        show (0 : ℕ) ≠ 3 by decide]
      have : L.CW + bitSizeQ (j : ℚ) + bitSizeQ (n : ℚ) + 0 ≤ L.CW + 2 * M + 2 := by omega
      nlinarith
  · intro h' hI hi hb h1'
    obtain ⟨hsc, har, hown, hout, holen, hw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    refine ⟨fun x hx hx1 hx2 => by simp [MnF_bumpW, hsc x hx hx1 hx2], fun o ho => har o ho,
      fun e => hown e e.2, hout, holen, ?_⟩
    simp only [MnF_bumpW, MnF_tC, hi, hb]
    nlinarith

def MnF_InvL {n k : ℕ} (owner : Fin n → Fin k) (e : Fin n) (f : ℕ) (h : HS) : Prop :=
  (h.sc rFL = 1 ∧ h.sc rVD = ((leader owner e : ℕ) : ℚ) ∧ (leader owner e : ℕ) < f) ∨
  (h.sc rFL = 0 ∧ h.sc rVD = ((e : ℕ) : ℚ) ∧ f ≤ (leader owner e : ℕ))

theorem MnF_S1_ib (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (M : ℕ)
    (hbo : ∀ e : Fin n, bitSizeQ (((owner e : ℕ)) : ℚ) ≤ M) (hnM : n ≤ M) (e f : Fin n) (h : HS)
    (hT2 : h.sc rT2 = ((owner f : ℕ) : ℚ)) (hT1 : h.sc rT1 = ((owner e : ℕ) : ℚ))
    (hF : h.sc rF = ((f : ℕ) : ℚ)) (h1 : h.sc rONE = 1) (h0 : h.sc rZERO = 0)
    (hI : MnF_InvL owner e f h) :
    MnF_Sp L O (ifEq rT2 rT1 (.ite rFL rONE (seqs [.add rVD rF rZERO, .const rFL 1]) .skip) .skip) h
      (fun h3 => (∀ x, x ≠ rVD → x ≠ rFL → h3.sc x = h.sc x) ∧ h3.ar = h.ar ∧ h3.out = h.out ∧
        h3.olen = h.olen ∧ MnF_InvL owner e (f + 1) h3 ∧ h3.w ≤ h.w + 4 * (L.CW + 2 * M + 100)) := by
  have bf : bitSizeQ ((f : ℕ) : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le f; omega
  have bt : MnF_tC L h rT2 rT1 ≤ L.CW + 2 * M := by
    unfold MnF_tC; rw [hT2, hT1]; have := hbo f; have := hbo e; omega
  by_cases heq : owner f = owner e
  · apply MnF_Sp.ifEq_eq (by decide) (by decide) (by rw [hT2, hT1, heq])
    rcases hI with ⟨hfl, hvd, hlt⟩ | ⟨hfl, hvd, hle⟩
    · apply MnF_Sp.ite_f (by decide) (by decide) (by simp [MnF_bumpW, hfl, h1])
      apply MnF_Sp.skip
      refine ⟨fun x _ _ => rfl, rfl, rfl, rfl, Or.inl ⟨by simp [testW, MnF_bumpW, hfl],
        by simp [testW, MnF_bumpW, hvd], by omega⟩, ?_⟩
      simp only [testW, MnF_bumpW, hfl, h1, MnF_bQ_one]; omega
    · have hl : (leader owner e : ℕ) = f := le_antisymm (MnF_leader_min owner e f heq) hle
      apply MnF_Sp.ite_t (by decide) (by decide) (by simp [MnF_bumpW, hfl, h1])
      simp only [seqs]
      apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
      apply MnF_Sp.const (by decide)
      refine ⟨fun x hx1 hx2 => by simp [upd, testW, MnF_bumpW, hx1, hx2], rfl, rfl, rfl,
        Or.inl ⟨by simp [upd, testW, MnF_bumpW], by simp [upd, testW, MnF_bumpW, hF, h0, hl], by omega⟩, ?_⟩
      simp only [testW, MnF_bumpW, upd, hfl, h1, hF, h0, MnF_bQ_one, MnF_bQ_zero, add_zero,
        show (12 : ℕ) ≠ 9 by decide, show (4 : ℕ) ≠ 9 by decide, show (8 : ℕ) ≠ 9 by decide,
        if_false]
      omega
  · have hne : h.sc rT2 ≠ h.sc rT1 := by
      rw [hT2, hT1]; intro hh; apply heq; exact Fin.ext (by exact_mod_cast hh)
    apply MnF_Sp.ifEq_ne (by decide) (by decide) hne
    intro d hd
    apply MnF_Sp.skip
    refine ⟨fun x _ _ => rfl, rfl, rfl, rfl, ?_, by simp only [MnF_bumpW]; omega⟩
    rcases hI with ⟨hfl, hvd, hlt⟩ | ⟨hfl, hvd, hle⟩
    · exact Or.inl ⟨hfl, hvd, by omega⟩
    · refine Or.inr ⟨hfl, hvd, ?_⟩
      have : (leader owner e : ℕ) ≠ f := by
        intro hh; apply heq
        rw [← MnF_leader_owner owner e]; congr 1; exact Fin.ext hh.symm
      omega

theorem MnF_S1_inner (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (M : ℕ)
    (hLN : n + 8 ≤ L.N) (hbo : ∀ e : Fin n, bitSizeQ (((owner e : ℕ)) : ℚ) ≤ M) (hnM : n ≤ M)
    (e : Fin n) (h : HS) (h1 : h.sc rONE = 1) (h0 : h.sc rZERO = 0) (hE : h.sc rE = ((e : ℕ) : ℚ))
    (hT1 : h.sc rT1 = ((owner e : ℕ) : ℚ)) (hFL : h.sc rFL = 0) (hVD : h.sc rVD = ((e : ℕ) : ℚ))
    (hown : OwnArr h owner) :
    MnF_Sp L O (forUp rF rE (seqs [.ld rT2 aOWN rF,
        ifEq rT2 rT1 (.ite rFL rONE (seqs [.add rVD rF rZERO, .const rFL 1]) .skip) .skip])) h
      (fun h' => h'.sc rVD = ((leader owner e : ℕ) : ℚ) ∧
        (∀ x, x ≠ rF → x ≠ rT2 → x ≠ rVD → x ≠ rFL → h'.sc x = h.sc x) ∧ h'.ar = h.ar ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧
        h'.w ≤ h.w + ((e : ℕ) + 1) * (20 * (L.CW + M + 100))) := by
  apply MnF_Sp.forUp (e : ℕ) (by decide) (by decide) (by decide) (by decide) hE h1
    (fun f h' => (∀ x, x ≠ rF → x ≠ rT2 → x ≠ rVD → x ≠ rFL → h'.sc x = h.sc x) ∧ h'.ar = h.ar ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧ MnF_InvL owner e f h' ∧
        h'.w ≤ h.w + 21 + f * (20 * (L.CW + M + 100)))
  · refine ⟨fun x hx _ _ _ => by simp [upd, hx], rfl, rfl, rfl,
      Or.inr ⟨by simp [upd, hFL], by simp [upd, hVD], by omega⟩, by simp [MnF_bQ_zero]⟩

  · intro f hf h' hI hf' hE' h1'
    obtain ⟨hsc, har, hout, holen, hinv, hw⟩ := hI
    have hfn : f < n := by have := e.2; omega
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.ld f (by decide) (by decide) (by decide) (by simp [MnF_bumpW, hf'])
      (by omega)
    refine (MnF_S1_ib L O owner M hbo hnM e ⟨f, hfn⟩ _ ?_ ?_ ?_ ?_ ?_ ?_).mono ?_
    · simp [upd, MnF_bumpW, har, hown ⟨f, hfn⟩]
    · simp [upd, MnF_bumpW, hsc rT1 (by decide) (by decide) (by decide) (by decide), hT1]
    · simp [upd, MnF_bumpW, hf']
    · simp [upd, MnF_bumpW, h1']
    · simp [upd, MnF_bumpW, hsc rZERO (by decide) (by decide) (by decide) (by decide), h0]
    · simpa [MnF_InvL, upd, MnF_bumpW] using hinv
    · intro h3 ⟨hsc3, har3, hout3, holen3, hinv3, hw3⟩
      have bf : bitSizeQ ((f : ℕ) : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le f; omega
      have bf1 : bitSizeQ ((f : ℚ) + 1) ≤ M + 2 := by
        have := MnF_bQc ((f : ℚ) + 1) (f + 1) (by push_cast; ring); omega
      have be : bitSizeQ ((e : ℕ) : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le e; omega
      have bo := hbo ⟨f, hfn⟩
      refine ⟨by rw [hsc3 _ (by decide) (by decide)]; simp [upd, MnF_bumpW, hf'],
        by rw [hsc3 _ (by decide) (by decide)]; simp [upd, MnF_bumpW, hE'],
        by rw [hsc3 _ (by decide) (by decide)]; simp [upd, MnF_bumpW, h1'], ?_⟩
      refine ⟨fun x hx1 hx2 hx3 hx4 => ?_, by simp [har3, MnF_bumpW, har],
        by simp [hout3, MnF_bumpW, hout], by simp [holen3, MnF_bumpW, holen], ?_, ?_⟩
      · simp only [upd, hx1, if_false]; rw [hsc3 x hx3 hx4]; simp [upd, MnF_bumpW, hx2, hsc x hx1 hx2 hx3 hx4]
      · have : ∀ q : ℚ, upd h3.sc rF q rFL = h3.sc rFL := fun q => by simp [upd]
        have : ∀ q : ℚ, upd h3.sc rF q rVD = h3.sc rVD := fun q => by simp [upd]
        simpa [MnF_InvL, upd] using hinv3
      · have key : h3.w ≤ h'.w + (L.CW + bitSizeQ ((f : ℕ) : ℚ) + bitSizeQ ((e : ℕ) : ℚ)) +
            (L.CW + bitSizeQ (((owner ⟨f, hfn⟩ : ℕ)) : ℚ)) + 4 * (L.CW + 2 * M + 100) := by
          have := hw3; simp only [MnF_bumpW, MnF_tC, hf', hE'] at this; rw [har, hown ⟨f, hfn⟩] at this
          exact this
        show h3.w + (20 + bitSizeQ (f : ℚ) + 2 + bitSizeQ ((f : ℚ) + 1)) ≤
          h.w + 21 + (f + 1) * (20 * (L.CW + M + 100))
        rw [add_mul, one_mul]
        have he : (e : ℕ) < n := e.2
        linarith
  · intro h' hI hi hb h1'
    obtain ⟨hsc, har, hout, holen, hinv, hw⟩ := hI
    have be : bitSizeQ ((e : ℕ) : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le e; omega
    refine ⟨?_, fun x h1 h2 h3 h4 => by simp [MnF_bumpW, hsc x h1 h2 h3 h4], har, hout, holen, ?_⟩
    · rcases hinv with ⟨_, hvd, _⟩ | ⟨_, hvd, hle⟩
      · simpa [MnF_bumpW] using hvd
      · have : (leader owner e : ℕ) = e := le_antisymm (MnF_leader_le owner e) hle
        simp [MnF_bumpW, hvd, this]
    · show h'.w + (L.CW + bitSizeQ (h'.sc rF) + bitSizeQ (h'.sc rE)) ≤ _
      rw [hi, hb, add_mul, one_mul]
      have he : (e : ℕ) < n := e.2
      linarith

theorem MnF_S1_ldr (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (M : ℕ)
    (hLN : n + 8 ≤ L.N) (hbo : ∀ e : Fin n, bitSizeQ (((owner e : ℕ)) : ℚ) ≤ M) (hnM : n ≤ M)
    (h : HS) (h1 : h.sc rONE = 1) (h0 : h.sc rZERO = 0) (hn : h.sc rN = n) (hown : OwnArr h owner) :
    MnF_Sp L O (forUp rE rN (seqs [.ld rT1 aOWN rE, .add rVD rE rZERO, .const rFL 0,
        forUp rF rE (seqs [.ld rT2 aOWN rF,
          ifEq rT2 rT1 (.ite rFL rONE (seqs [.add rVD rF rZERO, .const rFL 1]) .skip) .skip]),
        .st aLD rE rVD])) h
      (fun h' => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → x ≠ rVD → x ≠ rFL → x ≠ rF → h'.sc x = h.sc x) ∧
        (∀ o, o ≠ aLD → h'.ar o = h.ar o) ∧ (∀ e : Fin n, h'.ar aLD e = ((leader owner e : ℕ) : ℚ)) ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧
        h'.w ≤ h.w + (n + 1) * ((n + 2) * (20 * (L.CW + M + 100)))) := by
  apply MnF_Sp.forUp n (by decide) (by decide) (by decide) (by decide) hn h1
    (fun j h' => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → x ≠ rVD → x ≠ rFL → x ≠ rF → h'.sc x = h.sc x) ∧
        (∀ o, o ≠ aLD → h'.ar o = h.ar o) ∧
        (∀ e : Fin n, (e : ℕ) < j → h'.ar aLD e = ((leader owner e : ℕ) : ℚ)) ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧
        h'.w ≤ h.w + 21 + j * ((n + 2) * (20 * (L.CW + M + 100))))
  · refine ⟨fun x hx _ _ _ _ _ => by simp [upd, hx], fun o _ => rfl, fun e he => absurd he (by omega),
      rfl, rfl, by simp [MnF_bQ_zero]⟩
  · intro j hj h' hI hj' hN' h1'
    obtain ⟨hsc, har, hld, hout, holen, hw⟩ := hI
    set e : Fin n := ⟨j, hj⟩ with he
    have h0' : h'.sc rZERO = 0 := by rw [hsc _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0]
    have hown' : OwnArr h' owner := fun e => by rw [har _ (by decide)]; exact hown e
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := MnF_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    have bo := hbo e
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [MnF_bumpW, hj']) (by omega)
    apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
    apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
    apply MnF_Sp.seq
    refine (MnF_S1_inner L O owner M hLN hbo hnM e _ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono ?_
    · simp [upd, MnF_bumpW, h1']
    · simp [upd, MnF_bumpW, h0']
    · simp [upd, MnF_bumpW, hj', he]
    · simp [upd, MnF_bumpW]; exact hown' e
    · simp [upd, MnF_bumpW]
    · simp [upd, MnF_bumpW, hj', h0', he]
    · intro x; simp [MnF_bumpW, hown' x]
    · intro h4 ⟨hvd4, hsc4, har4, hout4, holen4, hw4⟩
      have hE4 : h4.sc rE = (j : ℚ) := by
        rw [hsc4 _ (by decide) (by decide) (by decide) (by decide)]; simp [upd, MnF_bumpW, hj']
      apply MnF_Sp.st j (by decide) (by decide) (by decide) hE4 (by omega)
      have hlb : bitSizeQ (((leader owner e : ℕ)) : ℚ) ≤ M + 1 := by
        have := MnF_bQ_nat_le (leader owner e : ℕ); have := (leader owner e).2; omega
      refine ⟨by simp [hE4], by change h4.sc rN = (n : ℚ); rw [hsc4 _ (by decide) (by decide) (by decide) (by decide)]; simp [upd, MnF_bumpW, hN'],
        by change h4.sc rONE = 1; rw [hsc4 _ (by decide) (by decide) (by decide) (by decide)]; simp [upd, MnF_bumpW, h1'], ?_⟩
      refine ⟨fun x hx1 hx2 hx3 hx4 hx5 hx6 => ?_, fun o ho => ?_, fun e' he' => ?_, ?_, ?_, ?_⟩
      · simp only [upd, hx1, if_false]
        rw [hsc4 x hx6 hx3 hx4 hx5]; simp [upd, MnF_bumpW, hx1, hx2, hx4, hx5, hsc x hx1 hx2 hx3 hx4 hx5 hx6]
      · funext i; simp only [upd2, ho, false_and, if_false]; rw [har4]; simp [MnF_bumpW, har o ho]
      · simp only [upd2]
        by_cases hej : (e' : ℕ) = j
        · simp only [hej, and_self, if_true, hvd4]
          congr 3; exact Fin.ext hej.symm
        · simp only [hej, and_false, if_false]; rw [har4]; simp only [MnF_bumpW]
          exact hld e' (by omega)
      · simp [hout4, MnF_bumpW, hout]
      · simp [holen4, MnF_bumpW, holen]
      · show h4.w + (L.CW + bitSizeQ (h4.sc rVD)) + (20 + bitSizeQ (j : ℚ) + 2 + bitSizeQ ((j : ℚ) + 1)) ≤
          h.w + 21 + (j + 1) * ((n + 2) * (20 * (L.CW + M + 100)))
        rw [hvd4]
        have key : h4.w ≤ h'.w + (L.CW + bitSizeQ (j : ℚ) + bitSizeQ (n : ℚ)) +
            (L.CW + bitSizeQ (((owner e : ℕ)) : ℚ)) + (20 + bitSizeQ (j : ℚ) + bitSizeQ (0 : ℚ) +
              bitSizeQ ((j : ℚ) + 0)) + (20 + bitSizeQ (0 : ℚ)) + (j + 1) * (20 * (L.CW + M + 100)) := by
          have := hw4; simp only [MnF_bumpW, MnF_tC, hj', hN', upd, h0'] at this
          simp only [show (rVD : ℕ) ≠ rT1 by decide, show (rE : ℕ) ≠ rT1 by decide,
            show (rZERO : ℕ) ≠ rT1 by decide, if_false, hj', h0'] at this
          rw [har _ (by decide), hown e] at this
          simpa using this
        rw [MnF_bQ_zero, add_zero] at key
        have : (j + 1) * (20 * (L.CW + M + 100)) ≤ n * (20 * (L.CW + M + 100)) :=
          Nat.mul_le_mul_right _ hj
        rw [add_mul, one_mul, add_mul (n : ℕ) 2]
        nlinarith
  · intro h' hI hi hb h1'
    obtain ⟨hsc, har, hld, hout, holen, hw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    refine ⟨fun x h1 h2 h3 h4 h5 h6 => by simp [MnF_bumpW, hsc x h1 h2 h3 h4 h5 h6], har,
      fun e => hld e e.2, hout, holen, ?_⟩
    show h'.w + (L.CW + bitSizeQ (h'.sc rE) + bitSizeQ (h'.sc rN)) ≤ _
    rw [hi, hb, add_mul, one_mul]
    nlinarith

theorem MnF_X3 (X : ℕ) (hX : 1000 ≤ X) (c : ℕ) (hc : c ≤ 1000000) : c * X ^ 3 ≤ X ^ 5 := by
  have : 1000000 ≤ X ^ 2 := by nlinarith
  calc c * X ^ 3 ≤ X ^ 2 * X ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = X ^ 5 := by ring

theorem MnF_polyS1 (M n CW : ℕ) (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000) :
    7 * (CW + 4 * M + 100) + (n + 1) * (10 * (CW + M + 100)) +
      (n + 1) * ((n + 2) * (20 * (CW + M + 100))) + 21 + (20 + (M + 1) + 1 + (M + 1)) ≤
      (M + 1000) ^ 5 := by
  obtain ⟨X, hX⟩ : ∃ X, X = M + 1000 := ⟨_, rfl⟩
  rw [← hX]
  have hX1 : 1000 ≤ X := by omega
  have hC : CW + M + 100 ≤ 101 * X := by omega
  have h1 : n + 1 ≤ X := by omega
  have h2 : n + 2 ≤ X := by omega
  have t1 : (n + 1) * ((n + 2) * (20 * (CW + M + 100))) ≤ X * (X * (20 * (101 * X))) := by
    gcongr
  have t2 : (n + 1) * (10 * (CW + M + 100)) ≤ X * (10 * (101 * X)) := by gcongr
  have e1 : X * (X * (20 * (101 * X))) = 2020 * X ^ 3 := by ring
  have e2 : X * (10 * (101 * X)) = 1010 * X ^ 2 := by ring
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX3 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have := MnF_X3 X hX1 4000 (by norm_num)
  nlinarith

theorem S1_spec (L : Lay) (O : Oracle) {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (σ : ℕ)
    (B : ℚ) (w0 : ℕ) (hLN : L.N = n + k + 8) (M : ℕ) (hnM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hBb : bitSizeQ B ≤ M) (hkb : bitSizeQ (k : ℚ) ≤ M) (hσb : bitSizeQ (σ : ℚ) ≤ M) :
    ∃ h', Runs L O S1 (initHS (mechInput owner σ B) n w0) h' ∧ Ctx L n h' ∧
      h'.sc rK = (k : ℚ) ∧ h'.sc rB = B ∧ OwnArr h' owner ∧
      (∀ e : Fin n, h'.ar aLD e = ((leader owner e : ℕ) : ℚ)) ∧
      h'.sc 29 = 0 ∧ h'.sc 30 = (n : ℚ) ∧
      h'.out = (fun _ => 0) ∧ h'.olen = 0 ∧ h'.w ≤ w0 + (M + 1000) ^ 5 := by
  have hLN' : n + 8 ≤ L.N := by omega
  have hbo : ∀ e : Fin n, bitSizeQ (((owner e : ℕ)) : ℚ) ≤ M := by
    intro e; rw [MnF_bQ_nat]; rw [MnF_bQ_nat] at hkb
    have := Nat.size_le_size (owner e).2.le; omega
  have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
  have b3n : bitSizeQ ((3 : ℚ) + n) ≤ M + 4 := by
    have := MnF_bQc ((3 : ℚ) + n) (3 + n) (by push_cast; ring); omega
  have b3 : bitSizeQ (3 : ℚ) ≤ 4 := by simpa using MnF_bQ_nat_le 3
  have hA0 : (initHS (mechInput owner σ B) n w0).ar aIN 0 = n := by
    simp [initHS, mechInput, headerInput]
  have hA1 : (initHS (mechInput owner σ B) n w0).ar aIN 1 = k := by
    simp [initHS, mechInput, headerInput]
  have hAB : (initHS (mechInput owner σ B) n w0).ar aIN (n + 3) = B := by
    simp [initHS, mechInput, headerInput]
  have hAo : ∀ e : Fin n, (initHS (mechInput owner σ B) n w0).ar aIN (3 + e) = ((owner e : ℕ) : ℚ) := by
    intro e
    have : 3 + (e : ℕ) < n + 4 := by omega
    simp only [initHS, aIN, true_and, this, if_true]
    rw [show 3 + (e:ℕ) = (e:ℕ) + 1 + 1 + 1 by omega]
    simp [mechInput, headerInput, List.getD_eq_getElem?_getD]
  have hout0 : (initHS (mechInput owner σ B) n w0).out = fun _ => 0 := rfl
  have holen0 : (initHS (mechInput owner σ B) n w0).olen = 0 := rfl
  have hw0 : (initHS (mechInput owner σ B) n w0).w = w0 := rfl
  generalize initHS (mechInput owner σ B) n w0 = h0 at hA0 hA1 hAB hAo hout0 holen0 hw0 ⊢
  suffices H : MnF_Sp L O S1 h0 (fun h' => Ctx L n h' ∧
      h'.sc rK = (k : ℚ) ∧ h'.sc rB = B ∧ OwnArr h' owner ∧
      (∀ e : Fin n, h'.ar aLD e = ((leader owner e : ℕ) : ℚ)) ∧
      h'.sc 29 = 0 ∧ h'.sc 30 = (n : ℚ) ∧
      h'.out = (fun _ => 0) ∧ h'.olen = 0 ∧ h'.w ≤ w0 + (M + 1000) ^ 5) by
    obtain ⟨h', r, q⟩ := H; exact ⟨h', r, q⟩
  unfold S1; simp only [seqs]
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.ld 0 (by decide) (by decide) (by decide) (by simp [upd]) (by omega)
  apply MnF_Sp.seq; apply MnF_Sp.ld 1 (by decide) (by decide) (by decide) (by simp [upd]) (by omega)
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.ld (n + 3) (by decide) (by decide) (by decide)
    (by simp [upd, hA0]; ring) (by omega)
  refine MnF_Sp.pre (fun h => h.sc rONE = 1 ∧ h.sc rZERO = 0 ∧ h.sc rN = n ∧ h.sc rK = k ∧
      h.sc rB = B ∧ (∀ e : Fin n, h.ar aIN (3 + e) = ((owner e : ℕ) : ℚ)) ∧
      h.out = (fun _ => 0) ∧ h.olen = 0 ∧ h.w ≤ w0 + 7 * (L.CW + 4 * M + 100)) ?_ ?_
  · refine ⟨by simp [upd], by simp [upd], by simp [upd, hA0], by simp [upd, hA1],
      by simp [upd, hA0, hAB, add_comm], hAo, hout0, holen0, ?_⟩
    simp only [upd, hw0, hA0, hA1, MnF_bQ_one, MnF_bQ_zero]
    simp only [show (rN : ℕ) ≠ rZERO by decide, show (rK : ℕ) ≠ rONE by decide,
      show (rT1 : ℕ) ≠ rN by decide, if_true, if_false, hA0, hA1]
    simp only [show (rN : ℕ) ≠ rT1 by decide, show (rN : ℕ) ≠ rK by decide, if_false, hAB]
    omega
  intro h1 ⟨p1, p0, pn, pk, pB, pin, pout, polen, pw⟩
  apply MnF_Sp.seq
  refine (MnF_S1_own L O owner M hLN' hbo hnM h1 p1 pn pin).mono ?_
  intro h2 ⟨q_sc, q_ar, q_own, q_out, q_olen, q_w⟩
  apply MnF_Sp.seq
  refine (MnF_S1_ldr L O owner M hLN' hbo hnM h2 (by rw [q_sc _ (by decide) (by decide) (by decide), p1])
    (by rw [q_sc _ (by decide) (by decide) (by decide), p0])
    (by rw [q_sc _ (by decide) (by decide) (by decide), pn]) q_own).mono ?_
  intro h3 ⟨r_sc, r_ar, r_ld, r_out, r_olen, r_w⟩
  have hs3 : ∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → x ≠ rVD → x ≠ rFL → x ≠ rF → h3.sc x = h1.sc x := by
    intro x a b c d e f; rw [r_sc x a b c d e f, q_sc x a b c]
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.add (by decide) (by decide) (by decide)
  have e3 : h3.sc rN = n := by rw [hs3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), pn]
  have e30 : h3.sc rZERO = 0 := by rw [hs3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), p0]
  refine ⟨⟨by simp [upd, e3], by simp [upd, hs3 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), p1],
      by simp [upd, e30], hLN'⟩, ?_, ?_, ?_, ?_, by simp [upd], by simp [upd, e3, e30], ?_, ?_, ?_⟩
  · simp [upd, hs3 rK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), pk]
  · simp [upd, hs3 rB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), pB]
  · intro e; simp only []; rw [r_ar _ (by decide)]; exact q_own e
  · intro e; exact r_ld e
  · simp [r_out, q_out, pout]
  · simp [r_olen, q_olen, polen]
  · show h3.w + (20 + bitSizeQ 0) + (20 + bitSizeQ (upd h3.sc 29 0 rN) + bitSizeQ (upd h3.sc 29 0 rZERO) +
      bitSizeQ (upd h3.sc 29 0 rN + upd h3.sc 29 0 rZERO)) ≤ w0 + (M + 1000) ^ 5
    simp only [upd, show (rN : ℕ) ≠ 29 by decide, show (rZERO : ℕ) ≠ 29 by decide, if_false, e3, e30,
      add_zero, MnF_bQ_zero]
    have := MnF_polyS1 M n L.CW hnM hCW
    omega

theorem MnF_Sp.ofEx {L : Lay} {O : Oracle} {S h} {Q : HS → Prop} (H : ∃ h', Runs L O S h h' ∧ Q h') :
    MnF_Sp L O S h Q := H

theorem MnF_leader_congr {n k : ℕ} (owner : Fin n → Fin k) (x e : Fin n) (h : owner x = owner e) :
    leader owner x = leader owner e := by
  unfold leader
  congr 1
  · ext f; simp [h]

theorem MnF_split_leader {n k : ℕ} (owner : Fin n → Fin k) (r : Fin n → Bool) (e : Fin n) :
    splitOf owner r (owner e) = r (leader owner e) := by
  unfold splitOf
  have hx : ∃ x, owner x = owner e := ⟨e, rfl⟩
  rw [dif_pos hx, MnF_leader_congr owner _ e hx.choose_spec]

theorem MnF_lpStar_nonneg {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (hv : IsValuation v) (B : ℝ) (hB : 0 ≤ B) (c : Profile n k) (A : Finset (Fin n)) :
    0 ≤ lpStar owner v B c A := by
  unfold lpStar
  apply le_csSup
  · refine ⟨∑ S, v S, ?_⟩
    rintro _ ⟨x, ⟨hx0, _, _, hx1⟩, rfl⟩
    apply Finset.sum_le_sum
    intro S _
    have : x S ≤ 1 := le_trans (Finset.single_le_sum (fun T _ => hx0 T) (Finset.mem_univ S)) hx1
    have := hv.2 S
    nlinarith [hx0 S]
  · refine ⟨fun _ => 0, ⟨fun _ => le_refl _, fun _ _ => rfl, by simp [hB], by simp⟩, by simp⟩

section Bits
variable {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
  (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i)) (σ : ℕ) (hrat : IsRatInstance σ v c)
  (O : Oracle) (hO : IsInstanceOracle owner v c O) (B : ℚ) (hB : 0 < B) (M : ℕ) (hnM : n ≤ M)
  (hσM : σ ≤ M) (hBb : bitSizeQ B ≤ M)
include hv hc hrat hO hB hnM hσM hBb

theorem MnF_V1_bits (ω : Split k) :
    0 ≤ V1r O owner B ω ∧ bitSizeQ (V1r O owner B ω) ≤ (M + 1000) ^ 3 := by
  constructor
  · have := solveL_BF owner v hv c hc σ hrat O hO (U1 owner ω) B hB
    have h2 := MnF_lpStar_nonneg owner v hv (B : ℝ) (by exact_mod_cast hB.le) c (U1 owner ω)
    unfold V1r; exact_mod_cast (this ▸ h2)
  · obtain ⟨_, _, _, d, R, _, _, _, _, hval, _⟩ := solve_bounds owner v hv c hc σ hrat O hO
      (U1 owner ω) false B 0 hB (by simp) (fun _ => rfl) M hnM hσM (by simpa using hBb)
      (by rw [MnF_bQ_zero]; have : 1 ≤ (M + 1000) ^ 3 := Nat.one_le_pow _ _ (by omega); omega)
    unfold V1r; simpa using hval

theorem MnF_CD_hyps (ω : Split k) (hV : 0 < V1r O owner B ω) :
    0 < valr O owner B ω ∧ 0 < kapr O owner B ω ∧
    bitSizeQ (valr O owner B ω) ≤ 2 * (M + 1000) ^ 3 ∧
    bitSizeQ (kapr O owner B ω) ≤ 2 * (M + 1000) ^ 3 := by
  obtain ⟨_, hb⟩ := MnF_V1_bits owner v hv c hc σ hrat O hO B hB M hnM hσM hBb ω
  have hX : 1000000 ≤ (M + 1000) ^ 3 := by
    calc 1000000 ≤ 1000 ^ 3 := by norm_num
      _ ≤ (M + 1000) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  refine ⟨by unfold valr; linarith, by unfold kapr; positivity, ?_, ?_⟩
  · unfold valr; have := MnF_bQ_div (V1r O owner B ω) 2; rw [MnF_bQ_two] at this; omega
  · unfold kapr
    have h1 := MnF_bQ_div (V1r O owner B ω) (2 * B)
    have h2 := MnF_bQ_mul 2 B; rw [MnF_bQ_two] at h2
    have : M + 1000 ≤ (M + 1000) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega

theorem MnF_CD_bits (ω : Split k) (hV : 0 < V1r O owner B ω) (A : Finset (Fin n)) :
    bitSizeQ (solveL O owner true A (valr O owner B ω) (kapr O owner B ω)).val ≤ (M + 1000) ^ 5 ∧
    bitSizeQ (solveL O owner true A (valr O owner B ω) (kapr O owner B ω)).th ≤ (M + 1000) ^ 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := MnF_CD_hyps owner v hv c hc σ hrat O hO B hB M hnM hσM hBb ω hV
  obtain ⟨_, _, _, d, R, _, _, _, _, hval, hth⟩ := solve_bounds owner v hv c hc σ hrat O hO
      A true (valr O owner B ω) (kapr O owner B ω) h1 (fun _ => h2) (fun h => absurd h (by simp))
      M hnM hσM (by simpa using h3) h4
  exact ⟨by simpa using hval, hth⟩

theorem MnF_distr_bits (r : Fin n → Bool) :
    listBits (distr O owner B (splitOf owner r)) ≤ (M + 1000) ^ 6 ∧
    (distr O owner B (splitOf owner r)).length ≤ 2 := by
  unfold distr
  split_ifs with hV
  · obtain ⟨_, hth⟩ := MnF_CD_bits owner v hv c hc σ hrat O hO B hB M hnM hσM hBb _ hV (U2 owner (splitOf owner r))
    have h1 := MnF_bQ_sub 1 (mainr O owner B (splitOf owner r)).th
    rw [MnF_bQ_one] at h1
    unfold mainr at h1 ⊢
    have hX : (M + 1000) ^ 6 = (M + 1000) * (M + 1000) ^ 5 := by ring
    have : 1000 * (M + 1000) ^ 5 ≤ (M + 1000) * (M + 1000) ^ 5 := Nat.mul_le_mul_right _ (by omega)
    simp only [listBits, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    have : 1 ≤ (M + 1000) ^ 5 := Nat.one_le_pow _ _ (by omega)
    refine ⟨?_, by norm_num⟩
    omega
  · simp only [listBits, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, MnF_bQ_one]
    have : M + 1000 ≤ (M + 1000) ^ 6 := Nat.le_self_pow (by norm_num) _
    refine ⟨by omega, by norm_num⟩

end Bits

theorem MnF_Sp.loopUp {L : Lay} {O : Oracle} {i bnd body h0 Q} (N : ℕ) (hi : i < 32) (hb : bnd < 32)
    (I : ℕ → HS → Prop) (hI0 : I 0 h0) (h0i : h0.sc i = 0) (h0b : h0.sc bnd = (N : ℚ))
    (hstep : ∀ j < N, ∀ h, I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      MnF_Sp L O body (MnF_bumpW h (MnF_tC L h i bnd)) (fun h1 => h1.sc i = (j : ℚ) + 1 ∧
        h1.sc bnd = (N : ℚ) ∧ I (j + 1) h1))
    (hQ : ∀ h, I N h → h.sc i = (N : ℚ) → h.sc bnd = (N : ℚ) → Q (MnF_bumpW h (MnF_tC L h i bnd))) :
    MnF_Sp L O (.loop i bnd body) h0 Q := by
  have key : ∀ m j h, j + m = N → I j h → h.sc i = (j : ℚ) → h.sc bnd = (N : ℚ) →
      MnF_Sp L O (.loop i bnd body) h Q := by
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

theorem MnF_U1_mem {n k : ℕ} (owner : Fin n → Fin k) (r : Fin n → Bool) (e : Fin n) :
    e ∈ U1 owner (splitOf owner r) ↔ r (leader owner e) = false := by
  simp [U1, MnF_split_leader]

theorem MnF_U2_mem {n k : ℕ} (owner : Fin n → Fin k) (r : Fin n → Bool) (e : Fin n) :
    e ∈ U2 owner (splitOf owner r) ↔ r (leader owner e) = true := by
  simp [U2, MnF_split_leader]

theorem MnF_b01 (b : Bool) : bitSizeQ (if b then (1 : ℚ) else 0) ≤ 2 := by
  cases b <;> simp [MnF_bQ_one, MnF_bQ_zero]

theorem MnF_S2_L1 (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (r : Fin n → Bool)
    (M : ℕ) (hLN : n + 8 ≤ L.N) (hnM : n ≤ M) (h : HS) (h1 : h.sc rONE = 1) (hn : h.sc rN = n)
    (hLD : ∀ e : Fin n, h.ar aLD e = ((leader owner e : ℕ) : ℚ))
    (hCN : ∀ e : Fin n, h.ar aCN e = if r e then 1 else 0) :
    MnF_Sp L O (forUp rE rN (seqs [.ld rT1 aLD rE, .ld rT2 aCN rT1, .st aOM rE rT2, .sub rT2 rONE rT2,
        .st aSA rE rT2])) h
      (fun h' => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → h'.sc x = h.sc x) ∧
        (∀ o, o ≠ aOM → o ≠ aSA → h'.ar o = h.ar o) ∧
        (∀ e : Fin n, h'.ar aOM e = if r (leader owner e) then 1 else 0) ∧
        SetArr h' aSA (U1 owner (splitOf owner r)) ∧ h'.out = h.out ∧ h'.olen = h.olen ∧
        h'.w ≤ h.w + (n + 1) * (20 * (L.CW + M + 100))) := by
  apply MnF_Sp.forUp n (by decide) (by decide) (by decide) (by decide) hn h1
    (fun j h' => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → h'.sc x = h.sc x) ∧
        (∀ o, o ≠ aOM → o ≠ aSA → h'.ar o = h.ar o) ∧
        (∀ e : Fin n, (e : ℕ) < j → h'.ar aOM e = if r (leader owner e) then 1 else 0) ∧
        (∀ e : Fin n, (e : ℕ) < j → h'.ar aSA e = if e ∈ U1 owner (splitOf owner r) then 1 else 0) ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧ h'.w ≤ h.w + 21 + j * (20 * (L.CW + M + 100)))
  · refine ⟨fun x hx _ _ => by simp [upd, hx], fun o _ _ => rfl, fun e he => absurd he (by omega),
      fun e he => absurd he (by omega), rfl, rfl, by simp [MnF_bQ_zero]⟩
  · intro j hj h' hI hj' hN' h1'
    obtain ⟨hsc, har, hom, hsa, hout, holen, hw⟩ := hI
    set e : Fin n := ⟨j, hj⟩ with he
    have hld' : h'.ar aLD j = ((leader owner e : ℕ) : ℚ) := by
      rw [har _ (by decide) (by decide)]; exact hLD e
    have hcn' : h'.ar aCN (leader owner e : ℕ) = if r (leader owner e) then 1 else 0 := by
      rw [har _ (by decide) (by decide)]; exact hCN _
    have hl : (leader owner e : ℕ) < n := (leader owner e).2
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := MnF_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    have bl : bitSizeQ (((leader owner e : ℕ)) : ℚ) ≤ M + 1 := by
      have := MnF_bQ_nat_le (leader owner e : ℕ); omega
    have bc := MnF_b01 (r (leader owner e))
    have bc' : bitSizeQ (1 - if r (leader owner e) then (1 : ℚ) else 0) ≤ 2 := by
      cases r (leader owner e) <;> simp [MnF_bQ_one, MnF_bQ_zero]
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [MnF_bumpW, hj']) (by omega)
    apply MnF_Sp.seq; apply MnF_Sp.ld (leader owner e : ℕ) (by decide) (by decide) (by decide)
      (by simp [upd, MnF_bumpW, hld']) (by omega)
    apply MnF_Sp.seq; apply MnF_Sp.st j (by decide) (by decide) (by decide) (by simp [upd, MnF_bumpW, hj']) (by omega)
    apply MnF_Sp.seq; apply MnF_Sp.sub (by decide) (by decide) (by decide)
    apply MnF_Sp.st j (by decide) (by decide) (by decide) (by simp [upd, MnF_bumpW, hj']) (by omega)
    refine ⟨by simp [upd, MnF_bumpW, hj'], by simp [upd, MnF_bumpW, hN'], by simp [upd, MnF_bumpW, h1'], ?_⟩
    refine ⟨fun x hx hx1 hx2 => by simp [upd, MnF_bumpW, hx, hx1, hx2, hsc x hx hx1 hx2],
      fun o ho1 ho2 => by funext i; simp [upd2, MnF_bumpW, ho1, ho2, har o ho1 ho2], fun e' he' => ?_,
      fun e' he' => ?_, by simp [MnF_bumpW, hout], by simp [MnF_bumpW, holen], ?_⟩
    · by_cases hej : (e' : ℕ) = j
      · have : e' = e := Fin.ext hej
        subst this
        simp [upd2, MnF_bumpW, upd, hcn', hej]
      · simp only [upd2, MnF_bumpW, hej, and_false, if_false, show (aOM : ℕ) ≠ aSA by decide]
        exact hom e' (by omega)
    · by_cases hej : (e' : ℕ) = j
      · have : e' = e := Fin.ext hej
        subst this
        cases hr : r (leader owner e) <;> simp [upd2, MnF_bumpW, upd, hcn', hld', h1', MnF_U1_mem, hr, hej]
      · simp only [upd2, MnF_bumpW, hej, and_false, if_false]
        exact hsa e' (by omega)
    · simp only [MnF_bumpW, upd, MnF_tC, hj', hN', hld', hcn', h1', if_true, if_false,
        show (rT2 : ℕ) ≠ rT1 by decide, show (rT1 : ℕ) ≠ rT2 by decide, show (rONE : ℕ) ≠ rT2 by decide,
        show (rONE : ℕ) ≠ rT1 by decide, MnF_bQ_one]
      rw [add_mul, one_mul]
      linarith
  · intro h' hI hi hb h1'
    obtain ⟨hsc, har, hom, hsa, hout, holen, hw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    refine ⟨fun x h1 h2 h3 => by simp [MnF_bumpW, hsc x h1 h2 h3], har, fun e => hom e e.2,
      fun e => hsa e e.2, hout, holen, ?_⟩
    show h'.w + (L.CW + bitSizeQ (h'.sc rE) + bitSizeQ (h'.sc rN)) ≤ _
    rw [hi, hb, add_mul, one_mul]
    linarith

theorem MnF_S2_L2 (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (r : Fin n → Bool)
    (M : ℕ) (hLN : n + 8 ≤ L.N) (hnM : n ≤ M) (h : HS) (h1 : h.sc rONE = 1) (hn : h.sc rN = n)
    (hOM : ∀ e : Fin n, h.ar aOM e = if r (leader owner e) then 1 else 0) :
    MnF_Sp L O (forUp rE rN (seqs [.ld rT1 aOM rE, .st aSA rE rT1])) h
      (fun h' => (∀ x, x ≠ rE → x ≠ rT1 → h'.sc x = h.sc x) ∧
        (∀ o, o ≠ aSA → h'.ar o = h.ar o) ∧
        SetArr h' aSA (U2 owner (splitOf owner r)) ∧ h'.out = h.out ∧ h'.olen = h.olen ∧
        h'.w ≤ h.w + (n + 1) * (20 * (L.CW + M + 100))) := by
  apply MnF_Sp.forUp n (by decide) (by decide) (by decide) (by decide) hn h1
    (fun j h' => (∀ x, x ≠ rE → x ≠ rT1 → h'.sc x = h.sc x) ∧
        (∀ o, o ≠ aSA → h'.ar o = h.ar o) ∧
        (∀ e : Fin n, (e : ℕ) < j → h'.ar aSA e = if e ∈ U2 owner (splitOf owner r) then 1 else 0) ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧ h'.w ≤ h.w + 21 + j * (20 * (L.CW + M + 100)))
  · refine ⟨fun x hx _ => by simp [upd, hx], fun o _ => rfl, fun e he => absurd he (by omega),
      rfl, rfl, by simp [MnF_bQ_zero]⟩
  · intro j hj h' hI hj' hN' h1'
    obtain ⟨hsc, har, hsa, hout, holen, hw⟩ := hI
    set e : Fin n := ⟨j, hj⟩ with he
    have hom' : h'.ar aOM j = if r (leader owner e) then 1 else 0 := by
      rw [har _ (by decide)]; exact hOM e
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := MnF_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    have bc := MnF_b01 (r (leader owner e))
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [MnF_bumpW, hj']) (by omega)
    apply MnF_Sp.st j (by decide) (by decide) (by decide) (by simp [upd, MnF_bumpW, hj']) (by omega)
    refine ⟨by simp [upd, MnF_bumpW, hj'], by simp [upd, MnF_bumpW, hN'], by simp [upd, MnF_bumpW, h1'], ?_⟩
    refine ⟨fun x hx hx1 => by simp [upd, MnF_bumpW, hx, hx1, hsc x hx hx1],
      fun o ho => by funext i; simp [upd2, MnF_bumpW, ho, har o ho], fun e' he' => ?_,
      by simp [MnF_bumpW, hout], by simp [MnF_bumpW, holen], ?_⟩
    · by_cases hej : (e' : ℕ) = j
      · have : e' = e := Fin.ext hej
        subst this
        cases hr : r (leader owner e) <;> simp [upd2, MnF_bumpW, upd, hom', MnF_U2_mem, hr, hej]
      · simp only [upd2, MnF_bumpW, hej, and_false, if_false]
        exact hsa e' (by omega)
    · simp only [MnF_bumpW, upd, MnF_tC, hj', hN', hom', if_true, if_false, MnF_bQ_one]
      rw [add_mul, one_mul]
      linarith
  · intro h' hI hi hb h1'
    obtain ⟨hsc, har, hsa, hout, holen, hw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    refine ⟨fun x h1 h2 => by simp [MnF_bumpW, hsc x h1 h2], har, fun e => hsa e e.2, hout, holen, ?_⟩
    show h'.w + (L.CW + bitSizeQ (h'.sc rE) + bitSizeQ (h'.sc rN)) ≤ _
    rw [hi, hb, add_mul, one_mul]
    linarith

theorem MnF_S2_L4 (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (r : Fin n → Bool)
    (M : ℕ) (hLN : n + 8 ≤ L.N) (hnM : n ≤ M) (hbo : ∀ e : Fin n, bitSizeQ (((owner e : ℕ)) : ℚ) ≤ M + L.CW)
    (i : Fin k) (hbi : bitSizeQ (((i : ℕ)) : ℚ) ≤ M + L.CW)
    (h : HS) (h1 : h.sc rONE = 1) (hn : h.sc rN = n) (hMT : h.sc rMT = ((i : ℕ) : ℚ))
    (hOM : ∀ e : Fin n, h.ar aOM e = if r (leader owner e) then 1 else 0) (hown : OwnArr h owner) :
    MnF_Sp L O (forUp rE rN (seqs [.ld rT1 aOM rE, .ld rT2 aOWN rE, ifEq rT2 rMT (.const rT1 0) .skip,
        .st aSA rE rT1])) h
      (fun h' => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → h'.sc x = h.sc x) ∧
        (∀ o, o ≠ aSA → h'.ar o = h.ar o) ∧
        SetArr h' aSA (U2 owner (splitOf owner r) \ G owner i) ∧ h'.out = h.out ∧ h'.olen = h.olen ∧
        h'.w ≤ h.w + (n + 1) * (20 * (L.CW + M + 100))) := by
  apply MnF_Sp.forUp n (by decide) (by decide) (by decide) (by decide) hn h1
    (fun j h' => (∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → h'.sc x = h.sc x) ∧
        (∀ o, o ≠ aSA → h'.ar o = h.ar o) ∧
        (∀ e : Fin n, (e : ℕ) < j →
          h'.ar aSA e = if e ∈ U2 owner (splitOf owner r) \ G owner i then 1 else 0) ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧ h'.w ≤ h.w + 21 + j * (20 * (L.CW + M + 100)))
  · refine ⟨fun x hx _ _ => by simp [upd, hx], fun o _ => rfl, fun e he => absurd he (by omega),
      rfl, rfl, by simp [MnF_bQ_zero]⟩
  · intro j hj h' hI hj' hN' h1'
    obtain ⟨hsc, har, hsa, hout, holen, hw⟩ := hI
    set e : Fin n := ⟨j, hj⟩ with he
    have hom' : h'.ar aOM j = if r (leader owner e) then 1 else 0 := by
      rw [har _ (by decide)]; exact hOM e
    have how' : h'.ar aOWN j = ((owner e : ℕ) : ℚ) := by
      rw [har _ (by decide)]; exact hown e
    have hmt' : h'.sc rMT = ((i : ℕ) : ℚ) := by
      rw [hsc _ (by decide) (by decide) (by decide)]; exact hMT
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := MnF_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    have bc := MnF_b01 (r (leader owner e))
    have bo := hbo e
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [MnF_bumpW, hj']) (by omega)
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [upd, MnF_bumpW, hj']) (by omega)
    apply MnF_Sp.seq
    by_cases hoi : owner e = i
    · apply MnF_Sp.ifEq_eq (by decide) (by decide) (by simp [upd, MnF_bumpW, how', hmt', hoi])
      apply MnF_Sp.const (by decide)
      apply MnF_Sp.st j (by decide) (by decide) (by decide) (by simp [upd, MnF_bumpW, hj']) (by omega)
      refine ⟨by simp [upd, MnF_bumpW, hj'], by simp [upd, MnF_bumpW, hN'], by simp [upd, MnF_bumpW, h1'], ?_⟩
      refine ⟨fun x hx hx1 hx2 => by simp [upd, MnF_bumpW, hx, hx1, hx2, hsc x hx hx1 hx2],
        fun o ho => by funext i; simp [upd2, MnF_bumpW, ho, har o ho], fun e' he' => ?_,
        by simp [MnF_bumpW, hout], by simp [MnF_bumpW, holen], ?_⟩
      · by_cases hej : (e' : ℕ) = j
        · have : e' = e := Fin.ext hej
          subst this
          simp [upd2, MnF_bumpW, upd, hej, G, hoi]
        · simp only [upd2, MnF_bumpW, hej, and_false, if_false]
          exact hsa e' (by omega)
      · simp only [MnF_bumpW, upd, MnF_tC, hj', hN', hom', how', hmt', if_true, if_false, MnF_bQ_one,
          MnF_bQ_zero, show (rT2 : ℕ) ≠ rT1 by decide, show (rMT : ℕ) ≠ rT1 by decide,
          show (rMT : ℕ) ≠ rT2 by decide]
        rw [add_mul, one_mul]
        linarith
    · have hne : ((owner e : ℕ) : ℚ) ≠ ((i : ℕ) : ℚ) := by
        intro hh; apply hoi; exact Fin.ext (by exact_mod_cast hh)
      apply MnF_Sp.ifEq_ne (by decide) (by decide) (by simp [upd, MnF_bumpW, how', hmt', hne])
      intro d hd
      apply MnF_Sp.skip
      apply MnF_Sp.st j (by decide) (by decide) (by decide) (by simp [upd, MnF_bumpW, hj']) (by omega)
      refine ⟨by simp [upd, MnF_bumpW, hj'], by simp [upd, MnF_bumpW, hN'], by simp [upd, MnF_bumpW, h1'], ?_⟩
      refine ⟨fun x hx hx1 hx2 => by simp [upd, MnF_bumpW, hx, hx1, hx2, hsc x hx hx1 hx2],
        fun o ho => by funext i; simp [upd2, MnF_bumpW, ho, har o ho], fun e' he' => ?_,
        by simp [MnF_bumpW, hout], by simp [MnF_bumpW, holen], ?_⟩
      · by_cases hej : (e' : ℕ) = j
        · have : e' = e := Fin.ext hej
          subst this
          cases hr : r (leader owner e) <;> simp [upd2, MnF_bumpW, upd, hej, G, hoi, hom', MnF_U2_mem, hr]
        · simp only [upd2, MnF_bumpW, hej, and_false, if_false]
          exact hsa e' (by omega)
      · have hd' : d ≤ 2 * (L.CW + bitSizeQ (((owner e : ℕ)) : ℚ) + bitSizeQ (((i : ℕ)) : ℚ)) := by
          simpa [MnF_tC, upd, MnF_bumpW, how', hmt'] using hd
        simp only [MnF_bumpW, upd, MnF_tC, hj', hN', hom', how', hmt', if_true, if_false, MnF_bQ_one,
          MnF_bQ_zero, show (rT2 : ℕ) ≠ rT1 by decide, show (rMT : ℕ) ≠ rT1 by decide,
          show (rMT : ℕ) ≠ rT2 by decide, show (rT1 : ℕ) ≠ rT2 by decide]
        rw [add_mul, one_mul]
        linarith
  · intro h' hI hi hb h1'
    obtain ⟨hsc, har, hsa, hout, holen, hw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    refine ⟨fun x h1 h2 h3 => by simp [MnF_bumpW, hsc x h1 h2 h3], har, fun e => hsa e e.2, hout, holen, ?_⟩
    show h'.w + (L.CW + bitSizeQ (h'.sc rE) + bitSizeQ (h'.sc rN)) ≤ _
    rw [hi, hb, add_mul, one_mul]
    linarith

theorem MnF_polyA (M n CW : ℕ) (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000) :
    (n + 12) * (20 * (CW + M + 100)) + 10 * (CW + 2 * M + 100) ≤ (M + 1000) ^ 5 := by
  obtain ⟨X, hX⟩ : ∃ X, X = M + 1000 := ⟨_, rfl⟩
  rw [← hX]
  have hX1 : 1000 ≤ X := by omega
  have t1 : (n + 12) * (20 * (CW + M + 100)) ≤ X * (20 * (101 * X)) := by
    gcongr <;> omega
  have e1 : X * (20 * (101 * X)) = 2020 * X ^ 2 := by ring
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX3 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have := MnF_X3 X hX1 4000 (by norm_num)
  nlinarith

theorem MnF_S2_L3b (L : Lay) {n k : ℕ} (owner : Fin n → Fin k)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (σ : ℕ) (hrat : IsRatInstance σ v c) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (B : ℚ) (hB : 0 < B) (r : Fin n → Bool)
    (M : ℕ) (hnM : n ≤ M) (hσM : σ ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M)
    (hV : 0 < V1r O owner B (splitOf owner r))
    (hbo : ∀ e : Fin n, bitSizeQ (((owner e : ℕ)) : ℚ) ≤ M + L.CW)
    (j : ℕ) (hj : j < n) (h : HS) (hctx : Ctx L n h) (hown : OwnArr h owner)
    (hOM : ∀ e : Fin n, h.ar aOM e = if r (leader owner e) then 1 else 0)
    (hT1 : h.sc rT1 = ((leader owner ⟨j, hj⟩ : ℕ) : ℚ)) (hME : h.sc rME = (j : ℚ))
    (hMD : h.sc rMD = 1) (hβ : h.sc rBETA = valr O owner B (splitOf owner r))
    (hκ : h.sc rKAP = kapr O owner B (splitOf owner r))
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    MnF_Sp L O (ifEq rT1 rME (seqs [.ld rT2 aOM rME, ifEq rT2 rONE (seqs [.ld rMT aOWN rME,
        forUp rE rN (seqs [.ld rT1 aOM rE, .ld rT2 aOWN rE, ifEq rT2 rMT (.const rT1 0) .skip,
          .st aSA rE rT1]), solve, .st aRR rME rVAL]) .skip]) .skip) h
      (fun h3 => (∀ x, x ∈ [rN, rK, rB, rONE, rZERO, rMD, rBETA, rKAP, rME] → h3.sc x = h.sc x) ∧
        (∀ o, o ∉ [aSA, aRR, aDD, aDLO, aDHI] → h3.ar o = h.ar o) ∧
        (∀ i, i ≠ j → h3.ar aRR i = h.ar aRR i) ∧
        (leader owner ⟨j, hj⟩ = ⟨j, hj⟩ → r ⟨j, hj⟩ = true →
          h3.ar aRR j = Rr O owner B (splitOf owner r) (owner ⟨j, hj⟩)) ∧
        h3.out = h.out ∧ h3.olen = h.olen ∧
        h3.w ≤ h.w + ((M + 1000) ^ 14 + (M + 1000) ^ 5 + (n + 12) * (20 * (L.CW + M + 100)))) := by
  obtain ⟨hn, h1, h0, hLN⟩ := hctx
  set e : Fin n := ⟨j, hj⟩ with he
  have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le j; omega
  have bl : bitSizeQ (((leader owner e : ℕ)) : ℚ) ≤ M + 1 := by
    have := MnF_bQ_nat_le (leader owner e : ℕ); have := (leader owner e).2; omega
  have hX0 : 0 ≤ (M + 1000) ^ 14 := Nat.zero_le _
  by_cases hl : leader owner e = e
  · apply MnF_Sp.ifEq_eq (by decide) (by decide) (by rw [hT1, hME, hl])
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [MnF_bumpW, hME]) (by omega)
    have hom' : h.ar aOM j = if r e then 1 else 0 := by rw [hOM e, hl]
    by_cases hr : r e = true
    · apply MnF_Sp.ifEq_eq (by decide) (by decide) (by simp [upd, MnF_bumpW, hom', hr, h1])
      apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [upd, MnF_bumpW, hME]) (by omega)
      apply MnF_Sp.seq
      refine (MnF_S2_L4 L O owner r M hLN hnM hbo (owner e) (hbo e) _ (by simp [upd, MnF_bumpW, h1])
        (by simp [upd, MnF_bumpW, hn]) (by simp [upd, MnF_bumpW]; exact hown e) (fun e' => by simp [MnF_bumpW, hOM e'])
        (fun e' => by simp [MnF_bumpW, hown e'])).mono ?_
      intro h4 ⟨sc4, ar4, sa4, out4, olen4, w4⟩
      have k4 : ∀ x, x ≠ rE → x ≠ rT1 → x ≠ rT2 → x ≠ rMT → h4.sc x = h.sc x := by
        intro x a b c d; rw [sc4 x a b c]; simp [upd, MnF_bumpW, b, c, d]
      obtain ⟨hA1, hA2, hA3, hA4⟩ := MnF_CD_hyps owner v hv c hc σ hrat O hO B hB M hnM hσM hBb _ hV
      apply MnF_Sp.seq
      obtain ⟨h5, run5, th5, val5, lo5, hi5, ⟨fsc5, far5, fout5, folen5⟩, w5⟩ :=
        solve_spec L owner v hv c hc σ hrat O hO h4
          ⟨by rw [k4 _ (by decide) (by decide) (by decide) (by decide), hn],
           by rw [k4 _ (by decide) (by decide) (by decide) (by decide), h1],
           by rw [k4 _ (by decide) (by decide) (by decide) (by decide), h0], hLN⟩
          (fun e' => by rw [ar4 _ (by decide)]; simp [MnF_bumpW, hown e'])
          (U2 owner (splitOf owner r) \ G owner (owner e)) sa4 true _ _
          (by rw [k4 _ (by decide) (by decide) (by decide) (by decide), hMD]; simp)
          (by rw [k4 _ (by decide) (by decide) (by decide) (by decide), hβ])
          (by rw [k4 _ (by decide) (by decide) (by decide) (by decide), hκ]) hA1 (fun _ => hA2)
          (fun h => absurd h (by simp)) M hnM hσM hCW (by simpa using hA3) hA4 hownb
      refine ⟨h5, run5, ?_⟩
      have hme5 : h5.sc rME = (j : ℚ) := by
        rw [fsc5 _ (by decide), k4 _ (by decide) (by decide) (by decide) (by decide), hME]
      apply MnF_Sp.st j (by decide) (by decide) (by decide) hme5 (by omega)
      have bval := (MnF_CD_bits owner v hv c hc σ hrat O hO B hB M hnM hσM hBb _ hV
        (U2 owner (splitOf owner r) \ G owner (owner e))).1
      refine ⟨fun x hx => ?_, fun o ho => ?_, fun i hi => ?_, fun _ _ => ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        show h5.sc x = h.sc x
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [fsc5 _ (by decide), k4 _ (by decide) (by decide) (by decide) (by decide)]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ho
        obtain ⟨o1, o2, o3, o4, o5⟩ := ho
        funext i; simp only [upd2, o2, false_and, if_false]
        rw [far5 o (by simp [o3, o4, o5]), ar4 o o1]; simp [upd, MnF_bumpW]
      · simp only [upd2, hi, and_false, if_false]
        rw [far5 _ (by decide), ar4 _ (by decide)]; simp [upd, MnF_bumpW]
      · simp only [upd2, and_self, if_true]; rw [val5]; rfl
      · simp [fout5, out4, MnF_bumpW]
      · simp [folen5, olen4, MnF_bumpW]
      · show h5.w + (L.CW + bitSizeQ (h5.sc rVAL)) ≤ _
        rw [val5]
        have w4' : h4.w ≤ h.w + 2 * MnF_tC L h rT1 rME + (L.CW + 2) +
            2 * (L.CW + 2 + 2) + (L.CW + bitSizeQ (h.ar aOWN j)) + (n + 1) * (20 * (L.CW + M + 100)) := by
          have := w4; simp only [MnF_bumpW, MnF_tC, upd, hom', hr, h1] at this
          simp only [if_true, MnF_bQ_one, show (rONE : ℕ) ≠ rT2 by decide, if_false] at this
          simpa [MnF_tC] using this
        have tc : MnF_tC L h rT1 rME ≤ L.CW + 2 * M + 2 := by unfold MnF_tC; rw [hT1, hME]; omega
        rw [hown e] at w4'
        have := hbo e
        have hb5 : bitSizeQ (solveL O owner true (U2 owner (splitOf owner r) \ G owner (owner e))
            (valr O owner B (splitOf owner r)) (kapr O owner B (splitOf owner r))).val ≤
            (M + 1000) ^ 5 := bval
        have ex : (n + 12) * (20 * (L.CW + M + 100)) = (n + 1) * (20 * (L.CW + M + 100)) +
          11 * (20 * (L.CW + M + 100)) := by ring
        rw [ex]
        omega
    · have hr' : r e = false := by simpa using hr
      apply MnF_Sp.ifEq_ne (by decide) (by decide) (by simp [upd, MnF_bumpW, hom', hr', h1])
      intro d hd
      apply MnF_Sp.skip
      refine ⟨fun x hx => ?_, fun o _ => rfl, fun _ _ => rfl, fun _ h => absurd h hr, rfl, rfl, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [upd, MnF_bumpW]
      · have tc : MnF_tC L h rT1 rME ≤ L.CW + 2 * M + 2 := by unfold MnF_tC; rw [hT1, hME]; omega
        have hd' : d ≤ 2 * (L.CW + 1 + 2) := by
          simpa [MnF_tC, upd, MnF_bumpW, hom', hr', h1, MnF_bQ_one, MnF_bQ_zero] using hd
        show h.w + 2 * MnF_tC L h rT1 rME + (L.CW + bitSizeQ (h.ar aOM j)) + d ≤ _
        rw [hom', hr']
        simp only [Bool.false_eq_true, if_false, MnF_bQ_zero]
        have ex : (n + 12) * (20 * (L.CW + M + 100)) = n * (20 * (L.CW + M + 100)) +
          12 * (20 * (L.CW + M + 100)) := by ring
        rw [ex]
        omega
  · have hne : h.sc rT1 ≠ h.sc rME := by
      rw [hT1, hME]; intro hh; apply hl; exact Fin.ext (by exact_mod_cast hh)
    apply MnF_Sp.ifEq_ne (by decide) (by decide) hne
    intro d hd
    apply MnF_Sp.skip
    refine ⟨fun x _ => rfl, fun o _ => rfl, fun _ _ => rfl, fun h => absurd h hl, rfl, rfl, ?_⟩
    have tc : MnF_tC L h rT1 rME ≤ L.CW + 2 * M + 2 := by unfold MnF_tC; rw [hT1, hME]; omega
    show h.w + d ≤ _
    have ex : (n + 12) * (20 * (L.CW + M + 100)) = n * (20 * (L.CW + M + 100)) +
      12 * (20 * (L.CW + M + 100)) := by ring
    rw [ex]
    omega

theorem MnF_S2_L3 (L : Lay) {n k : ℕ} (owner : Fin n → Fin k)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (σ : ℕ) (hrat : IsRatInstance σ v c) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (B : ℚ) (hB : 0 < B) (r : Fin n → Bool)
    (M : ℕ) (hnM : n ≤ M) (hσM : σ ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hBb : bitSizeQ B ≤ M)
    (hV : 0 < V1r O owner B (splitOf owner r))
    (hbo : ∀ e : Fin n, bitSizeQ (((owner e : ℕ)) : ℚ) ≤ M + L.CW)
    (h : HS) (hctx : Ctx L n h) (hown : OwnArr h owner)
    (hOM : ∀ e : Fin n, h.ar aOM e = if r (leader owner e) then 1 else 0)
    (hLD : ∀ e : Fin n, h.ar aLD e = ((leader owner e : ℕ) : ℚ)) (hME : h.sc rME = 0)
    (hMD : h.sc rMD = 1) (hβ : h.sc rBETA = valr O owner B (splitOf owner r))
    (hκ : h.sc rKAP = kapr O owner B (splitOf owner r))
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    MnF_Sp L O (.loop rME rN (seqs [.ld rT1 aLD rME,
        ifEq rT1 rME (seqs [.ld rT2 aOM rME, ifEq rT2 rONE (seqs [.ld rMT aOWN rME,
          forUp rE rN (seqs [.ld rT1 aOM rE, .ld rT2 aOWN rE, ifEq rT2 rMT (.const rT1 0) .skip,
            .st aSA rE rT1]), solve, .st aRR rME rVAL]) .skip]) .skip,
        .add rME rME rONE])) h
      (fun h3 => (∀ x, x ∈ [rN, rK, rB, rONE, rZERO, rMD, rBETA, rKAP] → h3.sc x = h.sc x) ∧
        (∀ o, o ∉ [aSA, aRR, aDD, aDLO, aDHI] → h3.ar o = h.ar o) ∧
        (∀ e : Fin n, leader owner e = e → r e = true →
          h3.ar aRR e = Rr O owner B (splitOf owner r) (owner e)) ∧
        h3.out = h.out ∧ h3.olen = h.olen ∧
        h3.w ≤ h.w + (n + 1) * ((M + 1000) ^ 14 + 2 * (M + 1000) ^ 5)) := by
  obtain ⟨hn, h1, h0, hLN⟩ := hctx
  have pA := MnF_polyA M n L.CW hnM hCW
  apply MnF_Sp.loopUp n (by decide) (by decide)
    (fun j h' => (∀ x, x ∈ [rN, rK, rB, rONE, rZERO, rMD, rBETA, rKAP] → h'.sc x = h.sc x) ∧
        (∀ o, o ∉ [aSA, aRR, aDD, aDLO, aDHI] → h'.ar o = h.ar o) ∧
        (∀ e : Fin n, (e : ℕ) < j → leader owner e = e → r e = true →
          h'.ar aRR e = Rr O owner B (splitOf owner r) (owner e)) ∧
        h'.out = h.out ∧ h'.olen = h.olen ∧
        h'.w ≤ h.w + j * ((M + 1000) ^ 14 + 2 * (M + 1000) ^ 5))
    ⟨fun x _ => rfl, fun o _ => rfl, fun e he => absurd he (by omega), rfl, rfl, by simp⟩ hME hn
  · intro j hj h' hI hj' hN'
    obtain ⟨hsc, har, hrr, hout, holen, hw⟩ := hI
    have s1 : h'.sc rONE = 1 := by rw [hsc _ (by simp), h1]
    have s0 : h'.sc rZERO = 0 := by rw [hsc _ (by simp), h0]
    have bj : bitSizeQ (j : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le j; omega
    have bj1 : bitSizeQ ((j : ℚ) + 1) ≤ M + 2 := by
      have := MnF_bQc ((j : ℚ) + 1) (j + 1) (by push_cast; ring); omega
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    set e : Fin n := ⟨j, hj⟩ with he
    have bl : bitSizeQ (((leader owner e : ℕ)) : ℚ) ≤ M + 1 := by
      have := MnF_bQ_nat_le (leader owner e : ℕ); have := (leader owner e).2; omega
    have hld' : h'.ar aLD j = ((leader owner e : ℕ) : ℚ) := by rw [har _ (by simp)]; exact hLD e
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.ld j (by decide) (by decide) (by decide) (by simp [MnF_bumpW, hj']) (by omega)
    apply MnF_Sp.seq
    refine (MnF_S2_L3b L owner v hv c hc σ hrat O hO B hB r M hnM hσM hCW hBb hV hbo j hj _
      ⟨by simp [upd, MnF_bumpW, hN'], by simp [upd, MnF_bumpW, s1], by simp [upd, MnF_bumpW, s0], hLN⟩
      (fun e' => by simp [MnF_bumpW]; rw [har _ (by simp)]; exact hown e')
      (fun e' => by simp [MnF_bumpW]; rw [har _ (by simp)]; exact hOM e')
      (by simp [upd, MnF_bumpW, hld', he]) (by simp [upd, MnF_bumpW, hj'])
      (by simp [upd, MnF_bumpW]; rw [hsc _ (by simp), hMD])
      (by simp [upd, MnF_bumpW]; rw [hsc _ (by simp), hβ])
      (by simp [upd, MnF_bumpW]; rw [hsc _ (by simp), hκ]) hownb).mono ?_
    intro h3 ⟨sc3, ar3, rr3, rrj, out3, olen3, w3⟩
    have m3 : h3.sc rME = (j : ℚ) := by rw [sc3 _ (by simp)]; simp [upd, MnF_bumpW, hj']
    have o3 : h3.sc rONE = 1 := by rw [sc3 _ (by simp)]; simp [upd, MnF_bumpW, s1]
    apply MnF_Sp.add (by decide) (by decide) (by decide)
    refine ⟨by simp [upd, m3, o3], by simp [upd]; rw [sc3 _ (by simp)]; simp [upd, MnF_bumpW, hN'], ?_⟩
    refine ⟨fun x hx => ?_, fun o ho => ?_, fun e' he' hl hr => ?_, by simp [out3, MnF_bumpW, hout],
      by simp [olen3, MnF_bumpW, holen], ?_⟩
    · have hx' : x ≠ rME := by rintro rfl; simp at hx
      have hx1 : x ≠ rT1 := by rintro rfl; simp at hx
      have hx9 : x ∈ [rN, rK, rB, rONE, rZERO, rMD, rBETA, rKAP, rME] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h|h|h|h|h|h|h|h <;> simp [h]
      show upd h3.sc rME (h3.sc rME + h3.sc rONE) x = h.sc x
      rw [show ∀ (f : ℕ → ℚ) q, upd f rME q x = f x from fun f q => if_neg hx', sc3 x hx9]
      show upd (MnF_bumpW h' (MnF_tC L h' rME rN)).sc rT1 _ x = h.sc x
      rw [show ∀ (f : ℕ → ℚ) q, upd f rT1 q x = f x from fun f q => if_neg hx1]
      exact hsc x hx
    · show h3.ar o = h.ar o
      rw [ar3 o ho]; simp [MnF_bumpW, har o ho]
    · show h3.ar aRR e' = _
      by_cases hej : (e' : ℕ) = j
      · have : e' = e := Fin.ext hej
        subst this
        rw [hej]; exact rrj hl hr
      · rw [rr3 _ hej]; simp only [MnF_bumpW]; exact hrr e' (by omega) hl hr
    · show h3.w + (20 + bitSizeQ (h3.sc rME) + bitSizeQ (h3.sc rONE) + bitSizeQ (h3.sc rME + h3.sc rONE)) ≤ _
      rw [m3, o3, MnF_bQ_one]
      have w3' : h3.w ≤ h'.w + (L.CW + bitSizeQ (j : ℚ) + bitSizeQ (n : ℚ)) +
          (L.CW + bitSizeQ (((leader owner e : ℕ)) : ℚ)) +
          ((M + 1000) ^ 14 + (M + 1000) ^ 5 + (n + 12) * (20 * (L.CW + M + 100))) := by
        have := w3; simp only [MnF_bumpW, MnF_tC, hj', hN', hld'] at this; exact this
      rw [add_mul, one_mul]
      omega
  · intro h' hI hi hb
    obtain ⟨hsc, har, hrr, hout, holen, hw⟩ := hI
    have bn : bitSizeQ (n : ℚ) ≤ M + 1 := by have := MnF_bQ_nat_le n; omega
    refine ⟨fun x hx => hsc x hx, har, fun e => hrr e e.2, hout, holen, ?_⟩
    show h'.w + (L.CW + bitSizeQ (h'.sc rME) + bitSizeQ (h'.sc rN)) ≤ _
    rw [hi, hb, add_mul, one_mul]
    omega

def MnF_CoreP (L : Lay) {n k : ℕ} (owner : Fin n → Fin k) (B : ℚ) (r : Fin n → Bool) (h : HS) : Prop :=
  Ctx L n h ∧ h.sc rK = (k : ℚ) ∧ h.sc rB = B ∧ OwnArr h owner ∧
  (∀ e : Fin n, h.ar aLD e = ((leader owner e : ℕ) : ℚ)) ∧
  (∀ e : Fin n, h.ar aOM e = if r (leader owner e) then 1 else 0) ∧
  h.out = (fun _ => 0) ∧ h.olen = 0

theorem MnF_CoreP_of {L : Lay} {n k : ℕ} {owner : Fin n → Fin k} {B : ℚ} {r : Fin n → Bool}
    {h h' : HS} (H : MnF_CoreP L owner B r h)
    (hsc : ∀ x, x ∈ [rN, rK, rB, rONE, rZERO] → h'.sc x = h.sc x)
    (har : ∀ o, o ∈ [aOWN, aLD, aOM] → h'.ar o = h.ar o) (hout : h'.out = h.out)
    (holen : h'.olen = h.olen) : MnF_CoreP L owner B r h' := by
  obtain ⟨⟨hn, h1, h0, hN⟩, hk, hb, hown, hld, hom, ho, hol⟩ := H
  refine ⟨⟨by rw [hsc _ (by simp), hn], by rw [hsc _ (by simp), h1], by rw [hsc _ (by simp), h0], hN⟩,
    by rw [hsc _ (by simp), hk], by rw [hsc _ (by simp), hb], fun e => ?_, fun e => ?_, fun e => ?_,
    by rw [hout, ho], by rw [holen, hol]⟩
  · rw [har _ (by simp)]; exact hown e
  · rw [har _ (by simp)]; exact hld e
  · rw [har _ (by simp)]; exact hom e

theorem MnF_hbo_CW (L : Lay) {n k : ℕ} (owner : Fin n → Fin k) (hLN : L.N = n + k + 8) (e : Fin n) :
    bitSizeQ (((owner e : ℕ)) : ℚ) ≤ L.CW := by
  rw [MnF_bQ_nat]
  have h1 : Nat.size (owner e : ℕ) ≤ L.AW := by
    unfold Lay.AW; apply Nat.size_le_size; have := (owner e).2; omega
  unfold Lay.CW; omega

theorem MnF_bk_CW (L : Lay) {n k : ℕ} (hLN : L.N = n + k + 8) :
    bitSizeQ (((n + k : ℕ)) : ℚ) ≤ L.CW ∧ bitSizeQ ((k : ℕ) : ℚ) ≤ L.CW := by
  rw [MnF_bQ_nat, MnF_bQ_nat]
  have h1 : Nat.size (n + k) ≤ L.AW := by unfold Lay.AW; apply Nat.size_le_size; omega
  have h2 : Nat.size k ≤ L.AW := by unfold Lay.AW; apply Nat.size_le_size; omega
  unfold Lay.CW; omega

theorem MnF_polyC (M n CW : ℕ) (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000) :
    4 * (CW + 3 * (M + 1000) ^ 3 + 10 * M + 100) + (n + 1) * (20 * (CW + M + 100)) + 12 * CW +
      20 * (M + 1000) ^ 5 + 4 * (M + 1000) ^ 3 + 400 + (n + 1) * (2 * (M + 1000) ^ 5) ≤
      (M + 1000) ^ 14 := by
  have pA := MnF_polyA M n CW hn hCW
  obtain ⟨X, hX⟩ : ∃ X, X = M + 1000 := ⟨_, rfl⟩
  rw [← hX] at pA ⊢
  have hX1 : 1000 ≤ X := hX ▸ Nat.le_add_left 1000 M
  have h35 : X ^ 3 ≤ X ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have t1 : (n + 1) * (2 * X ^ 5) ≤ X * (2 * X ^ 5) := Nat.mul_le_mul_right _ (by omega)
  have e1 : X * (2 * X ^ 5) = 2 * X ^ 6 := by ring
  have h56 : X ^ 5 ≤ X ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6 : 100 * X ^ 6 ≤ X ^ 14 := by
    have : 100 ≤ X ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) X)
    calc 100 * X ^ 6 ≤ X ^ 8 * X ^ 6 := Nat.mul_le_mul_right _ this
      _ = X ^ 14 := by ring
  have : (n + 12) * (20 * (CW + M + 100)) = (n + 1) * (20 * (CW + M + 100)) + 11 * (20 * (CW + M + 100)) := by ring
  omega

def MnF_POS : St := seqs [
      .add rT1 rB rB, .div rKAP rVAL rT1,
      .const rT1 2, .div rBETA rVAL rT1,
      forUp rE rN (seqs [.ld rT1 aOM rE, .st aSA rE rT1]),
      .const rMD 1, solve,
      .const rMT 1, .st aSV rMT rVAL,
      .const rMT 2, .st aSV rMT rTH,
      copyArr aDLO aX1, copyArr aDHI aX2,
      .const rME 0,
      .loop rME rN (seqs [
        .ld rT1 aLD rME,
        ifEq rT1 rME (seqs [.ld rT2 aOM rME, ifEq rT2 rONE (seqs [
            .ld rMT aOWN rME,
            forUp rE rN (seqs [.ld rT1 aOM rE, .ld rT2 aOWN rE, ifEq rT2 rMT (.const rT1 0) .skip,
              .st aSA rE rT1]),
            solve,
            .st aRR rME rVAL]) .skip]) .skip,
        .add rME rME rONE]),
      .const rMT 2, .ld rT1 aSV rMT, .qst rZERO rT1, .sub rT2 rONE rT1, .qst rONE rT2,
      .const rDN 2]

theorem MnF_S2_eq : S2 = seqs [
  forUp rE rN (seqs [.ld rT1 aLD rE, .ld rT2 aCN rT1, .st aOM rE rT2, .sub rT2 rONE rT2,
    .st aSA rE rT2]),
  .const rMD 0, .add rBETA rB rZERO, .const rKAP 0, solve,
  .const rMT 0, .st aSV rMT rVAL,
  .ite rZERO rVAL MnF_POS (seqs [.qst rZERO rONE, .const rDN 1])] := rfl

set_option maxHeartbeats 4000000 in
theorem MnF_S2_pos (L : Lay) {n k : ℕ} (owner : Fin n → Fin k)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (σ : ℕ) (hrat : IsRatInstance σ v c) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (B : ℚ) (hB : 0 < B) (r : Fin n → Bool)
    (hLN : L.N = n + k + 8) (M : ℕ) (hnM : n ≤ M) (hσM : σ ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hBb : bitSizeQ B ≤ M) (hV : 0 < V1r O owner B (splitOf owner r))
    (hP : HS) (hcore : MnF_CoreP L owner B r hP) (hSV0 : hP.ar aSV 0 = V1r O owner B (splitOf owner r))
    (hVAL : hP.sc rVAL = V1r O owner B (splitOf owner r))
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    MnF_Sp L O MnF_POS hP (fun h' => S2Post L O owner B r h' ∧ h'.w ≤ hP.w + (n + 3) * (M + 1000) ^ 14) := by
  have hcore0 := hcore
  obtain ⟨⟨hn, h1, h0, hN⟩, hk, hb, hown, hld, hom, hout, holen⟩ := hcore
  have hbo : ∀ e : Fin n, bitSizeQ (((owner e : ℕ)) : ℚ) ≤ M + L.CW := fun e => by
    have := MnF_hbo_CW L owner hLN e; omega
  have pA := MnF_polyA M n L.CW hnM hCW
  obtain ⟨_, hVb⟩ := MnF_V1_bits owner v hv c hc σ hrat O hO B hB M hnM hσM hBb (splitOf owner r)
  obtain ⟨hA1, hA2, hA3, hA4⟩ := MnF_CD_hyps owner v hv c hc σ hrat O hO B hB M hnM hσM hBb _ hV
  obtain ⟨bmv, bmth⟩ := MnF_CD_bits owner v hv c hc σ hrat O hO B hB M hnM hσM hBb _ hV
    (U2 owner (splitOf owner r))
  set V := V1r O owner B (splitOf owner r) with hVdef
  have bBB : bitSizeQ (B + B) ≤ 4 * M + 1 := by have := MnF_bQ_add B B; omega
  have bK : bitSizeQ (V / (B + B)) ≤ 2 * (M + 1000) ^ 3 := by
    have e : V / (B + B) = kapr O owner B (splitOf owner r) := by
      unfold kapr; rw [two_mul]
    rw [e]; exact hA4
  have bβ : bitSizeQ (V / 2) ≤ 2 * (M + 1000) ^ 3 := hA3
  have hX3 : M + 1000 ≤ (M + 1000) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hX35 : (M + 1000) ^ 3 ≤ (M + 1000) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold MnF_POS; simp only [seqs]
  apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.div (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.div (by decide) (by decide) (by decide)
  apply MnF_Sp.seq
  refine (MnF_S2_L2 L O owner r M hN hnM _ (by simp [upd, h1]) (by simp [upd, hn])
    (fun e => by simp; exact hom e)).mono ?_
  intro h5 ⟨sc5, ar5, sa5, out5, olen5, w5⟩
  have k5 : ∀ x, x ∈ [rN, rK, rB, rONE, rZERO, rVAL] → h5.sc x = hP.sc x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [sc5 _ (by decide) (by decide)]; simp [upd])
  have kap5 : h5.sc rKAP = kapr O owner B (splitOf owner r) := by
    rw [sc5 _ (by decide) (by decide)]; simp [upd, hb, hVAL]; unfold kapr; rw [two_mul]
  have bet5 : h5.sc rBETA = valr O owner B (splitOf owner r) := by
    rw [sc5 _ (by decide) (by decide)]; simp [upd, hVAL]; rfl
  have w5' : h5.w ≤ hP.w + 4 * (L.CW + 3 * (M + 1000) ^ 3 + 10 * M + 100) +
      (n + 1) * (20 * (L.CW + M + 100)) := by
    have := w5; simp only [upd, hb, hVAL, if_true, if_false, show (rB : ℕ) ≠ rT1 by decide,
      show (rVAL : ℕ) ≠ rT1 by decide, show (rVAL : ℕ) ≠ rKAP by decide,
      show (rT1 : ℕ) ≠ rKAP by decide, show (rVAL : ℕ) ≠ rBETA by decide,
      show (rT1 : ℕ) ≠ rBETA by decide] at this
    have := MnF_bQ_two
    omega
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq
  obtain ⟨hS, runS, thS, valS, loS, hiS, ⟨fscS, farS, foutS, folenS⟩, wS⟩ :=
    solve_spec L owner v hv c hc σ hrat O hO
      { h5 with sc := upd h5.sc rMD 1, w := h5.w + (20 + bitSizeQ (1 : ℚ)) }
      ⟨by simp [upd]; rw [k5 _ (by simp), hn], by simp [upd]; rw [k5 _ (by simp), h1],
       by simp [upd]; rw [k5 _ (by simp), h0], hN⟩
      (fun e => by show h5.ar aOWN e = _; rw [ar5 _ (by decide)]; exact hown e)
      (U2 owner (splitOf owner r)) sa5 true _ _ (by simp [upd]) (by simp [upd, bet5])
      (by simp [upd, kap5]) hA1 (fun _ => hA2) (fun h => absurd h (by simp)) M hnM hσM hCW
      (by simpa using hA3) hA4 hownb
  refine ⟨hS, runS, ?_⟩
  have kS : ∀ x, x ∈ [rN, rK, rB, rONE, rZERO] → hS.sc x = hP.sc x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> (rw [fscS _ (by decide)]; simp [upd]; rw [k5 _ (by simp)])
  have kapS : hS.sc rKAP = kapr O owner B (splitOf owner r) := by
    rw [fscS _ (by decide)]; simp [upd, kap5]
  have betS : hS.sc rBETA = valr O owner B (splitOf owner r) := by
    rw [fscS _ (by decide)]; simp [upd, bet5]
  have mdS : hS.sc rMD = 1 := by rw [fscS _ (by decide)]; simp [upd]
  have arS : ∀ o, o ∉ [aSA, aDD, aDLO, aDHI] → hS.ar o = hP.ar o := by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ho
    rw [farS o (by simp [ho.2.1, ho.2.2.1, ho.2.2.2])]
    show h5.ar o = hP.ar o
    rw [ar5 o ho.1]
  have wS' : hS.w ≤ h5.w + 22 + (M + 1000) ^ 14 := by
    have := wS; simp only [MnF_bQ_one] at this; exact this
  set mr := mainr O owner B (splitOf owner r) with hmr
  have valS' : hS.sc rVAL = mr.val := valS
  have thS' : hS.sc rTH = mr.th := thS
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.st 1 (by decide) (by decide) (by decide) (by simp [upd]) (by omega)
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.st 2 (by decide) (by decide) (by decide) (by simp [upd]) (by omega)
  apply MnF_Sp.seq
  refine MnF_Sp.mono (MnF_Sp.ofEx (copyArr_spec L O _ ⟨by simp [upd]; rw [kS _ (by simp), hn],
       by simp [upd]; rw [kS _ (by simp), h1],
       by simp [upd]; rw [kS _ (by simp), h0], hN⟩ aDLO aX1 (by decide) (by decide) mr.D1
      (fun e => by simp [upd2]; exact loS e) M hnM hCW)) ?_
  intro hC1 ⟨x1C1, ⟨fscC1, farC1, foutC1, folenC1⟩, _, _, wC1⟩
  apply MnF_Sp.seq
  obtain ⟨hC2, runC2, x2C2, ⟨fscC2, farC2, foutC2, folenC2⟩, _, _, wC2⟩ :=
    copyArr_spec L O hC1 ⟨by rw [fscC1 _ (by decide)]; simp [upd]; rw [kS _ (by simp), hn],
       by rw [fscC1 _ (by decide)]; simp [upd]; rw [kS _ (by simp), h1],
       by rw [fscC1 _ (by decide)]; simp [upd]; rw [kS _ (by simp), h0], hN⟩ aDHI aX2 (by decide)
      (by decide) mr.D2
      (fun e => by rw [farC1 _ (by decide)]; simp [upd2]; exact hiS e) M hnM hCW
  refine ⟨hC2, runC2, ?_⟩

  have scC2 : ∀ x, x ≠ rE → x ≠ rT1 → x ≠ rMT → hC2.sc x = hS.sc x := by
    intro x a b d
    rw [fscC2 x (by simp [a, b]), fscC1 x (by simp [a, b])]; simp [upd, d]
  have arC2 : ∀ o, o ∉ [aSA, aDD, aDLO, aDHI, aSV, aX1, aX2] → hC2.ar o = hP.ar o := by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ho
    rw [farC2 o (by simp [ho.2.2.2.2.2.2]), farC1 o (by simp [ho.2.2.2.2.2.1])]
    funext i
    simp [upd2, ho.2.2.2.2.1]
    rw [arS o (by simp [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1])]
  have sv0C2 : hC2.ar aSV 0 = V := by
    rw [farC2 _ (by decide), farC1 _ (by decide)]; simp [upd2]; rw [arS _ (by decide), hSV0]
  have sv1C2 : hC2.ar aSV 1 = mr.val := by
    rw [farC2 _ (by decide), farC1 _ (by decide)]; simp [upd2, upd, valS']
  have sv2C2 : hC2.ar aSV 2 = mr.th := by
    rw [farC2 _ (by decide), farC1 _ (by decide)]; simp [upd2, upd, thS']
  have x1C2 : SetArr hC2 aX1 mr.D1 := fun e => by rw [farC2 _ (by decide)]; exact x1C1 e
  have wC2' : hC2.w ≤ hS.w + 22 + (L.CW + bitSizeQ mr.val) + 23 + (L.CW + bitSizeQ mr.th) +
      2 * (M + 1000) ^ 3 := by
    have := wC1; simp only [upd, valS', thS', if_true, if_false, MnF_bQ_one,
      show (rTH : ℕ) ≠ rMT by decide, show (rVAL : ℕ) ≠ rMT by decide] at this
    have b2 := MnF_bQ_two
    omega
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq
  have hc2core : MnF_CoreP L owner B r hC2 := MnF_CoreP_of hcore0
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> (rw [scC2 _ (by decide) (by decide) (by decide), kS _ (by simp)]))
    (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl|rfl|rfl <;> exact arC2 _ (by decide))
    (by rw [foutC2, foutC1]; simp [foutS, out5]) (by rw [folenC2, folenC1]; simp [folenS, olen5])
  have hc2c := hc2core
  obtain ⟨⟨hn2, h12, h02, _⟩, hk2, hb2, hown2, hld2, hom2, hout2, holen2⟩ := hc2core
  refine (MnF_S2_L3 L owner v hv c hc σ hrat O hO B hB r M hnM hσM hCW hBb hV hbo _
    ⟨by simp [upd, hn2], by simp [upd, h12], by simp [upd, h02], hN⟩ (fun e => by exact hown2 e)
    (fun e => by exact hom2 e) (fun e => by exact hld2 e) (by simp [upd])
    (by simp [upd]; rw [scC2 _ (by decide) (by decide) (by decide), mdS])
    (by simp [upd]; rw [scC2 _ (by decide) (by decide) (by decide), betS])
    (by simp [upd]; rw [scC2 _ (by decide) (by decide) (by decide), kapS]) hownb).mono ?_
  intro h12 ⟨sc12, ar12, rr12, out12, olen12, w12⟩
  have c12 : MnF_CoreP L owner B r h12 := MnF_CoreP_of hc2c
    (fun x hx => by
      rw [sc12 x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h|h|h|h|h <;> simp [h])]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [upd])
    (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl|rfl|rfl <;> (rw [ar12 _ (by decide)]))
    (by rw [out12]) (by rw [olen12])
  have ar12' : ∀ o, o ∈ [aSV, aX1, aX2] → h12.ar o = hC2.ar o := by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl|rfl|rfl <;> (rw [ar12 _ (by decide)])
  have kap12 : h12.sc rKAP = kapr O owner B (splitOf owner r) := by
    rw [sc12 _ (by simp)]; simp [upd]; rw [scC2 _ (by decide) (by decide) (by decide), kapS]
  have th12 : h12.ar aSV 2 = mr.th := by rw [ar12' _ (by simp), sv2C2]
  obtain ⟨⟨hnF, h1F, h0F, _⟩, hkF, hbF, hownF, hldF, homF, houtF, holenF⟩ := c12
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.ld 2 (by decide) (by decide) (by decide) (by simp [upd]) (by omega)
  apply MnF_Sp.seq; apply MnF_Sp.qst 0 (by decide) (by decide) (by simp [upd, h0F]) (by omega)
  apply MnF_Sp.seq; apply MnF_Sp.sub (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.qst 1 (by decide) (by decide) (by simp [upd, h1F]) (by omega)
  apply MnF_Sp.const (by decide)
  have hdistr : distr O owner B (splitOf owner r) = [mr.th, 1 - mr.th] := by
    unfold distr; rw [if_pos hV]
  refine ⟨⟨⟨by simp [upd, hnF], by simp [upd, h1F], by simp [upd, h0F], hN⟩, by simp [upd, hkF],
    by simp [upd, hbF], fun e => hownF e, fun e => hldF e, fun e => homF e,
    by rw [ar12' _ (by simp), sv0C2], by simp [upd, kap12], fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
    houtF, holenF⟩, ?_⟩
  · show h12.ar aSV 1 = _; rw [ar12' _ (by simp), sv1C2]
  · show h12.ar aSV 2 = _; exact th12
  · intro e; show h12.ar aX1 e = _; rw [ar12' _ (by simp)]; exact x1C2 e
  · intro e; show h12.ar aX2 e = _; rw [ar12' _ (by simp)]; exact x2C2 e
  · intro e he hre; exact rr12 e he hre
  · simp [upd, hdistr]
  · intro t ht
    rw [hdistr] at ht ⊢
    simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp [upd, th12, h1F]
  · show h12.w + (20 + bitSizeQ (2 : ℚ)) + (L.CW + bitSizeQ (h12.ar aSV 2)) + _ + _ + _ + _ ≤ _
    simp only [upd, th12, h1F, if_true, if_false, MnF_bQ_one, MnF_bQ_two,
      show (rT1 : ℕ) ≠ rMT by decide, show (rONE : ℕ) ≠ rMT by decide,
      show (rONE : ℕ) ≠ rT1 by decide, show (rT2 : ℕ) ≠ rMT by decide,
      show (rT2 : ℕ) ≠ rT1 by decide, show (rT1 : ℕ) ≠ rT2 by decide]
    have hmv : bitSizeQ mr.val ≤ (M + 1000) ^ 5 := bmv
    have hmt : bitSizeQ mr.th ≤ (M + 1000) ^ 5 := bmth
    have b1t : bitSizeQ (1 - mr.th) ≤ 2 * (2 + (M + 1000) ^ 5) + 1 := by
      have := MnF_bQ_sub 1 mr.th; rw [MnF_bQ_one] at this; omega
    have w12' : h12.w ≤ hC2.w + 21 + (n + 1) * ((M + 1000) ^ 14 + 2 * (M + 1000) ^ 5) := by
      have := w12; simp only [MnF_bQ_zero] at this; exact this
    have pc := MnF_polyC M n L.CW hnM hCW
    have e1 : (n + 1) * ((M + 1000) ^ 14 + 2 * (M + 1000) ^ 5) =
      (n + 1) * (M + 1000) ^ 14 + (n + 1) * (2 * (M + 1000) ^ 5) := by ring
    have e2 : (n + 3) * (M + 1000) ^ 14 = (n + 1) * (M + 1000) ^ 14 + 2 * (M + 1000) ^ 14 := by ring
    rw [e1] at w12'; rw [e2]
    omega

theorem MnF_polyD0 (X n Z W : ℕ) (hX : 1000 ≤ X) (hnX : n + 1000 ≤ X) (h : Z + W ≤ 2 * X ^ 5) :
    Z + W + (n + 4) * X ^ 14 ≤ X ^ 15 := by
  have h514 : X ^ 5 ≤ X ^ 14 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : Z + W ≤ 2 * X ^ 14 := le_trans h (Nat.mul_le_mul_left _ h514)
  calc Z + W + (n + 4) * X ^ 14 ≤ 2 * X ^ 14 + (n + 4) * X ^ 14 := Nat.add_le_add_right h2 _
    _ = (n + 6) * X ^ 14 := by ring
    _ ≤ (n + 1000) * X ^ 14 := Nat.mul_le_mul_right _ (Nat.add_le_add_left (by norm_num) n)
    _ ≤ X * X ^ 14 := Nat.mul_le_mul_right _ hnX
    _ = X ^ 15 := by ring

theorem MnF_polyD (M n CW : ℕ) (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000) :
    (n + 1) * (20 * (CW + M + 100)) + 10 * (CW + (M + 1000) ^ 3 + 10 * M + 100) +
      (n + 4) * (M + 1000) ^ 14 ≤ (M + 1000) ^ 15 := by
  have pA := MnF_polyA M n CW hn hCW
  obtain ⟨X, hX⟩ : ∃ X, X = M + 1000 := ⟨_, rfl⟩
  rw [← hX] at pA ⊢
  have hX1 : 1000 ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hnX : n + 1000 ≤ X := by rw [hX]; exact Nat.add_le_add_right hn 1000
  have h35 : 10 * X ^ 3 ≤ X ^ 5 := by
    have : 10 ≤ X ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hX1 2)
    calc 10 * X ^ 3 ≤ X ^ 2 * X ^ 3 := Nat.mul_le_mul_right _ this
      _ = X ^ 5 := by ring
  apply MnF_polyD0 X n _ _ hX1 hnX
  have e12 : (n + 12) * (20 * (CW + M + 100)) = (n + 1) * (20 * (CW + M + 100)) +
    11 * (20 * (CW + M + 100)) := by ring
  linarith

set_option maxHeartbeats 4000000 in
theorem S2_spec (L : Lay) {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (σ : ℕ) (hrat : IsRatInstance σ v c) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (B : ℚ) (hB : 0 < B) (r : Fin n → Bool) (h : HS)
    (hctx : Ctx L n h) (hK : h.sc rK = (k : ℚ)) (hBr : h.sc rB = B) (hown : OwnArr h owner)
    (hLD : ∀ e : Fin n, h.ar aLD e = ((leader owner e : ℕ) : ℚ))
    (hCN : ∀ e : Fin n, h.ar aCN e = if r e then 1 else 0)
    (hout : h.out = fun _ => 0) (holen : h.olen = 0)
    (hLN : L.N = n + k + 8) (M : ℕ) (hnM : n ≤ M) (hσM : σ ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hBb : bitSizeQ B ≤ M) (hkb : bitSizeQ (k : ℚ) ≤ M) :
    ∃ h', Runs L O S2 h h' ∧ S2Post L O owner B r h' ∧ h'.w ≤ h.w + (M + 1000) ^ 15 := by
  have hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M := fun e => by
    rw [MnF_bQ_nat]; rw [MnF_bQ_nat] at hkb; have := Nat.size_le_size (owner e).2.le; omega
  obtain ⟨hn, h1, h0, hN⟩ := hctx
  obtain ⟨hV0, hVb⟩ := MnF_V1_bits owner v hv c hc σ hrat O hO B hB M hnM hσM hBb (splitOf owner r)
  have hX3 : M + 1000 ≤ (M + 1000) ^ 3 := Nat.le_self_pow (by norm_num) _
  have pD := MnF_polyD M n L.CW hnM hCW
  suffices H : MnF_Sp L O S2 h (fun h' => S2Post L O owner B r h' ∧ h'.w ≤ h.w + (M + 1000) ^ 15) by
    obtain ⟨h', r', p, w⟩ := H; exact ⟨h', r', p, w⟩
  rw [MnF_S2_eq]; simp only [seqs]
  apply MnF_Sp.seq
  refine (MnF_S2_L1 L O owner r M hN hnM h h1 hn hLD hCN).mono ?_
  intro hA ⟨scA, arA, omA, saA, outA, olenA, wA⟩
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.add (by decide) (by decide) (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq
  refine MnF_Sp.mono (MnF_Sp.ofEx (solve_spec L owner v hv c hc σ hrat O hO _
    ⟨by simp [upd]; rw [scA _ (by decide) (by decide) (by decide), hn],
     by simp [upd]; rw [scA _ (by decide) (by decide) (by decide), h1],
     by simp [upd]; rw [scA _ (by decide) (by decide) (by decide), h0], hN⟩
    (fun e => by show hA.ar aOWN e = _; rw [arA _ (by decide) (by decide)]; exact hown e)
    (U1 owner (splitOf owner r)) (by exact saA) false B 0 (by simp [upd])
    (by simp [upd]; rw [scA _ (by decide) (by decide) (by decide),
      scA _ (by decide) (by decide) (by decide), hBr, h0]; simp)
    (by simp [upd]) hB (fun h => absurd h (by simp)) (fun _ => rfl) M hnM hσM hCW
    (by simpa using hBb) (by rw [MnF_bQ_zero]; omega) hownb)) ?_
  intro hS ⟨thS, valS, loS, hiS, ⟨fscS, farS, foutS, folenS⟩, wS⟩
  have valS' : hS.sc rVAL = V1r O owner B (splitOf owner r) := valS
  have cS : MnF_CoreP L owner B r hS := by
    refine ⟨⟨?_, ?_, ?_, hN⟩, ?_, ?_, fun e => ?_, fun e => ?_, fun e => ?_, ?_, ?_⟩
    · rw [fscS _ (by decide)]; simp [upd]; rw [scA _ (by decide) (by decide) (by decide), hn]
    · rw [fscS _ (by decide)]; simp [upd]; rw [scA _ (by decide) (by decide) (by decide), h1]
    · rw [fscS _ (by decide)]; simp [upd]; rw [scA _ (by decide) (by decide) (by decide), h0]
    · rw [fscS _ (by decide)]; simp [upd]; rw [scA _ (by decide) (by decide) (by decide), hK]
    · rw [fscS _ (by decide)]; simp [upd]; rw [scA _ (by decide) (by decide) (by decide), hBr]
    · rw [farS _ (by decide)]; show hA.ar aOWN e = _; rw [arA _ (by decide) (by decide)]; exact hown e
    · rw [farS _ (by decide)]; show hA.ar aLD e = _; rw [arA _ (by decide) (by decide)]; exact hLD e
    · rw [farS _ (by decide)]; exact omA e
    · rw [foutS]; show hA.out = _; rw [outA, hout]
    · rw [folenS]; show hA.olen = _; rw [olenA, holen]
  have cS2 := cS
  obtain ⟨⟨hnS, h1S, h0S, _⟩, hkS, hbS, hownS, hldS, homS, houtS, holenS⟩ := cS2
  have wS' : hS.w ≤ hA.w + 21 + (20 + bitSizeQ B + 1 + bitSizeQ B) + 21 + (M + 1000) ^ 14 := by
    have := wS
    simp only [upd, if_true, if_false, MnF_bQ_zero, add_zero,
      show (rB : ℕ) ≠ rMD by decide, show (rZERO : ℕ) ≠ rMD by decide] at this
    rw [scA _ (by decide) (by decide) (by decide), scA _ (by decide) (by decide) (by decide), hBr,
      h0, add_zero, MnF_bQ_zero] at this
    exact this
  apply MnF_Sp.seq; apply MnF_Sp.const (by decide)
  apply MnF_Sp.seq; apply MnF_Sp.st 0 (by decide) (by decide) (by decide) (by simp [upd]) (by omega)
  by_cases hV : 0 < V1r O owner B (splitOf owner r)
  · apply MnF_Sp.ite_t (by decide) (by decide) (by simp [upd, h0S, valS', hV])
    refine (MnF_S2_pos L owner v hv c hc σ hrat O hO B hB r hLN M hnM hσM hCW hBb hV _
      (MnF_CoreP_of cS (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [testW, upd])
        (fun o ho => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl|rfl|rfl <;> (funext i; simp [testW, upd2]))
        (by simp [testW]) (by simp [testW]))
      (by simp [testW, upd2, upd, valS']) (by simp [testW, upd, valS']) hownb).mono ?_
    intro hF ⟨post, wF⟩
    refine ⟨post, ?_⟩
    have wF' := wF
    simp only [testW, upd, if_true, if_false, valS', h0S, MnF_bQ_zero,
      show (rZERO : ℕ) ≠ rMT by decide, show (rVAL : ℕ) ≠ rMT by decide] at wF'
    have e4 : (n + 4) * (M + 1000) ^ 14 = (n + 3) * (M + 1000) ^ 14 + (M + 1000) ^ 14 := by ring
    omega
  · have hV' : V1r O owner B (splitOf owner r) = 0 := le_antisymm (not_lt.mp hV) hV0
    apply MnF_Sp.ite_f (by decide) (by decide) (by simp [upd, h0S, valS', hV'])
    simp only [seqs]
    apply MnF_Sp.seq; apply MnF_Sp.qst 0 (by decide) (by decide) (by simp [testW, upd, h0S]) (by omega)
    apply MnF_Sp.const (by decide)
    have hdistr : distr O owner B (splitOf owner r) = [1] := by
      unfold distr; rw [if_neg hV]
    refine ⟨⟨⟨by simp [testW, upd, hnS], by simp [testW, upd, h1S], by simp [testW, upd, h0S], hN⟩,
      by simp [testW, upd, hkS], by simp [testW, upd, hbS], fun e => hownS e, fun e => hldS e,
      fun e => homS e, by simp [testW, upd2, upd, valS'], ?_, fun h => absurd h hV, ?_, ?_,
      by simp [testW, houtS], by simp [testW, holenS]⟩, ?_⟩
    · simp only [testW, upd, if_false, show (rKAP : ℕ) ≠ rDN by decide,
        show (rKAP : ℕ) ≠ rMT by decide]
      rw [fscS _ (by decide)]; simp [upd]; unfold kapr; rw [hV']; simp
    · simp [upd, hdistr]
    · intro t ht
      rw [hdistr] at ht ⊢
      simp only [List.length_cons, List.length_nil] at ht
      interval_cases t; simp [testW, upd, h1S]
    · show _ ≤ h.w + (M + 1000) ^ 15
      simp only [testW, upd, if_true, if_false, valS', h0S, h1S, hV', MnF_bQ_zero, MnF_bQ_one,
        show (rZERO : ℕ) ≠ rMT by decide, show (rVAL : ℕ) ≠ rMT by decide,
        show (rONE : ℕ) ≠ rMT by decide]
      have e4 : (M + 1000) ^ 14 ≤ (n + 4) * (M + 1000) ^ 14 := Nat.le_mul_of_pos_left _ (by omega)
      omega

end P47


def MBFM47_C5_marker : ℕ := 0


