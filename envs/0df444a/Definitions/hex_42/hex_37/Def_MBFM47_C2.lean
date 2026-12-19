-- Prove2me | Definitions.hex_42.hex_37.Def_MBFM47_C2
-- name    : MBFM47_C2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T01:41:00.218688+00:00
-- url     : https://prove2.me/theorems/42370547-dcbe-51d3-9b2c-335aabb472eb
-- title:
--   Theorem 4.7 program library (C2)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 4.7 mechanism (Multidimensional Budget-Feasible Mechanism Design, Section 4). It contains machine-level semantics lemmas, a high-level language with a verified compiler to the oracle RAM, the parametric LP solver for $\mathrm{BFLP}$/$\mathrm{CDLP}$ (two-constraint linear programs solved with demand queries), and the correctness, work bounds, and output law of each program stage. It is consumed by the proof of `MultidimBFM.theorem_4_7_v2_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design, Theorem 4.7 and Lemma 4.9 (polynomial-time implementation)

import Definitions.hex_af.hex_66.Def_MBFM47_C1


namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

end P47



namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

theorem SubC_bQ_nat (m : ℕ) : bitSizeQ (m : ℚ) = Nat.size m + 1 := by
  simp [bitSizeQ]

theorem SubC_size_le (m : ℕ) : Nat.size m ≤ m := Nat.size_le.2 (Nat.lt_two_pow_self)

theorem SubC_bQ_nat_le (m : ℕ) : bitSizeQ (m : ℚ) ≤ m + 1 := by
  rw [SubC_bQ_nat]; have := SubC_size_le m; omega

theorem SubC_bQ0 : bitSizeQ 0 = 1 := by simp [bitSizeQ]
theorem SubC_bQ1 : bitSizeQ 1 = 2 := by simp [bitSizeQ]
theorem SubC_bQ2 : bitSizeQ 2 = 3 := by
  have := SubC_bQ_nat 2; simp only [Nat.cast_ofNat] at this; rw [this]; norm_num [Nat.size]
  decide

theorem SubC_bQ_ind (P : Prop) [Decidable P] : bitSizeQ (if P then (1 : ℚ) else 0) ≤ 2 := by
  split_ifs <;> simp [SubC_bQ0, SubC_bQ1]

theorem SubC_ixOf_nat (m : ℕ) : ixOf (m : ℚ) = some m := by
  simp [ixOf]

theorem SubC_bQ_frac (a b : ℤ) (hb : b ≠ 0) (A B : ℕ) (ha : a.natAbs < 2 ^ A)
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

theorem SubC_bQ_pos (x : ℚ) : 1 ≤ bitSizeQ x := by
  unfold bitSizeQ
  have : 1 ≤ Nat.size x.den := by
    rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]; exact x.den_nz
  omega

theorem SubC_num_lt (x : ℚ) : x.num.natAbs < 2 ^ Nat.size x.num.natAbs := Nat.lt_size_self _
theorem SubC_den_lt (x : ℚ) : x.den < 2 ^ Nat.size x.den := Nat.lt_size_self _

theorem SubC_bQ_mul (x y : ℚ) : bitSizeQ (x * y) ≤ bitSizeQ x + bitSizeQ y := by
  have e : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℤ) := by
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    rw [eq_div_iff (by positivity)]; push_cast; rw [hx, hy]; ring
  rw [e]
  have := SubC_bQ_frac (x.num * y.num) ((x.den * y.den : ℕ) : ℤ) (by positivity)
    (Nat.size x.num.natAbs + Nat.size y.num.natAbs) (Nat.size x.den + Nat.size y.den)
    (by rw [Int.natAbs_mul, pow_add]; exact Nat.mul_lt_mul'' (SubC_num_lt x) (SubC_num_lt y))
    (by rw [Int.natAbs_natCast, pow_add]; exact Nat.mul_lt_mul'' (SubC_den_lt x) (SubC_den_lt y))
  unfold bitSizeQ at this ⊢; omega

theorem SubC_bQ_neg (x : ℚ) : bitSizeQ (-x) = bitSizeQ x := by
  simp [bitSizeQ]

theorem SubC_bQ_add (x y : ℚ) : bitSizeQ (x + y) ≤ 2 * (bitSizeQ x + bitSizeQ y) + 1 := by
  have e : x + y = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℤ) := by
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    rw [eq_div_iff (by positivity)]; push_cast; rw [hx, hy]; ring
  rw [e]
  set S := bitSizeQ x + bitSizeQ y
  have hS : Nat.size x.num.natAbs + Nat.size y.den ≤ S ∧ Nat.size y.num.natAbs + Nat.size x.den ≤ S := by
    unfold S bitSizeQ; omega
  have := SubC_bQ_frac (x.num * y.den + y.num * x.den) ((x.den * y.den : ℕ) : ℤ) (by positivity)
    (S + 1) (Nat.size x.den + Nat.size y.den)
    (by
      have h1 : (x.num * y.den).natAbs < 2 ^ S := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc x.num.natAbs * y.den < 2 ^ Nat.size x.num.natAbs * 2 ^ Nat.size y.den :=
              Nat.mul_lt_mul'' (SubC_num_lt x) (SubC_den_lt y)
          _ = 2 ^ (Nat.size x.num.natAbs + Nat.size y.den) := by rw [pow_add]
          _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS.1
      have h2 : (y.num * x.den).natAbs < 2 ^ S := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc y.num.natAbs * x.den < 2 ^ Nat.size y.num.natAbs * 2 ^ Nat.size x.den :=
              Nat.mul_lt_mul'' (SubC_num_lt y) (SubC_den_lt x)
          _ = 2 ^ (Nat.size y.num.natAbs + Nat.size x.den) := by rw [pow_add]
          _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS.2
      have := Int.natAbs_add_le (x.num * y.den) (y.num * x.den)
      rw [pow_succ]; omega)
    (by rw [Int.natAbs_natCast, pow_add]; exact Nat.mul_lt_mul'' (SubC_den_lt x) (SubC_den_lt y))
  have hb : Nat.size x.den + Nat.size y.den ≤ S := by unfold S bitSizeQ; omega
  omega

theorem SubC_bQ_sub (x y : ℚ) : bitSizeQ (x - y) ≤ 2 * (bitSizeQ x + bitSizeQ y) + 1 := by
  rw [sub_eq_add_neg]; have := SubC_bQ_add x (-y); rwa [SubC_bQ_neg] at this

theorem SubC_bQ_div (x y : ℚ) : bitSizeQ (x / y) ≤ bitSizeQ x + bitSizeQ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [div_zero]; have := SubC_bQ_pos x; have : bitSizeQ 0 = 1 := by simp [bitSizeQ]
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
  have := SubC_bQ_frac (x.num * y.den) ((x.den : ℤ) * y.num) (by positivity)
    (Nat.size x.num.natAbs + Nat.size y.den) (Nat.size x.den + Nat.size y.num.natAbs)
    (by rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
        exact Nat.mul_lt_mul'' (SubC_num_lt x) (SubC_den_lt y))
    (by rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
        exact Nat.mul_lt_mul'' (SubC_den_lt x) (SubC_num_lt y))
  unfold bitSizeQ at this ⊢; omega

section atoms
variable {L : Lay} {O : Oracle}

theorem SubC_r_const {x : ℕ} (q : ℚ) (hx : x < 32) (h : HS) :
    Runs L O (.const x q) h { h with sc := upd h.sc x q, w := h.w + (20 + bitSizeQ q) } :=
  ⟨1, by simp [exe, hx]⟩

theorem SubC_r_add {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32) (h : HS) :
    Runs L O (.add x y z) h { h with
      sc := upd h.sc x (h.sc y + h.sc z),
      w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y + h.sc z)) } :=
  ⟨1, by simp [exe, arith, hx, hy, hz]⟩

theorem SubC_r_sub {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32) (h : HS) :
    Runs L O (.sub x y z) h { h with
      sc := upd h.sc x (h.sc y - h.sc z),
      w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y - h.sc z)) } :=
  ⟨1, by simp [exe, arith, hx, hy, hz]⟩

theorem SubC_r_mul {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32) (h : HS) :
    Runs L O (.mul x y z) h { h with
      sc := upd h.sc x (h.sc y * h.sc z),
      w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y * h.sc z)) } :=
  ⟨1, by simp [exe, arith, hx, hy, hz]⟩

theorem SubC_r_div {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32) (h : HS) :
    Runs L O (.div x y z) h { h with
      sc := upd h.sc x (h.sc y / h.sc z),
      w := h.w + (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y / h.sc z)) } :=
  ⟨1, by simp [exe, arith, hx, hy, hz]⟩

theorem SubC_r_ld {x o i : ℕ} (hx : x < 32) (ho : o < 16) (hi : i < 32) (h : HS) (j : ℕ)
    (hj : h.sc i = j) (hjN : j < L.N) :
    Runs L O (.ld x o i) h { h with
      sc := upd h.sc x (h.ar o j),
      w := h.w + (L.CW + bitSizeQ (h.ar o j)) } :=
  ⟨1, by simp [exe, hx, ho, hi, hj, SubC_ixOf_nat, hjN]⟩

theorem SubC_r_st {o i x : ℕ} (hx : x < 32) (ho : o < 16) (hi : i < 32) (h : HS) (j : ℕ)
    (hj : h.sc i = j) (hjN : j < L.N) :
    Runs L O (.st o i x) h { h with
      ar := upd2 h.ar o j (h.sc x),
      w := h.w + (L.CW + bitSizeQ (h.sc x)) } :=
  ⟨1, by simp [exe, hx, ho, hi, hj, SubC_ixOf_nat, hjN]⟩

theorem SubC_r_qst {i x : ℕ} (hx : x < 32) (hi : i < 32) (h : HS) (j : ℕ)
    (hj : h.sc i = j) (hjN : j < L.N) :
    Runs L O (.qst i x) h { h with
      qb := upd h.qb j (h.sc x),
      w := h.w + (L.CW + bitSizeQ (h.sc x)) } :=
  ⟨1, by simp [exe, hx, hi, hj, SubC_ixOf_nat, hjN]⟩

theorem SubC_r_rld {x i : ℕ} (hx : x < 32) (hi : i < 32) (h : HS) (j : ℕ)
    (hj : h.sc i = j) (hjN : j < L.N) :
    Runs L O (.rld x i) h { h with
      sc := upd h.sc x (h.rb j),
      w := h.w + (L.CW + bitSizeQ (h.rb j)) } :=
  ⟨1, by simp [exe, hx, hi, hj, SubC_ixOf_nat, hjN]⟩

theorem SubC_r_query {l : ℕ} (hl : l < 32) (h : HS) (len : ℕ) (hj : h.sc l = len)
    (hle : len ≤ L.N) :
    Runs L O (.query l) h { h with
      rb := ansBuf h (O (qList h len)),
      w := h.w + (L.CW + bitSizeQ (h.sc l) + listBits (qList h len) +
        listBits (O (qList h len))) } :=
  ⟨1, by simp [exe, hl, hj, SubC_ixOf_nat, hle]⟩

theorem SubC_seqs_cons2 (s t : St) (r : List St) : seqs (s :: t :: r) = .seq s (seqs (t :: r)) :=
  rfl

end atoms

theorem SubC_forUp {L : Lay} {O : Oracle} {i bnd : ℕ} {body : St}
    (hi : i < 32) (hb : bnd < 32) (hib : bnd ≠ i) (h1i : rONE ≠ i)
    (N0 C : ℕ) (P : ℕ → HS → Prop)
    (hPw : ∀ m g (w' : ℕ), P m g → P m { g with w := w' })
    (h : HS) (hone : h.sc rONE = 1) (hbnd : h.sc bnd = N0)
    (hP0 : P 0 { h with sc := upd h.sc i 0 })
    (hstep : ∀ m < N0, ∀ g : HS, P m g → g.sc i = m → g.sc bnd = N0 → g.sc rONE = 1 →
      ∃ g', Runs L O body g g' ∧ g'.w ≤ g.w + C ∧ g'.sc i = m ∧ g'.sc bnd = N0 ∧
        g'.sc rONE = 1 ∧ P (m + 1) { g' with sc := upd g'.sc i ((m : ℚ) + 1) }) :
    ∃ hf, Runs L O (forUp i bnd body) h hf ∧ P N0 hf ∧ hf.sc i = N0 ∧
      hf.w ≤ h.w + (N0 + 1) * (C + L.CW + 4 * N0 + 40) := by
  set K := C + L.CW + 4 * N0 + 26 with hK
  let h0 : HS := { h with sc := upd h.sc i 0, w := h.w + (20 + bitSizeQ 0) }
  have r0 : Runs L O (.const i 0) h h0 := SubC_r_const 0 hi h
  let I : HS → Prop := fun g => ∃ m ≤ N0, g.sc i = m ∧ g.sc bnd = N0 ∧ g.sc rONE = 1 ∧ P m g ∧
    g.w ≤ h.w + 21 + m * K
  let V : HS → ℕ := fun g => N0 - ⌊g.sc i⌋₊
  have hI0 : I h0 := by
    refine ⟨0, Nat.zero_le _, by simp [h0, upd], by simp [h0, upd, hib, hbnd],
      by simp [h0, upd, h1i, hone], hPw _ _ _ hP0, ?_⟩
    simp [h0, SubC_bQ0]
  have hst : ∀ g, I g → g.sc i < g.sc bnd →
      ∃ g1, Runs L O (.seq body (.add i i rONE)) (testW L g i bnd) g1 ∧ I g1 ∧ V g1 < V g := by
    intro g ⟨m, hm, hgi, hgb, hg1, hPg, hgw⟩ hlt
    rw [hgi, hgb] at hlt
    have hmN : m < N0 := by exact_mod_cast hlt
    obtain ⟨g', hr, hw, hi', hb', h1', hP'⟩ :=
      hstep m hmN (testW L g i bnd) (hPw _ _ _ hPg) (by simp [testW, hgi]) (by simp [testW, hgb])
        (by simp [testW, hg1])
    refine ⟨_, Runs.seq hr (SubC_r_add hi hi (by decide) g'), ?_, ?_⟩
    · refine ⟨m + 1, hmN, ?_, ?_, ?_, ?_, ?_⟩
      · simp [upd, hi', h1']
      · simp [upd, hib, hb']
      · simp [upd, h1i, h1']
      · have := hPw _ _ (g'.w + (20 + bitSizeQ (g'.sc i) + bitSizeQ (g'.sc rONE) +
          bitSizeQ (g'.sc i + g'.sc rONE))) hP'
        simpa [hi', h1'] using this
      · have e1 : bitSizeQ (g'.sc i) ≤ N0 + 1 := by
          rw [hi']; exact (SubC_bQ_nat_le m).trans (by omega)
        have e2 : bitSizeQ (g'.sc i + g'.sc rONE) ≤ N0 + 1 := by
          rw [hi', h1']; have := SubC_bQ_nat_le (m + 1); push_cast at this; omega
        have e3 : bitSizeQ (g'.sc rONE) = 2 := by rw [h1', SubC_bQ1]
        have e4 : bitSizeQ (g.sc i) ≤ N0 + 1 := by
          rw [hgi]; exact (SubC_bQ_nat_le m).trans (by omega)
        have e5 : bitSizeQ (g.sc bnd) ≤ N0 + 1 := by rw [hgb]; exact SubC_bQ_nat_le N0
        simp only [testW] at hw
        simp only
        have : (m + 1) * K = m * K + K := by ring
        rw [this]; omega
    · simp only [V, upd, if_true, hi', h1', hgi]
      have e1 : ⌊((m : ℚ) + 1)⌋₊ = m + 1 := by exact_mod_cast Nat.floor_natCast (m + 1)
      rw [e1, Nat.floor_natCast]; omega
  obtain ⟨hf, ⟨m, hm, hfi, hfb, hf1, hPf, hfw⟩, hnot, hrun⟩ :=
    Runs.loop_inv hi hb I V hst h0 hI0
  rw [hfi, hfb] at hnot
  have hmN : m = N0 := by
    have : ¬ m < N0 := fun h' => hnot (by exact_mod_cast h')
    omega
  subst hmN
  refine ⟨testW L hf i bnd, Runs.seq r0 hrun, hPw _ _ _ hPf, by simp [testW, hfi], ?_⟩
  have e4 : bitSizeQ (hf.sc i) ≤ m + 1 := by rw [hfi]; exact SubC_bQ_nat_le m
  have e5 : bitSizeQ (hf.sc bnd) ≤ m + 1 := by rw [hfb]; exact SubC_bQ_nat_le m
  simp only [testW]
  have : m * K + (C + L.CW + 4 * m + 40) ≤ (m + 1) * (C + L.CW + 4 * m + 40) := by
    rw [hK]; ring_nf; omega
  omega

theorem SubC_testW_w (L : Lay) (g : HS) (x y : ℕ) (w' : ℕ) :
    { testW L g x y with w := w' } = { g with w := w' } := rfl

theorem SubC_ite {L : Lay} {O : Oracle} {x y : ℕ} {s t : St} (hx : x < 32) (hy : y < 32)
    (h : HS) (Q : HS → Prop) (C : ℕ)
    (hs : h.sc x < h.sc y → ∀ w' : ℕ, ∃ h', Runs L O s { h with w := w' } h' ∧ Q h' ∧ h'.w ≤ w' + C)
    (ht : ¬ h.sc x < h.sc y → ∀ w' : ℕ, ∃ h', Runs L O t { h with w := w' } h' ∧ Q h' ∧
      h'.w ≤ w' + C) :
    ∃ h', Runs L O (.ite x y s t) h h' ∧ Q h' ∧
      h'.w ≤ h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)) + C := by
  by_cases hc : h.sc x < h.sc y
  · obtain ⟨h', r, q, w⟩ := hs hc (h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)))
    exact ⟨h', Runs.ite_t hx hy hc r, q, w⟩
  · obtain ⟨h', r, q, w⟩ := ht hc (h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)))
    exact ⟨h', Runs.ite_f hx hy hc r, q, w⟩

theorem SubC_ifEq {L : Lay} {O : Oracle} {x y : ℕ} {s t : St} (hx : x < 32) (hy : y < 32)
    (h : HS) (Q : HS → Prop) (C : ℕ)
    (hs : h.sc x = h.sc y → ∀ w' : ℕ, ∃ h', Runs L O s { h with w := w' } h' ∧ Q h' ∧ h'.w ≤ w' + C)
    (ht : h.sc x ≠ h.sc y → ∀ w' : ℕ, ∃ h', Runs L O t { h with w := w' } h' ∧ Q h' ∧
      h'.w ≤ w' + C) :
    ∃ h', Runs L O (ifEq x y s t) h h' ∧ Q h' ∧
      h'.w ≤ h.w + 2 * (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)) + C := by
  unfold ifEq
  by_cases hc : h.sc x < h.sc y
  · obtain ⟨h', r, q, w⟩ := ht (ne_of_lt hc) (h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)))
    exact ⟨h', Runs.ite_t hx hy hc r, q, by omega⟩
  · by_cases hc2 : h.sc y < h.sc x
    · obtain ⟨h', r, q, w⟩ := ht (ne_of_gt hc2)
        (h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)) +
          (L.CW + bitSizeQ (h.sc y) + bitSizeQ (h.sc x)))
      exact ⟨h', Runs.ite_f hx hy hc (Runs.ite_t hy hx hc2 r), q, by omega⟩
    · have he : h.sc x = h.sc y := le_antisymm (not_lt.1 hc2) (not_lt.1 hc)
      obtain ⟨h', r, q, w⟩ := hs he
        (h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)) +
          (L.CW + bitSizeQ (h.sc y) + bitSizeQ (h.sc x)))
      exact ⟨h', Runs.ite_f hx hy hc (Runs.ite_f hy hx hc2 r), q, by omega⟩

theorem SubC_poly3 {n M CW a b c : ℕ} (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000) (ha : a ≤ 10)
    (hb : b ≤ 10) (hc : c ≤ 10000) :
    (n + 1) * (a * CW + b * n + c) ≤ (M + 1000) ^ 3 := by
  have h1 : n + 1 ≤ M + 1000 := by omega
  have h2 : a * CW + b * n + c ≤ (M + 1000) ^ 2 := by
    have : a * CW ≤ 10 * (100 * M + 1000) := Nat.mul_le_mul ha hCW
    have : b * n ≤ 10 * M := Nat.mul_le_mul hb hn
    nlinarith
  calc (n + 1) * (a * CW + b * n + c) ≤ (M + 1000) * (M + 1000) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (M + 1000) ^ 3 := by ring

theorem SubC_SetArr_nat {n : ℕ} {h : HS} {o : ℕ} {S : Finset (Fin n)} (hS : SetArr h o S)
    (m : ℕ) (hm : m < n) : h.ar o m = if (⟨m, hm⟩ : Fin n) ∈ S then 1 else 0 := hS ⟨m, hm⟩

theorem SubC_SetArr_bQ {n : ℕ} {h : HS} {o : ℕ} {S : Finset (Fin n)} (hS : SetArr h o S)
    (m : ℕ) (hm : m < n) : bitSizeQ (h.ar o m) ≤ 2 := by
  rw [SubC_SetArr_nat hS m hm]; exact SubC_bQ_ind _

theorem copyArr_spec (L : Lay) (O : Oracle) {n : ℕ} (h : HS) (hc : Ctx L n h) (o1 o2 : ℕ)
    (ho1 : o1 < 16) (ho2 : o2 < 16) (S : Finset (Fin n)) (hS : SetArr h o1 S)
    (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) :
    ∃ h', Runs L O (copyArr o1 o2) h h' ∧ SetArr h' o2 S ∧ Frame h h' [rE, rT1] [o2] ∧
      h'.qb = h.qb ∧ h'.rb = h.rb ∧ h'.w ≤ h.w + (M + 1000) ^ 3 := by
  have hN := hc.hN
  let P : ℕ → HS → Prop := fun m g =>
    (∀ j, j ≠ rE → j ≠ rT1 → g.sc j = h.sc j) ∧ (∀ o, o ≠ o2 → g.ar o = h.ar o) ∧
    (∀ e, e < m → g.ar o2 e = h.ar o1 e) ∧ (∀ e, m ≤ e → g.ar o2 e = h.ar o2 e) ∧
    g.qb = h.qb ∧ g.rb = h.rb ∧ g.out = h.out ∧ g.olen = h.olen
  have key := SubC_forUp (L := L) (O := O) (i := rE) (bnd := rN)
    (body := .seq (.ld rT1 o1 rE) (.st o2 rE rT1)) (by decide) (by decide) (by decide) (by decide)
    n (2 * L.CW + 4) P (fun m g w' hP => hP) h hc.h1 hc.hn
    ⟨fun j h1 _ => by simp [upd, h1], fun o _ => rfl, fun e he => absurd he (Nat.not_lt_zero _),
      fun e _ => rfl, rfl, rfl, rfl, rfl⟩ ?_
  · obtain ⟨hf, hr, hP, -, hw⟩ := key
    refine ⟨hf, hr, ?_, ⟨fun j hj => hP.1 j (by simp at hj; exact hj.1) (by simp at hj; exact hj.2),
      fun o ho => hP.2.1 o (by simpa using ho), hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2⟩,
      hP.2.2.2.2.1, hP.2.2.2.2.2.1, ?_⟩
    · intro e; rw [hP.2.2.1 e e.2]; exact hS e
    · have := SubC_poly3 (a := 3) (b := 4) (c := 44) hM hCW (by norm_num) (by norm_num)
        (by norm_num)
      have e : (n + 1) * (2 * L.CW + 4 + L.CW + 4 * n + 40) = (n + 1) * (3 * L.CW + 4 * n + 44) := by
        ring
      omega
  · intro m hm g hPg hgi hgb hg1
    have hmN : m < L.N := by omega
    have hrd : g.ar o1 m = h.ar o1 m := by
      by_cases ho : o1 = o2
      · subst ho; exact hPg.2.2.2.1 m le_rfl
      · rw [hPg.2.1 o1 ho]
    refine ⟨_, Runs.seq (SubC_r_ld (by decide) ho1 (by decide) g m hgi hmN)
      (SubC_r_st (by decide) ho2 (by decide) _ m (by simp [upd, hgi]) hmN), ?_, ?_, ?_, ?_, ?_⟩
    · have := SubC_SetArr_bQ hS m hm
      simp only [upd, if_true]; rw [hrd]; omega
    · simp [upd, hgi]
    · simp [upd, hgb]
    · simp [upd, hg1]
    · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hPg
      refine ⟨fun j h1 h2 => by simp [upd, h1, h2, p1 j h1 h2], fun o ho => ?_, fun e he => ?_,
        fun e he => ?_, p5, p6, p7, p8⟩
      · funext j; simp [upd2, ho, p2 o ho]
      · simp only [upd2, upd, if_true]
        by_cases hem : e = m
        · subst hem; simp [hrd]
        · simp [hem, p3 e (by omega)]
      · simp only [upd2]
        have : e ≠ m := by omega
        simp [this, p4 e (by omega)]

theorem zeroArr_spec (L : Lay) (O : Oracle) {n : ℕ} (h : HS) (hc : Ctx L n h) (o : ℕ)
    (ho : o < 16) (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) :
    ∃ h', Runs L O (zeroArr o) h h' ∧ SetArr h' o (∅ : Finset (Fin n)) ∧ Frame h h' [rE] [o] ∧
      h'.qb = h.qb ∧ h'.rb = h.rb ∧ h'.w ≤ h.w + (M + 1000) ^ 3 := by
  have hN := hc.hN
  let P : ℕ → HS → Prop := fun m g =>
    (∀ j, j ≠ rE → g.sc j = h.sc j) ∧ (∀ o', o' ≠ o → g.ar o' = h.ar o') ∧
    (∀ e, e < m → g.ar o e = 0) ∧
    g.qb = h.qb ∧ g.rb = h.rb ∧ g.out = h.out ∧ g.olen = h.olen
  have key := SubC_forUp (L := L) (O := O) (i := rE) (bnd := rN)
    (body := .st o rE rZERO) (by decide) (by decide) (by decide) (by decide)
    n (L.CW + 1) P (fun m g w' hP => hP) h hc.h1 hc.hn
    ⟨fun j h1 => by simp [upd, h1], fun o _ => rfl, fun e he => absurd he (Nat.not_lt_zero _),
      rfl, rfl, rfl, rfl⟩ ?_
  · obtain ⟨hf, hr, hP, -, hw⟩ := key
    refine ⟨hf, hr, ?_, ⟨fun j hj => hP.1 j (by simpa using hj),
      fun o' ho' => hP.2.1 o' (by simpa using ho'), hP.2.2.2.2.2.1, hP.2.2.2.2.2.2⟩,
      hP.2.2.2.1, hP.2.2.2.2.1, ?_⟩
    · intro e; rw [hP.2.2.1 e e.2]; simp
    · have := SubC_poly3 (a := 2) (b := 4) (c := 41) hM hCW (by norm_num) (by norm_num)
        (by norm_num)
      have e : (n + 1) * (L.CW + 1 + L.CW + 4 * n + 40) = (n + 1) * (2 * L.CW + 4 * n + 41) := by
        ring
      omega
  · intro m hm g hPg hgi hgb hg1
    have hmN : m < L.N := by omega
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hPg
    have hz : g.sc rZERO = 0 := by rw [p1 rZERO (by decide)]; exact hc.h0
    refine ⟨_, SubC_r_st (by decide) ho (by decide) g m hgi hmN, ?_, ?_, ?_, ?_, ?_⟩
    · simp only; rw [hz, SubC_bQ0]
    · simp [upd, hgi]
    · simp [upd, hgb]
    · simp [upd, hg1]
    · refine ⟨fun j h1 => by simp [upd, h1, p1 j h1], fun o' ho' => ?_, fun e he => ?_,
        p4, p5, p6, p7⟩
      · funext j; simp [upd2, ho', p2 o' ho']
      · simp only [upd2]
        by_cases hem : e = m
        · subst hem; simp [hz]
        · simp [hem, p3 e (by omega)]

theorem SubC_bQ_ind' (P : Prop) [Decidable P] : bitSizeQ (if P then (1 : ℚ) else 0) ≤ 2 := by
  split_ifs <;> simp [bitSizeQ]

theorem SubC_encSet_getD {n : ℕ} (S : Finset (Fin n)) (m : ℕ) (hm : m < n) :
    (encSet S).getD m 0 = if (⟨m, hm⟩ : Fin n) ∈ S then 1 else 0 := by
  unfold encSet
  rw [List.getD_eq_getElem _ _ (by simpa using hm)]
  simp

theorem SubC_encSet_length {n : ℕ} (S : Finset (Fin n)) : (encSet S).length = n := by
  simp [encSet]

theorem SubC_listBits_enc {n : ℕ} (S : Finset (Fin n)) : listBits (encSet S) ≤ 3 * n := by
  unfold listBits
  rw [SubC_encSet_length]
  have : ((encSet S).map bitSizeQ).sum ≤ ((encSet S).map bitSizeQ).length * 2 := by
    apply List.sum_le_card_nsmul
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    unfold encSet at hq
    simp only [List.mem_ofFn] at hq
    obtain ⟨e, rfl⟩ := hq
    exact SubC_bQ_ind' _
  simp [SubC_encSet_length] at this
  omega

theorem SubC_qList2 {n : ℕ} (g : HS) (a b : ℚ) (S : Finset (Fin n)) (h0 : g.qb 0 = a)
    (h1 : g.qb 1 = b) (hS : ∀ e : Fin n, g.qb (2 + e) = if e ∈ S then 1 else 0) :
    qList g (n + 2) = a :: b :: encSet S := by
  unfold qList encSet
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    match i with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | j + 2 =>
      simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ, List.getElem_ofFn]
      have hj : j < n := by simp at hi1; omega
      have := hS ⟨j, hj⟩
      simp only at this
      rw [show j + 2 = 2 + j by omega, this]

theorem SubC_qList1 {n : ℕ} (g : HS) (a : ℚ) (S : Finset (Fin n)) (h0 : g.qb 0 = a)
    (hS : ∀ e : Fin n, g.qb (e + 1) = if e ∈ S then 1 else 0) :
    qList g (n + 1) = a :: encSet S := by
  unfold qList encSet
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    match i with
    | 0 => simpa using h0
    | j + 1 =>
      simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ, List.getElem_ofFn]
      have hj : j < n := by simp at hi1; omega
      exact hS ⟨j, hj⟩

theorem SubC_ansBuf_enc {n : ℕ} (g : HS) (S : Finset (Fin n)) (m : ℕ) (hm : m < n) :
    ansBuf g (encSet S) (m + 1) = if (⟨m, hm⟩ : Fin n) ∈ S then 1 else 0 := by
  unfold ansBuf
  rw [SubC_encSet_length, if_pos (by omega)]
  exact SubC_encSet_getD S m hm

theorem SubC_ansBuf_one (g : HS) (r : ℚ) : ansBuf g [r] 1 = r := by
  simp [ansBuf]

theorem SubC_listBits_cons (a : ℚ) (l : List ℚ) : listBits (a :: l) = listBits l + 1 + bitSizeQ a := by
  simp [listBits]; ring

theorem SubC_listBits_single (r : ℚ) : listBits [r] = 1 + bitSizeQ r := by
  simp [listBits]

theorem SubC_one_le_pow (X k : ℕ) (hX : 1 ≤ X) : 1 ≤ X ^ k := Nat.one_le_pow _ _ hX

theorem SubC_absorb {X c : ℕ} (k : ℕ) (hX : 1000 ≤ X) (hc : c ≤ 1000) : c * X ^ k ≤ X ^ (k + 1) := by
  rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

theorem SubC_pow_le {X a b : ℕ} (hX : 1 ≤ X) (hab : a ≤ b) : X ^ a ≤ X ^ b :=
  Nat.pow_le_pow_right hX hab

theorem SubC_lin_le2 (M : ℕ) : 100 * M + 1104 ≤ (M + 1000) ^ 2 := by nlinarith

theorem SubC_lin_le5 (M : ℕ) : 100 * M + 1104 ≤ (M + 1000) ^ 5 :=
  (SubC_lin_le2 M).trans (SubC_pow_le (by omega) (by norm_num))

theorem price_spec (L : Lay) (O : Oracle) {n : ℕ} (h : HS) (hc : Ctx L n h) (cd : Bool)
    (κ t : ℚ) (hMD : h.sc rMD = if cd then 1 else 0) (hκ : h.sc rKAP = κ) (ht : h.sc rTT = t)
    (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hκb : bitSizeQ κ ≤ (M + 1000) ^ 5) (htb : bitSizeQ t ≤ (M + 1000) ^ 5) :
    ∃ h', Runs L O price h h' ∧ h'.sc rPR = priceF cd κ t ∧ Frame h h' [rT1, rPR] [] ∧
      h'.qb = h.qb ∧ h'.rb = h.rb ∧ bitSizeQ (h'.sc rPR) ≤ (M + 1000) ^ 6 ∧
      h'.w ≤ h.w + (M + 1000) ^ 6 := by
  set B5 := (M + 1000) ^ 5 with hB5
  have h1 := hc.h1
  have h0 := hc.h0
  obtain ⟨h', hr, hQ, hw⟩ := SubC_ite (L := L) (O := O) (x := rMD) (y := rONE)
    (s := .add rPR rTT rZERO) (t := seqs [.sub rT1 rONE rTT, .div rPR rKAP rT1])
    (by decide) (by decide) h
    (fun h' => h'.sc rPR = priceF cd κ t ∧ Frame h h' [rT1, rPR] [] ∧
      h'.qb = h.qb ∧ h'.rb = h.rb ∧ bitSizeQ (h'.sc rPR) ≤ 3 * B5 + 5) (10 * B5 + 100)
    (fun hlt w' => by
      have hcd : cd = false := by
        cases cd
        · rfl
        · simp [hMD, h1] at hlt
      subst hcd
      refine ⟨_, SubC_r_add (by decide) (by decide) (by decide) _, ?_, ?_⟩
      · refine ⟨by simp [upd, ht, h0, priceF], ⟨fun j hj => ?_, fun _ _ => rfl, rfl, rfl⟩, rfl, rfl,
          ?_⟩
        · simp at hj; simp [upd, hj.2]
        · simp [upd, ht, h0]; omega
      · simp only [upd, if_true]; simp only [ht, h0, add_zero, SubC_bQ0]; omega)
    (fun hlt w' => by
      have hcd : cd = true := by
        cases cd
        · simp [hMD, h1] at hlt
        · rfl
      subst hcd
      have e1 := SubC_bQ_sub 1 t
      have e2 := SubC_bQ_div κ (1 - t)
      rw [SubC_bQ1] at e1
      refine ⟨_, Runs.seq (SubC_r_sub (by decide) (by decide) (by decide) _)
        (SubC_r_div (by decide) (by decide) (by decide) _), ?_, ?_⟩
      · refine ⟨by simp [upd, ht, h1, hκ, priceF], ⟨fun j hj => ?_, fun _ _ => rfl, rfl, rfl⟩, rfl,
          rfl, ?_⟩
        · simp at hj; simp [upd, hj.1, hj.2]
        · simp [upd, ht, h1, hκ]; omega
      · simp only [upd, if_true]; simp only [ht, h1, hκ, SubC_bQ1]
        simp; omega)
  refine ⟨h', hr, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, ?_, ?_⟩
  · have := SubC_one_le_pow (M + 1000) 5 (by omega)
    have : 8 * (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := SubC_absorb 5 (by omega) (by norm_num)
    omega
  · have e1 : bitSizeQ (h.sc rMD) ≤ 2 := by rw [hMD]; split_ifs <;> simp [SubC_bQ0, SubC_bQ1]
    have e2 : bitSizeQ (h.sc rONE) = 2 := by rw [h1, SubC_bQ1]
    have := SubC_lin_le5 M
    have : 12 * (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := SubC_absorb 5 (by omega) (by norm_num)
    omega

theorem SubC_Runs_seq_inv {L : Lay} {O : Oracle} {a b : St} {h h' : HS}
    (H : Runs L O (.seq a b) h h') : ∃ hm, Runs L O a h hm ∧ Runs L O b hm h' := by
  obtain ⟨f, e⟩ := H
  cases f with
  | zero => simp [exe] at e
  | succ f =>
    rw [exe_seq] at e
    cases h1 : exe L O f a h with
    | none => rw [h1] at e; simp at e
    | some hm =>
      rw [h1] at e; simp only [Option.bind_some] at e
      exact ⟨hm, ⟨f, h1⟩, ⟨f, e⟩⟩

theorem SubC_Runs_assoc {L : Lay} {O : Oracle} {a b c : St} {h h' : HS}
    (H : Runs L O (.seq (.seq a b) c) h h') : Runs L O (.seq a (.seq b c)) h h' := by
  obtain ⟨hm, r1, r2⟩ := SubC_Runs_seq_inv H
  obtain ⟨hm2, r3, r4⟩ := SubC_Runs_seq_inv r1
  exact Runs.seq r3 (Runs.seq r4 r2)

theorem SubC_Runs_assoc_in {L : Lay} {O : Oracle} {a b c d : St} {h h' : HS}
    (H : Runs L O (.seq c (.seq (.seq a b) d)) h h') : Runs L O (.seq c (.seq a (.seq b d))) h h' := by
  obtain ⟨hm, r1, r2⟩ := SubC_Runs_seq_inv H
  exact Runs.seq r1 (SubC_Runs_assoc r2)

theorem SubC_demq_p1 (L : Lay) (O : Oracle) {n : ℕ} (h : HS) (hc : Ctx L n h) :
    ∃ hB, Runs L O (.seq (.qst rZERO rZERO) (.qst rONE rPR)) h hB ∧ hB.sc = h.sc ∧
      hB.ar = h.ar ∧ hB.qb 0 = 0 ∧ hB.qb 1 = h.sc rPR ∧ hB.rb = h.rb ∧ hB.out = h.out ∧
      hB.olen = h.olen ∧ hB.w = h.w + (2 * L.CW + 1 + bitSizeQ (h.sc rPR)) := by
  have hN := hc.hN
  refine ⟨_, Runs.seq (SubC_r_qst (by decide) (by decide) h 0 (by rw [hc.h0]; simp) (by omega))
    (SubC_r_qst (by decide) (by decide) _ 1 (by simp [hc.h1]) (by omega)), rfl, rfl, ?_, ?_, rfl,
    rfl, rfl, ?_⟩
  · simp [upd, hc.h0]
  · simp [upd]
  · simp only [hc.h0, SubC_bQ0]; ring

theorem SubC_demq_p2 (L : Lay) (O : Oracle) {n : ℕ} (h hB : HS) (hc : Ctx L n h)
    (A : Finset (Fin n)) (hA : SetArr h aSA A) (M : ℕ) (hM : n ≤ M)
    (hCW : L.CW ≤ 100 * M + 1000)
    (b1 : hB.sc = h.sc) (b2 : hB.ar = h.ar) (b3 : hB.qb 0 = 0) (b4 : hB.qb 1 = h.sc rPR)
    (b5 : hB.rb = h.rb) (b6 : hB.out = h.out) (b7 : hB.olen = h.olen) :
    ∃ hC, Runs L O (forUp rE rN (seqs [.ld rT1 aSA rE, .const rT2 2, .add rT2 rT2 rE,
      .qst rT2 rT1])) hB hC ∧
      (∀ j, j ≠ rE → j ≠ rT1 → j ≠ rT2 → hC.sc j = h.sc j) ∧ hC.ar = h.ar ∧
      qList hC (n + 2) = 0 :: h.sc rPR :: encSet A ∧ hC.rb = h.rb ∧ hC.out = h.out ∧
      hC.olen = h.olen ∧ hC.w ≤ hB.w + (M + 1000) ^ 3 := by
  have hN := hc.hN
  let P2 : ℕ → HS → Prop := fun m g =>
    (∀ j, j ≠ rE → j ≠ rT1 → j ≠ rT2 → g.sc j = h.sc j) ∧ g.ar = h.ar ∧ g.qb 0 = 0 ∧
    g.qb 1 = h.sc rPR ∧ (∀ e, e < m → g.qb (2 + e) = h.ar aSA e) ∧ g.rb = h.rb ∧
    g.out = h.out ∧ g.olen = h.olen
  have key2 := SubC_forUp (L := L) (O := O) (i := rE) (bnd := rN)
    (body := seqs [.ld rT1 aSA rE, .const rT2 2, .add rT2 rT2 rE, .qst rT2 rT1])
    (by decide) (by decide) (by decide) (by decide) n (2 * L.CW + 2 * n + 60) P2
    (fun m g w' hP => hP) hB (by simp [b1, hc.h1]) (by simp [b1, hc.hn])
    ⟨fun j hj _ _ => by simp [b1, upd, hj], b2, b3, b4,
      fun e he => absurd he (Nat.not_lt_zero _), b5, b6, b7⟩ ?_
  · obtain ⟨hC, rC, ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩, -, hCw⟩ := key2
    refine ⟨hC, rC, c1, c2, SubC_qList2 hC 0 _ A c3 c4 (fun e => by rw [c5 e e.2]; exact hA e),
      c6, c7, c8, ?_⟩
    have := SubC_poly3 (a := 3) (b := 6) (c := 100) hM hCW (by norm_num) (by norm_num)
      (by norm_num)
    have e : (n + 1) * (2 * L.CW + 2 * n + 60 + L.CW + 4 * n + 40) =
      (n + 1) * (3 * L.CW + 6 * n + 100) := by ring
    omega
  · intro m hm g hPg hgi hgb hg1
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hPg
    have hmN : m < L.N := by omega
    refine ⟨_, Runs.seq (SubC_r_ld (by decide) (by decide) (by decide) g m hgi hmN)
      (Runs.seq (SubC_r_const 2 (by decide) _) (Runs.seq (SubC_r_add (by decide) (by decide)
        (by decide) _) (SubC_r_qst (by decide) (by decide) _ (2 + m) ?_ (by omega)))),
      ?_, ?_, ?_, ?_, ?_⟩
    · simp [upd, hgi]
    · have e1 := SubC_SetArr_bQ hA m hm
      have e2 := SubC_bQ_nat_le m
      have e3 := SubC_bQ_nat_le (2 + m)
      have e4 : (2 : ℚ) + m = ((2 + m : ℕ) : ℚ) := by push_cast; ring
      simp only [upd, if_true, p2, hgi, e4, SubC_bQ2,
        show ¬ (rT2 = rT1) by decide, show ¬ (rE = rT2) by decide,
        show ¬ (rE = rT1) by decide, show ¬ (rT1 = rT2) by decide, if_false]
      omega
    · simp [upd, hgi]
    · simp [upd, hgb]
    · simp [upd, hg1]
    · refine ⟨fun j hj1 hj2 hj3 => by simp [upd, hj1, hj2, hj3, p1 j hj1 hj2 hj3], p2,
        by simp [upd, p3]; omega, by simp [upd, p4]; omega, fun e he => ?_, p6, p7, p8⟩
      simp only [upd]
      by_cases hem : e = m
      · subst hem; simp [p2, hgi]
      · have : ¬ ((2 : ℕ) + e = 2 + m) := by omega
        simp only [hgi]
        rw [if_neg (by push_cast; intro hh; apply this; exact_mod_cast hh)]
        exact p5 e (by omega)

theorem SubC_demq_p3 (L : Lay) (O : Oracle) {n : ℕ} (h hC : HS) (hc : Ctx L n h)
    (A D : Finset (Fin n)) (hD : O (0 :: h.sc rPR :: encSet A) = encSet D)
    (c1 : ∀ j, j ≠ rE → j ≠ rT1 → j ≠ rT2 → hC.sc j = h.sc j)
    (hq : qList hC (n + 2) = 0 :: h.sc rPR :: encSet A) :
    ∃ hD', Runs L O (.seq (.const rT2 2) (.seq (.add rT2 rT2 rN) (.query rT2))) hC hD' ∧
      (∀ j, j ≠ rE → j ≠ rT1 → j ≠ rT2 → hD'.sc j = h.sc j) ∧ hD'.ar = hC.ar ∧
      (∀ m (hm : m < n), hD'.rb (m + 1) = if (⟨m, hm⟩ : Fin n) ∈ D then 1 else 0) ∧
      hD'.out = hC.out ∧ hD'.olen = hC.olen ∧
      hD'.w ≤ hC.w + (2 * L.CW + 9 * n + 60 + bitSizeQ (h.sc rPR)) := by
  have hN := hc.hN
  have hn2 : (upd hC.sc rT2 2 rT2 + upd hC.sc rT2 2 rN) = ((n + 2 : ℕ) : ℚ) := by
    simp [upd, c1 rN (by decide) (by decide) (by decide), hc.hn]; ring
  refine ⟨_, Runs.seq (SubC_r_const 2 (by decide) hC) (Runs.seq (SubC_r_add (by decide)
    (by decide) (by decide) _) (SubC_r_query (by decide) _ (n + 2) ?_ (by omega))), ?_, rfl, ?_,
    rfl, rfl, ?_⟩
  · simp only [upd, if_true]; exact hn2
  · intro j h1 h2 h3; simp [upd, h3, c1 j h1 h2 h3]
  · intro m hm
    unfold qList at hq ⊢
    simp only
    rw [hq, hD]
    exact SubC_ansBuf_enc _ D m hm
  · unfold qList at hq ⊢
    simp only [upd, if_true] at hn2 ⊢
    rw [hq, hD, hn2]
    have e1 := SubC_listBits_enc A
    have e2 := SubC_listBits_enc D
    have e3 := SubC_bQ_nat_le (n + 2)
    have e4 := SubC_bQ_nat_le n
    simp only [SubC_listBits_cons, SubC_bQ0, SubC_bQ2, show ¬ (rN = rT2) by decide, if_false,
      c1 rN (by decide) (by decide) (by decide), hc.hn]
    omega

theorem SubC_demq_p4 (L : Lay) (O : Oracle) {n : ℕ} (h hD' : HS) (hc : Ctx L n h)
    (D : Finset (Fin n)) (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (d1 : ∀ j, j ≠ rE → j ≠ rT1 → j ≠ rT2 → hD'.sc j = h.sc j)
    (d3 : ∀ m (hm : m < n), hD'.rb (m + 1) = if (⟨m, hm⟩ : Fin n) ∈ D then 1 else 0) :
    ∃ hE, Runs L O (forUp rE rN (seqs [.add rT2 rE rONE, .rld rT1 rT2, .st aDD rE rT1])) hD' hE ∧
      (∀ j, j ≠ rE → j ≠ rT1 → j ≠ rT2 → hE.sc j = h.sc j) ∧
      (∀ o, o ≠ aDD → hE.ar o = hD'.ar o) ∧ SetArr hE aDD D ∧ hE.out = hD'.out ∧
      hE.olen = hD'.olen ∧ hE.w ≤ hD'.w + (M + 1000) ^ 3 := by
  have hN := hc.hN
  let P : ℕ → HS → Prop := fun m g =>
    (∀ j, j ≠ rE → j ≠ rT1 → j ≠ rT2 → g.sc j = h.sc j) ∧ (∀ o, o ≠ aDD → g.ar o = hD'.ar o) ∧
    (∀ e (he : e < m) (hen : e < n), g.ar aDD e = if (⟨e, hen⟩ : Fin n) ∈ D then 1 else 0) ∧
    g.rb = hD'.rb ∧ g.out = hD'.out ∧ g.olen = hD'.olen
  have key := SubC_forUp (L := L) (O := O) (i := rE) (bnd := rN)
    (body := seqs [.add rT2 rE rONE, .rld rT1 rT2, .st aDD rE rT1])
    (by decide) (by decide) (by decide) (by decide) n (2 * L.CW + 2 * n + 40) P
    (fun m g w' hP => hP) hD' (by simp [d1, hc.h1]) (by simp [d1, hc.hn])
    ⟨fun j hj h2 h3 => by simp [upd, hj, d1 j hj h2 h3], fun o _ => rfl,
      fun e he => absurd he (Nat.not_lt_zero _), rfl, rfl, rfl⟩ ?_
  · obtain ⟨hE, rE', ⟨p1, p2, p3, p4, p5, p6⟩, -, hw⟩ := key
    refine ⟨hE, rE', p1, p2, fun e => p3 e e.2 e.2, p5, p6, ?_⟩
    have := SubC_poly3 (a := 3) (b := 6) (c := 80) hM hCW (by norm_num) (by norm_num)
      (by norm_num)
    have e : (n + 1) * (2 * L.CW + 2 * n + 40 + L.CW + 4 * n + 40) =
      (n + 1) * (3 * L.CW + 6 * n + 80) := by ring
    omega
  · intro m hm g hPg hgi hgb hg1
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hPg
    have hmN : m + 1 < L.N := by omega
    have hv : g.rb (m + 1) = if (⟨m, hm⟩ : Fin n) ∈ D then 1 else 0 := by rw [p4]; exact d3 m hm
    refine ⟨_, Runs.seq (SubC_r_add (by decide) (by decide) (by decide) g)
      (Runs.seq (SubC_r_rld (by decide) (by decide) _ (m + 1) ?_ hmN)
        (SubC_r_st (by decide) (by decide) (by decide) _ m ?_ (by omega))), ?_, ?_, ?_, ?_, ?_⟩
    · simp [upd, hgi, hg1]
    · simp [upd, hgi]
    · have e1 : bitSizeQ (g.rb (m + 1)) ≤ 2 := by rw [hv]; exact SubC_bQ_ind _
      have e2 := SubC_bQ_nat_le m
      have e3 := SubC_bQ_nat_le (m + 1)
      push_cast at e3
      simp only [upd, if_true, hgi, hg1, SubC_bQ1,
        show ¬ (rT1 = rT2) by decide, if_false]
      omega
    · simp [upd, hgi]
    · simp [upd, hgb]
    · simp [upd, hg1]
    · refine ⟨fun j hj1 hj2 hj3 => by simp [upd, hj1, hj2, hj3, p1 j hj1 hj2 hj3],
        fun o ho => ?_, fun e he hen => ?_, p4, p5, p6⟩
      · funext j; simp [upd2, ho, p2 o ho]
      · simp only [upd2, upd, if_true]
        by_cases hem : e = m
        · subst hem; simp [hv]
        · simp only [hem, and_false, if_false, if_true]
          exact p3 e (by omega) hen

theorem demq_spec (L : Lay) (O : Oracle) {n : ℕ} (h : HS) (hc : Ctx L n h)
    (A D : Finset (Fin n)) (hA : SetArr h aSA A) (hD : O (0 :: h.sc rPR :: encSet A) = encSet D)
    (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hp : bitSizeQ (h.sc rPR) ≤ (M + 1000) ^ 6) :
    ∃ h', Runs L O demq h h' ∧ SetArr h' aDD D ∧ Frame h h' [rE, rT1, rT2] [aDD] ∧
      h'.w ≤ h.w + (M + 1000) ^ 7 := by
  obtain ⟨hB, rB, b1, b2, b3, b4, b5, b6, b7, b8⟩ := SubC_demq_p1 L O h hc
  obtain ⟨hC, rC, c1, c2, c3, c4, c5, c6, c7⟩ :=
    SubC_demq_p2 L O h hB hc A hA M hM hCW b1 b2 b3 b4 b5 b6 b7
  obtain ⟨hD', rD, d1, d2, d3, d4, d5, d6⟩ := SubC_demq_p3 L O h hC hc A D hD c1 c3
  obtain ⟨hE, rE', e1, e2, e3, e4, e5, e6⟩ := SubC_demq_p4 L O h hD' hc D M hM hCW d1 d3
  refine ⟨hE, SubC_Runs_assoc (Runs.seq rB (Runs.seq rC (SubC_Runs_assoc_in
    (SubC_Runs_assoc (Runs.seq rD rE'))))), e3, ⟨fun j hj => ?_, fun o ho => ?_, ?_, ?_⟩, ?_⟩
  · simp at hj; exact e1 j hj.1 hj.2.1 hj.2.2
  · simp at ho; rw [e2 o ho, d2, c2]
  · rw [e4, d4, c5]
  · rw [e5, d5, c6]
  · have hX := SubC_lin_le2 M
    have h3 : (M + 1000) ^ 3 ≤ (M + 1000) ^ 6 := SubC_pow_le (by omega) (by norm_num)
    have h2 : (M + 1000) ^ 2 ≤ (M + 1000) ^ 6 := SubC_pow_le (by omega) (by norm_num)
    have h7 : 12 * (M + 1000) ^ 6 ≤ (M + 1000) ^ 7 := SubC_absorb 6 (by omega) (by norm_num)
    omega

theorem SubC_poly3M {n M CW a b c : ℕ} (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000) (ha : a ≤ 10)
    (hb : b ≤ 500) (hc : c ≤ 100000) :
    (n + 1) * (a * CW + b * M + c) ≤ (M + 1000) ^ 3 := by
  have h1 : n + 1 ≤ M + 1000 := by omega
  have h2 : a * CW + b * M + c ≤ (M + 1000) ^ 2 := by
    have : a * CW ≤ 10 * (100 * M + 1000) := Nat.mul_le_mul ha hCW
    have : b * M ≤ 500 * M := Nat.mul_le_mul hb le_rfl
    nlinarith
  calc (n + 1) * (a * CW + b * M + c) ≤ (M + 1000) * (M + 1000) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (M + 1000) ^ 3 := by ring

theorem SubC_evalV_p2 (L : Lay) (O : Oracle) {n : ℕ} (h hB : HS) (hc : Ctx L n h) (o : ℕ)
    (ho : o < 16) (D : Finset (Fin n)) (hD : SetArr h o D)
    (b1 : hB.sc = h.sc) (b2 : hB.ar = h.ar) (b3 : hB.qb 0 = 1)
    (b5 : hB.rb = h.rb) (b6 : hB.out = h.out) (b7 : hB.olen = h.olen) :
    ∃ hC, Runs L O (forUp rE rN (seqs [.ld rT1 o rE, .add rT2 rE rONE, .qst rT2 rT1])) hB hC ∧
      (∀ j, j ≠ rE → j ≠ rT1 → j ≠ rT2 → hC.sc j = h.sc j) ∧ hC.ar = h.ar ∧
      qList hC (n + 1) = 1 :: encSet D ∧ hC.rb = h.rb ∧ hC.out = h.out ∧
      hC.olen = h.olen ∧ hC.w ≤ hB.w + (n + 1) * (3 * L.CW + 6 * n + 80) := by
  have hN := hc.hN
  let P2 : ℕ → HS → Prop := fun m g =>
    (∀ j, j ≠ rE → j ≠ rT1 → j ≠ rT2 → g.sc j = h.sc j) ∧ g.ar = h.ar ∧ g.qb 0 = 1 ∧
    (∀ e, e < m → g.qb (e + 1) = h.ar o e) ∧ g.rb = h.rb ∧
    g.out = h.out ∧ g.olen = h.olen
  have key2 := SubC_forUp (L := L) (O := O) (i := rE) (bnd := rN)
    (body := seqs [.ld rT1 o rE, .add rT2 rE rONE, .qst rT2 rT1])
    (by decide) (by decide) (by decide) (by decide) n (2 * L.CW + 2 * n + 40) P2
    (fun m g w' hP => hP) hB (by simp [b1, hc.h1]) (by simp [b1, hc.hn])
    ⟨fun j hj _ _ => by simp [b1, upd, hj], b2, b3,
      fun e he => absurd he (Nat.not_lt_zero _), b5, b6, b7⟩ ?_
  · obtain ⟨hC, rC, ⟨c1, c2, c3, c5, c6, c7, c8⟩, -, hCw⟩ := key2
    refine ⟨hC, rC, c1, c2, SubC_qList1 hC 1 D c3 (fun e => by rw [c5 e e.2]; exact hD e),
      c6, c7, c8, ?_⟩
    have e : (n + 1) * (2 * L.CW + 2 * n + 40 + L.CW + 4 * n + 40) =
      (n + 1) * (3 * L.CW + 6 * n + 80) := by ring
    omega
  · intro m hm g hPg hgi hgb hg1
    obtain ⟨p1, p2, p3, p5, p6, p7, p8⟩ := hPg
    have hmN : m + 1 < L.N := by omega
    refine ⟨_, Runs.seq (SubC_r_ld (by decide) ho (by decide) g m hgi (by omega))
      (Runs.seq (SubC_r_add (by decide) (by decide) (by decide) _)
        (SubC_r_qst (by decide) (by decide) _ (m + 1) ?_ hmN)),
      ?_, ?_, ?_, ?_, ?_⟩
    · simp [upd, hgi, hg1]
    · have e1 := SubC_SetArr_bQ hD m hm
      have e2 := SubC_bQ_nat_le m
      have e3 := SubC_bQ_nat_le (m + 1)
      push_cast at e3
      simp only [upd, if_true, p2, hgi, hg1, SubC_bQ1,
        show ¬ (rT2 = rT1) by decide, show ¬ (rE = rT2) by decide,
        show ¬ (rE = rT1) by decide, show ¬ (rT1 = rT2) by decide, if_false,
        show ¬ (rONE = rT1) by decide]
      omega
    · simp [upd, hgi]
    · simp [upd, hgb]
    · simp [upd, hg1]
    · refine ⟨fun j hj1 hj2 hj3 => by simp [upd, hj1, hj2, hj3, p1 j hj1 hj2 hj3], p2,
        by simp [upd, p3], fun e he => ?_, p6, p7, p8⟩
      simp only [upd]
      by_cases hem : e = m
      · subst hem; simp [p2, hgi, hg1]
      · simp only [hgi, hg1]
        rw [if_neg (by omega)]
        exact p5 e (by omega)

theorem evalV_spec (L : Lay) (O : Oracle) {n : ℕ} (h : HS) (hc : Ctx L n h) (o : ℕ) (ho : o < 16)
    (D : Finset (Fin n)) (hD : SetArr h o D) (r : ℚ) (hr : O (1 :: encSet D) = [r])
    (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000) (hrb : bitSizeQ r ≤ M) :
    ∃ h', Runs L O (evalV o) h h' ∧ h'.sc rVD = r ∧ Frame h h' [rE, rT1, rT2, rVD] [] ∧
      h'.w ≤ h.w + (M + 1000) ^ 3 := by
  have hN := hc.hN
  obtain ⟨hB, rB, b1, b2, b3, b5, b6, b7, b8⟩ : ∃ hB, Runs L O (.qst rZERO rONE) h hB ∧
      hB.sc = h.sc ∧ hB.ar = h.ar ∧ hB.qb 0 = 1 ∧ hB.rb = h.rb ∧ hB.out = h.out ∧
      hB.olen = h.olen ∧ hB.w = h.w + (L.CW + 2) :=
    ⟨_, SubC_r_qst (by decide) (by decide) h 0 (by rw [hc.h0]; simp) (by omega), rfl, rfl,
      by simp [upd, hc.h1], rfl, rfl, rfl, by simp [hc.h1, SubC_bQ1]⟩
  obtain ⟨hC, rC, c1, c2, c3, c5, c6, c7, c8⟩ := SubC_evalV_p2 L O h hB hc o ho D hD b1 b2 b3 b5 b6 b7
  have hn1 : hC.sc rN + hC.sc rONE = ((n + 1 : ℕ) : ℚ) := by
    rw [c1 rN (by decide) (by decide) (by decide), c1 rONE (by decide) (by decide) (by decide),
      hc.hn, hc.h1]; push_cast; ring
  refine ⟨_, Runs.seq rB (Runs.seq rC (Runs.seq (SubC_r_add (by decide) (by decide) (by decide) hC)
    (Runs.seq (SubC_r_query (by decide) _ (n + 1) (by simpa [upd] using hn1) (by omega))
      (SubC_r_rld (by decide) (by decide) _ 1 ?_ (by omega))))), ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [upd, c1 rONE (by decide) (by decide) (by decide), hc.h1]
  · simp only [upd, if_true]
    unfold qList at c3 ⊢
    simp only
    rw [c3, hr]; exact SubC_ansBuf_one _ r
  · intro j hj; simp at hj
    simp [upd, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2, c1 j hj.1 hj.2.1 hj.2.2.1]
  · intro o' _; simp [c2]
  · simp [c6]
  · simp [c7]
  · unfold qList at c3 ⊢
    simp only [upd, if_true] at hn1 ⊢
    rw [c3, hr, hn1]
    have e1 := SubC_listBits_enc D
    have e3 := SubC_bQ_nat_le (n + 1)
    have e4 := SubC_bQ_nat_le n
    have hb1 : ansBuf { hC with sc := upd hC.sc rT2 (hC.sc rN + hC.sc rONE) } [r] 1 = r :=
      SubC_ansBuf_one _ r
    simp only [SubC_listBits_cons, SubC_listBits_single, SubC_bQ1, show ¬ (rN = rT2) by decide,
      show ¬ (rONE = rT2) by decide, if_false, c1 rN (by decide) (by decide) (by decide),
      c1 rONE (by decide) (by decide) (by decide), hc.hn, hc.h1]
    rw [SubC_ansBuf_one]
    have := SubC_poly3M (a := 6) (b := 16) (c := 300) hM hCW (by norm_num) (by norm_num)
      (by norm_num)
    have : (n + 1) * (3 * L.CW + 6 * n + 80) + (3 * L.CW + 8 * n + 2 * M + 100) ≤
        (n + 1) * (6 * L.CW + 16 * M + 300) := by
      have : (n + 1) * (3 * L.CW + 6 * n + 80) ≤ (n + 1) * (3 * L.CW + 6 * M + 80) :=
        Nat.mul_le_mul_left _ (by omega)
      have : 3 * L.CW + 8 * n + 2 * M + 100 ≤ (n + 1) * (3 * L.CW + 10 * M + 220) := by
        nlinarith
      have e : (n + 1) * (3 * L.CW + 6 * M + 80) + (n + 1) * (3 * L.CW + 10 * M + 220) =
          (n + 1) * (6 * L.CW + 16 * M + 300) := by ring
      omega
    have : listBits [] = 0 := rfl
    omega

def SubC_RB (q : ℚ) (A B : ℕ) : Prop :=
  ∃ a b : ℤ, b ≠ 0 ∧ q = (a : ℚ) / b ∧ a.natAbs < 2 ^ A ∧ b.natAbs < 2 ^ B

theorem SubC_RB_zero (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) : SubC_RB 0 A B :=
  ⟨0, 1, one_ne_zero, by simp, by simp,
    by simp only [Int.natAbs_one]; exact Nat.one_lt_two_pow (by omega)⟩

theorem SubC_RB_mono {q : ℚ} {A B A' B' : ℕ} (h : SubC_RB q A B) (hA : A ≤ A') (hB : B ≤ B') :
    SubC_RB q A' B' := by
  obtain ⟨a, b, hb, hq, ha, hbb⟩ := h
  exact ⟨a, b, hb, hq, lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hA),
    lt_of_lt_of_le hbb (Nat.pow_le_pow_right (by norm_num) hB)⟩

theorem SubC_RB_bQ {q : ℚ} {A B : ℕ} (h : SubC_RB q A B) : bitSizeQ q ≤ A + B := by
  obtain ⟨a, b, hb, rfl, ha, hbb⟩ := h
  exact SubC_bQ_frac a b hb A B ha hbb

theorem SubC_RB_add {q r : ℚ} {A M : ℕ} (h : SubC_RB q A A) (hr : bitSizeQ r ≤ M) :
    SubC_RB (q + r) (A + M + 1) (A + M + 1) := by
  obtain ⟨a, b, hb, rfl, ha, hbb⟩ := h
  have hn : r.num.natAbs < 2 ^ M := lt_of_lt_of_le (Nat.lt_size_self _)
    (Nat.pow_le_pow_right (by norm_num) (by unfold bitSizeQ at hr; omega))
  have hd : r.den < 2 ^ M := lt_of_lt_of_le (Nat.lt_size_self _)
    (Nat.pow_le_pow_right (by norm_num) (by unfold bitSizeQ at hr; omega))
  refine ⟨a * r.den + r.num * b, b * r.den, by positivity, ?_, ?_, ?_⟩
  · have hx : (r.num : ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    rw [eq_div_iff (by push_cast; positivity)]
    push_cast; rw [hx]; field_simp
  · have h1 : (a * r.den).natAbs < 2 ^ (A + M) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]; exact Nat.mul_lt_mul'' ha hd
    have h2 : (r.num * b).natAbs < 2 ^ (A + M) := by
      rw [Int.natAbs_mul, pow_add, mul_comm]; exact Nat.mul_lt_mul'' hbb hn
    have := Int.natAbs_add_le (a * r.den) (r.num * b)
    rw [pow_succ]; omega
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc b.natAbs * r.den < 2 ^ A * 2 ^ M := Nat.mul_lt_mul'' hbb hd
      _ = 2 ^ (A + M) := by rw [pow_add]
      _ ≤ 2 ^ (A + M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

def SubC_frC (h g : HS) : Prop :=
  g.ar = h.ar ∧ g.out = h.out ∧ g.olen = h.olen ∧
  ∀ j, j ≠ rE → j ≠ rF → j ≠ rT1 → j ≠ rT2 → j ≠ rCD → j ≠ rPI → j ≠ rFL → g.sc j = h.sc j

theorem SubC_frC_refl (h : HS) : SubC_frC h h := ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem SubC_frC_upd {h g : HS} (hg : SubC_frC h g) {x : ℕ}
    (hx : x = rE ∨ x = rF ∨ x = rT1 ∨ x = rT2 ∨ x = rCD ∨ x = rPI ∨ x = rFL) (q : ℚ) (w : ℕ) :
    SubC_frC h { g with sc := upd g.sc x q, w := w } := by
  obtain ⟨p1, p2, p3, p4⟩ := hg
  refine ⟨p1, p2, p3, fun j a1 a2 a3 a4 a5 a6 a7 => ?_⟩
  have : j ≠ x := by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  simp [upd, this, p4 j a1 a2 a3 a4 a5 a6 a7]

theorem SubC_frC_w {h g : HS} (hg : SubC_frC h g) (w : ℕ) : SubC_frC h { g with w := w } := hg

theorem SubC_frC_qb {h g : HS} (hg : SubC_frC h g) (Q : ℕ → ℚ) (w : ℕ) :
    SubC_frC h { g with qb := Q, w := w } := hg

theorem SubC_frC_rb {h g : HS} (hg : SubC_frC h g) (R : ℕ → ℚ) (w : ℕ) :
    SubC_frC h { g with rb := R, w := w } := hg

theorem SubC_frC_of {h g : HS} (hg : SubC_frC h g) (g' : HS) (har : g'.ar = g.ar)
    (hout : g'.out = g.out) (holen : g'.olen = g.olen)
    (hsc : ∀ j, j ≠ rE → j ≠ rF → j ≠ rT1 → j ≠ rT2 → j ≠ rCD → j ≠ rPI → j ≠ rFL →
      g'.sc j = g.sc j) : SubC_frC h g' := by
  obtain ⟨p1, p2, p3, p4⟩ := hg
  exact ⟨har.trans p1, hout.trans p2, holen.trans p3, fun j a1 a2 a3 a4 a5 a6 a7 =>
    (hsc j a1 a2 a3 a4 a5 a6 a7).trans (p4 j a1 a2 a3 a4 a5 a6 a7)⟩

theorem SubC_frC_sc {h g : HS} (hg : SubC_frC h g) {j : ℕ} (h1 : j ≠ rE) (h2 : j ≠ rF)
    (h3 : j ≠ rT1) (h4 : j ≠ rT2) (h5 : j ≠ rCD) (h6 : j ≠ rPI) (h7 : j ≠ rFL) :
    g.sc j = h.sc j := hg.2.2.2 j h1 h2 h3 h4 h5 h6 h7

def SubC_FLp {n k : ℕ} (owner : Fin n → Fin k) (D : Finset (Fin n)) (e0 : Fin n) (m : ℕ)
    (fl : ℚ) : Prop :=
  (fl = 0 ∧ ∃ f : Fin n, (f : ℕ) < m ∧ f ∈ D ∧ owner f = owner e0) ∨
  (fl = 1 ∧ ¬ ∃ f : Fin n, (f : ℕ) < m ∧ f ∈ D ∧ owner f = owner e0)

theorem SubC_FLp_zero {n k : ℕ} (owner : Fin n → Fin k) (D : Finset (Fin n)) (e0 : Fin n) :
    SubC_FLp owner D e0 0 1 := Or.inr ⟨rfl, fun ⟨f, hf, _⟩ => Nat.not_lt_zero _ hf⟩

theorem SubC_FLp_hit {n k : ℕ} (owner : Fin n → Fin k) (D : Finset (Fin n)) (e0 : Fin n)
    (m : ℕ) (hm : m < n) (hmD : (⟨m, hm⟩ : Fin n) ∈ D) (ho : owner ⟨m, hm⟩ = owner e0) :
    SubC_FLp owner D e0 (m + 1) 0 := Or.inl ⟨rfl, ⟨m, hm⟩, by simp, hmD, ho⟩

theorem SubC_FLp_miss {n k : ℕ} (owner : Fin n → Fin k) (D : Finset (Fin n)) (e0 : Fin n)
    (m : ℕ) (hm : m < n) (fl : ℚ) (H : SubC_FLp owner D e0 m fl)
    (hno : ¬ ((⟨m, hm⟩ : Fin n) ∈ D ∧ owner ⟨m, hm⟩ = owner e0)) :
    SubC_FLp owner D e0 (m + 1) fl := by
  have key : (∃ f : Fin n, (f : ℕ) < m + 1 ∧ f ∈ D ∧ owner f = owner e0) ↔
      (∃ f : Fin n, (f : ℕ) < m ∧ f ∈ D ∧ owner f = owner e0) := by
    constructor
    · rintro ⟨f, hf, h1, h2⟩
      refine ⟨f, ?_, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hf with h | h
      · exact h
      · exfalso; apply hno; have : f = ⟨m, hm⟩ := Fin.ext h; subst this; exact ⟨h1, h2⟩
    · rintro ⟨f, hf, h1, h2⟩; exact ⟨f, by omega, h1, h2⟩
  rcases H with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, key.2 b⟩
  · exact Or.inr ⟨a, fun h => b (key.1 h)⟩

theorem SubC_img_succ {n k : ℕ} (owner : Fin n → Fin k) (D : Finset (Fin n)) (m : ℕ)
    (hm : m < n) :
    (D.filter (fun f : Fin n => (f : ℕ) < m + 1)).image owner =
      if (⟨m, hm⟩ : Fin n) ∈ D then insert (owner ⟨m, hm⟩)
        ((D.filter (fun f : Fin n => (f : ℕ) < m)).image owner)
      else (D.filter (fun f : Fin n => (f : ℕ) < m)).image owner := by
  ext i
  simp only [mem_image, mem_filter]
  split_ifs with hD
  · simp only [mem_insert, mem_image, mem_filter]
    constructor
    · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
      · exact Or.inr ⟨f, ⟨h1, h⟩, rfl⟩
      · left; have : f = ⟨m, hm⟩ := Fin.ext h; rw [this]
    · rintro (rfl | ⟨f, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨⟨m, hm⟩, ⟨hD, by simp⟩, rfl⟩
      · exact ⟨f, ⟨h1, by omega⟩, rfl⟩
  · simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
      · exact ⟨f, ⟨h1, h⟩, rfl⟩
      · exfalso; have : f = ⟨m, hm⟩ := Fin.ext h; rw [this] at h1; exact hD h1
    · rintro ⟨f, ⟨h1, h2⟩, rfl⟩; exact ⟨f, ⟨h1, by omega⟩, rfl⟩

theorem SubC_img_mem {n k : ℕ} (owner : Fin n → Fin k) (D : Finset (Fin n)) (m : ℕ)
    (i : Fin k) : i ∈ (D.filter (fun f : Fin n => (f : ℕ) < m)).image owner ↔
      ∃ f : Fin n, (f : ℕ) < m ∧ f ∈ D ∧ owner f = i := by
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, h3⟩; exact ⟨f, h2, h1, h3⟩
  · rintro ⟨f, h2, h1, h3⟩; exact ⟨f, ⟨h1, h2⟩, h3⟩

theorem SubC_filter_all {n : ℕ} (D : Finset (Fin n)) :
    D.filter (fun f : Fin n => (f : ℕ) < n) = D := by
  ext f; simp [f.2]

theorem SubC_memG {n k : ℕ} (owner : Fin n → Fin k) (D : Finset (Fin n)) (i : Fin k) (f : Fin n) :
    f ∈ D ∩ G owner i ↔ f ∈ D ∧ owner f = i := by
  simp [G]

theorem SubC_own_eq {k : ℕ} (a b : Fin k) : (((a : ℕ) : ℚ) = ((b : ℕ) : ℚ)) ↔ a = b := by
  rw [Nat.cast_inj, Fin.val_inj]

theorem SubC_ind_eq1 (P : Prop) [Decidable P] : ((if P then (1 : ℚ) else 0) = 1) ↔ P := by
  split_ifs with h <;> simp [h]

def SubC_CHK (o : ℕ) : St :=
  seqs [.ld rT1 o rF, ifEq rT1 rONE (seqs [.ld rT2 aOWN rF, ifEq rT2 rPI (.const rFL 0) .skip]) .skip]

theorem SubC_evalC_chk (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h g0 : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (o : ℕ) (ho : o < 16) (D : Finset (Fin n))
    (hD : SetArr h o D) (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (e0 : Fin n) (hfr : SubC_frC h g0) (hE : g0.sc rE = ((e0 : ℕ) : ℚ))
    (hPI : g0.sc rPI = ((owner e0 : ℕ) : ℚ)) (hFL : g0.sc rFL = 1) :
    ∃ g1, Runs L O (forUp rF rE (SubC_CHK o)) g0 g1 ∧ SubC_frC h g1 ∧
      g1.sc rE = ((e0 : ℕ) : ℚ) ∧ g1.sc rPI = ((owner e0 : ℕ) : ℚ) ∧ g1.sc rCD = g0.sc rCD ∧
      SubC_FLp owner D e0 e0 (g1.sc rFL) ∧ g1.w ≤ g0.w + (M + 1000) ^ 3 := by
  have hN := hc.hN
  have hone : g0.sc rONE = 1 := by
    rw [SubC_frC_sc hfr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hc.h1
  let P : ℕ → HS → Prop := fun m g =>
    SubC_frC h g ∧ g.sc rE = ((e0 : ℕ) : ℚ) ∧ g.sc rPI = ((owner e0 : ℕ) : ℚ) ∧
    g.sc rCD = g0.sc rCD ∧ SubC_FLp owner D e0 m (g.sc rFL)
  have key := SubC_forUp (L := L) (O := O) (i := rF) (bnd := rE) (body := SubC_CHK o)
    (by decide) (by decide) (by decide) (by decide) e0 (6 * L.CW + 5 * M + 31) P
    (fun m g w' hP => hP) g0 hone hE
    ⟨SubC_frC_upd hfr (by decide) _ _, by simp [upd, hE], by simp [upd, hPI], by simp [upd],
      by simpa [upd, hFL] using SubC_FLp_zero owner D e0⟩ ?_
  · obtain ⟨g1, r1, ⟨p1, p2, p3, p4, p5⟩, -, hw⟩ := key
    refine ⟨g1, r1, p1, p2, p3, p4, p5, ?_⟩
    have := SubC_poly3M (a := 7) (b := 9) (c := 71) hM hCW (by norm_num) (by norm_num)
      (by norm_num)
    have he0 : (e0 : ℕ) < n := e0.2
    have : ((e0 : ℕ) + 1) * (6 * L.CW + 5 * M + 31 + L.CW + 4 * (e0 : ℕ) + 40) ≤
        (n + 1) * (7 * L.CW + 9 * M + 71) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · intro m hm g hPg hgF hgE hg1
    obtain ⟨p1, p2, p3, p4, p5⟩ := hPg
    have hmn : m < n := lt_trans hm e0.2
    have hmN : m < L.N := by omega
    have har : g.ar = h.ar := p1.1
    have hv : g.ar o m = if (⟨m, hmn⟩ : Fin n) ∈ D then 1 else 0 := by
      rw [har]; exact hD ⟨m, hmn⟩
    have hvo : g.ar aOWN m = ((owner ⟨m, hmn⟩ : ℕ) : ℚ) := by rw [har]; exact hown ⟨m, hmn⟩
    have hob := hownb ⟨m, hmn⟩
    have hob0 := hownb e0

    let Q : HS → Prop := fun g' =>
      SubC_frC h g' ∧ g'.sc rF = m ∧ g'.sc rE = ((e0 : ℕ) : ℚ) ∧ g'.sc rONE = 1 ∧
      g'.sc rPI = ((owner e0 : ℕ) : ℚ) ∧ g'.sc rCD = g0.sc rCD ∧
      SubC_FLp owner D e0 (m + 1) (g'.sc rFL)
    obtain ⟨g1, r1, hg1d⟩ : ∃ g1, Runs L O (.ld rT1 o rF) g g1 ∧
        g1 = { g with sc := upd g.sc rT1 (g.ar o m), w := g.w + (L.CW + bitSizeQ (g.ar o m)) } :=
      ⟨_, SubC_r_ld (L := L) (O := O) (x := rT1) (o := o) (i := rF) (by decide) ho
        (by decide) g m hgF hmN, rfl⟩
    obtain ⟨g', rg, hQ, hw⟩ := SubC_ifEq (L := L) (O := O) (x := rT1) (y := rONE)
      (s := seqs [.ld rT2 aOWN rF, ifEq rT2 rPI (.const rFL 0) .skip]) (t := .skip)
      (by decide) (by decide) g1 Q (3 * L.CW + 5 * M + 21)
      (fun heq w' => by
        subst hg1d
        simp only [upd, if_true, show ¬ (rONE = rT1) by decide, if_false, hg1, hv,
          SubC_ind_eq1] at heq
        obtain ⟨g2, r2, hg2d⟩ : ∃ g2, Runs L O (.ld rT2 aOWN rF)
            { g with sc := upd g.sc rT1 (g.ar o m), w := w' } g2 ∧
            g2 = { g with
              sc := upd (upd g.sc rT1 (g.ar o m)) rT2 (g.ar aOWN m),
              w := w' + (L.CW + bitSizeQ (g.ar aOWN m)) } :=
          ⟨_, SubC_r_ld (L := L) (O := O) (x := rT2) (o := aOWN) (i := rF) (by decide)
            (by decide) (by decide) { g with sc := upd g.sc rT1 (g.ar o m), w := w' } m
            (by simp [upd, hgF]) hmN, rfl⟩
        obtain ⟨g'', rg2, hQ2, hw2⟩ := SubC_ifEq (L := L) (O := O) (x := rT2) (y := rPI)
          (s := .const rFL 0) (t := .skip) (by decide) (by decide) g2 Q 21
          (fun heq2 w'' => by
            subst hg2d
            simp only [upd, if_true, show ¬ (rPI = rT2) by decide,
              show ¬ (rPI = rT1) by decide, if_false, hvo, p3] at heq2
            rw [SubC_own_eq] at heq2
            refine ⟨_, SubC_r_const 0 (by decide) _, ⟨SubC_frC_of p1 _ rfl rfl rfl (fun j a1 a2 a3 a4 a5 a6 a7 => by simp [upd, a1, a2, a3, a4, a5, a6, a7]),
              by simp [upd, hgF], by simp [upd, p2], by simp [upd, hg1], by simp [upd, p3],
              by simp [upd, p4], by simpa [upd] using SubC_FLp_hit owner D e0 m hmn heq heq2⟩, ?_⟩
            simp [SubC_bQ0])
          (fun hne2 w'' => by
            subst hg2d
            simp only [upd, if_true, show ¬ (rPI = rT2) by decide,
              show ¬ (rPI = rT1) by decide, if_false, hvo, p3] at hne2
            rw [Ne, SubC_own_eq] at hne2
            refine ⟨_, Runs.skip, ⟨SubC_frC_of p1 _ rfl rfl rfl (fun j a1 a2 a3 a4 a5 a6 a7 => by simp [upd, a1, a2, a3, a4, a5, a6, a7]),
              by simp [upd, hgF], by simp [upd, p2], by simp [upd, hg1], by simp [upd, p3],
              by simp [upd, p4], ?_⟩, by simp⟩
            simp only [upd, show ¬ (rFL = rT2) by decide, show ¬ (rFL = rT1) by decide, if_false]
            exact SubC_FLp_miss owner D e0 m hmn _ p5 (fun ⟨_, h2⟩ => hne2 h2))
        refine ⟨g'', Runs.seq r2 rg2, hQ2, ?_⟩
        subst hg2d
        simp only [upd, if_true, show ¬ (rPI = rT2) by decide, show ¬ (rPI = rT1) by decide,
          if_false, hvo, p3] at hw2
        omega)
      (fun hne w' => by
        subst hg1d
        simp only [upd, if_true, show ¬ (rONE = rT1) by decide, if_false, hg1, hv, Ne,
          SubC_ind_eq1] at hne
        refine ⟨_, Runs.skip, ⟨SubC_frC_of p1 _ rfl rfl rfl (fun j a1 a2 a3 a4 a5 a6 a7 => by simp [upd, a1, a2, a3, a4, a5, a6, a7]),
          by simp [upd, hgF], by simp [upd, p2], by simp [upd, hg1], by simp [upd, p3],
          by simp [upd, p4], ?_⟩, by simp⟩
        simp only [upd, show ¬ (rFL = rT1) by decide, if_false]
        exact SubC_FLp_miss owner D e0 m hmn _ p5 (fun ⟨h1, _⟩ => hne h1))
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hQ
    refine ⟨g', Runs.seq r1 rg, ?_, q2, q3, q4, ?_⟩
    · have e1 : bitSizeQ (g.ar o m) ≤ 2 := by rw [hv]; exact SubC_bQ_ind _
      subst hg1d
      simp only [upd, if_true, show ¬ (rONE = rT1) by decide, if_false, hg1, SubC_bQ1] at hw
      omega
    · exact ⟨SubC_frC_upd q1 (by decide) _ _, by simp [upd, q3], by simp [upd, q5],
        by simp [upd, q6], by simpa [upd] using q7⟩

def SubC_Qb (o : ℕ) : St :=
  seqs [.ld rT1 o rF, .ld rT2 aOWN rF, ifEq rT2 rPI .skip (.const rT1 0),
    .const rT2 2, .add rT2 rT2 rF, .qst rT2 rT1]

def SubC_ASK (o : ℕ) : St :=
  seqs [.const rT1 2, .qst rZERO rT1, .qst rONE rPI, forUp rF rN (SubC_Qb o),
    .const rT2 2, .add rT2 rT2 rN, .query rT2, .rld rT1 rONE, .add rCD rCD rT1]

theorem SubC_evalC_Q (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h gA : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (o : ℕ) (ho : o < 16) (D : Finset (Fin n))
    (hD : SetArr h o D) (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) (i : Fin k)
    (hib : bitSizeQ (((i : ℕ) : ℚ)) ≤ M)
    (hfr : SubC_frC h gA) (hPI : gA.sc rPI = ((i : ℕ) : ℚ)) (hq0 : gA.qb 0 = 2)
    (hq1 : gA.qb 1 = ((i : ℕ) : ℚ)) :
    ∃ gL, Runs L O (forUp rF rN (SubC_Qb o)) gA gL ∧ SubC_frC h gL ∧
      gL.sc rE = gA.sc rE ∧ gL.sc rPI = gA.sc rPI ∧ gL.sc rCD = gA.sc rCD ∧
      gL.sc rFL = gA.sc rFL ∧
      qList gL (n + 2) = 2 :: ((i : ℕ) : ℚ) :: encSet (D ∩ G owner i) ∧
      gL.w ≤ gA.w + (M + 1000) ^ 3 := by
  have hN := hc.hN
  have hone : gA.sc rONE = 1 := by
    rw [SubC_frC_sc hfr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hc.h1
  have hn : gA.sc rN = n := by
    rw [SubC_frC_sc hfr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hc.hn
  let P : ℕ → HS → Prop := fun m g =>
    SubC_frC h g ∧ g.sc rE = gA.sc rE ∧ g.sc rPI = gA.sc rPI ∧ g.sc rCD = gA.sc rCD ∧
    g.sc rFL = gA.sc rFL ∧ g.qb 0 = 2 ∧ g.qb 1 = ((i : ℕ) : ℚ) ∧
    ∀ f (hf : f < m) (hfn : f < n), g.qb (2 + f) =
      if ((⟨f, hfn⟩ : Fin n) ∈ D ∧ owner ⟨f, hfn⟩ = i) then 1 else 0
  have key := SubC_forUp (L := L) (O := O) (i := rF) (bnd := rN) (body := SubC_Qb o)
    (by decide) (by decide) (by decide) (by decide) n (5 * L.CW + 7 * M + 80) P
    (fun m g w' hP => hP) gA hone hn
    ⟨SubC_frC_upd hfr (by decide) _ _, by simp [upd], by simp [upd], by simp [upd], by simp [upd],
      hq0, hq1, fun f hf => absurd hf (Nat.not_lt_zero _)⟩ ?_
  · obtain ⟨gL, rL, ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩, -, hw⟩ := key
    refine ⟨gL, rL, p1, p2, p3, p4, p5, SubC_qList2 gL 2 _ _ p6 p7 (fun f => ?_), ?_⟩
    · rw [p8 f f.2 f.2]
      simp only [SubC_memG]
    · have := SubC_poly3M (a := 6) (b := 11) (c := 120) hM hCW (by norm_num) (by norm_num)
        (by norm_num)
      have : (n + 1) * (5 * L.CW + 7 * M + 80 + L.CW + 4 * n + 40) ≤
          (n + 1) * (6 * L.CW + 11 * M + 120) := Nat.mul_le_mul_left _ (by omega)
      omega
  · intro m hm g hPg hgF hgb hg1
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hPg
    have hmN : m < L.N := by omega
    have har : g.ar = h.ar := p1.1
    have hv : g.ar o m = if (⟨m, hm⟩ : Fin n) ∈ D then 1 else 0 := by
      rw [har]; exact hD ⟨m, hm⟩
    have hvo : g.ar aOWN m = ((owner ⟨m, hm⟩ : ℕ) : ℚ) := by rw [har]; exact hown ⟨m, hm⟩
    have hob := hownb ⟨m, hm⟩
    set tgt : ℚ := if ((⟨m, hm⟩ : Fin n) ∈ D ∧ owner ⟨m, hm⟩ = i) then 1 else 0 with htgt
    obtain ⟨G2, r12, hG2⟩ : ∃ G2, Runs L O (.seq (.ld rT1 o rF) (.ld rT2 aOWN rF)) g G2 ∧
        G2 = { g with
          sc := upd (upd g.sc rT1 (g.ar o m)) rT2 (g.ar aOWN m),
          w := g.w + (L.CW + bitSizeQ (g.ar o m)) + (L.CW + bitSizeQ (g.ar aOWN m)) } :=
      ⟨_, Runs.seq (SubC_r_ld (by decide) ho (by decide) g m hgF hmN)
        (SubC_r_ld (by decide) (by decide) (by decide) _ m (by simp [upd, hgF]) hmN), rfl⟩
    obtain ⟨G3, r3, ⟨w3, hG3⟩, hw3⟩ := SubC_ifEq (L := L) (O := O) (x := rT2) (y := rPI)
      (s := .skip) (t := .const rT1 0) (by decide) (by decide) G2
      (fun g' => ∃ w, g' = { G2 with sc := upd G2.sc rT1 tgt, w := w }) 21
      (fun heq w' => by
        refine ⟨_, Runs.skip, ⟨w', ?_⟩, by simp⟩
        subst hG2
        simp only [upd, if_true, show ¬ (rPI = rT2) by decide, show ¬ (rPI = rT1) by decide,
          if_false, hvo, p3, hPI, SubC_own_eq] at heq
        have : tgt = g.ar o m := by rw [htgt, hv]; simp [heq]
        congr 1; funext j; simp only [upd]; split_ifs with h1 h2 <;> simp_all)
      (fun hne w' => by
        refine ⟨_, SubC_r_const 0 (by decide) _, ⟨w' + (20 + bitSizeQ 0), ?_⟩, ?_⟩
        rotate_left
        · simp [SubC_bQ0]
        subst hG2
        simp only [upd, if_true, show ¬ (rPI = rT2) by decide, show ¬ (rPI = rT1) by decide,
          if_false, hvo, p3, hPI, Ne, SubC_own_eq] at hne
        have : tgt = 0 := by rw [htgt]; simp [hne]
        rw [this])
    subst hG3
    refine ⟨_, SubC_Runs_assoc (Runs.seq r12 (Runs.seq r3 (Runs.seq (SubC_r_const 2 (by decide) _)
        (Runs.seq (SubC_r_add (by decide) (by decide) (by decide) _)
          (SubC_r_qst (by decide) (by decide) _ (2 + m) ?_ (by omega)))))), ?_, ?_, ?_, ?_, ?_⟩
    · subst hG2; simp [upd, hgF]
    · subst hG2
      have e1 : bitSizeQ (g.ar o m) ≤ 2 := by rw [hv]; exact SubC_bQ_ind _
      have e2 : bitSizeQ tgt ≤ 2 := SubC_bQ_ind _
      have e3 := SubC_bQ_nat_le m
      have e4 := SubC_bQ_nat_le (2 + m)
      have e5 : (2 : ℚ) + m = ((2 + m : ℕ) : ℚ) := by push_cast; ring
      simp only [upd, if_true, show ¬ (rPI = rT2) by decide, show ¬ (rPI = rT1) by decide,
        show ¬ (rF = rT2) by decide, show ¬ (rF = rT1) by decide, show ¬ (rT1 = rT2) by decide,
        show ¬ (rT2 = rT1) by decide, if_false, hvo, p3, hPI, hgF, SubC_bQ2, e5] at hw3 ⊢
      omega
    · subst hG2; simp [upd, hgF]
    · subst hG2; simp [upd, hgb]
    · subst hG2; simp [upd, hg1]
    · subst hG2
      refine ⟨SubC_frC_of p1 _ rfl rfl rfl (fun j a1 a2 a3 a4 a5 a6 a7 => by
          simp [upd, a1, a2, a3, a4, a5, a6, a7]),
        by simp [upd, p2], by simp [upd, p3], by simp [upd, p4], by simp [upd, p5], ?_, ?_,
        fun f hf hfn => ?_⟩
      · simp [upd, hgF, p6]; norm_cast; omega
      · simp [upd, hgF, p7]; norm_cast; omega
      · simp only [upd, if_true, hgF, show ¬ (rT1 = rT2) by decide, if_false]
        by_cases hfm : f = m
        · subst hfm; simp [htgt]
        · rw [if_neg (by omega)]
          exact p8 f (by omega) hfn

theorem SubC_frC_E {h g : HS} (hg : SubC_frC h g) (L : Lay) {n : ℕ} (hc : Ctx L n h) :
    g.sc rN = n ∧ g.sc rONE = 1 ∧ g.sc rZERO = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SubC_frC_sc hg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hc.hn
  · rw [SubC_frC_sc hg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hc.h1
  · rw [SubC_frC_sc hg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hc.h0

theorem SubC_evalC_ask (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h g : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (o : ℕ) (ho : o < 16) (D : Finset (Fin n))
    (hD : SetArr h o D) (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) (i : Fin k)
    (hib : bitSizeQ (((i : ℕ) : ℚ)) ≤ M)
    (hcost : ∀ (i : Fin k) (S : Finset (Fin n)), ∃ r : ℚ,
      O (2 :: ((i : ℕ) : ℚ) :: encSet S) = [r] ∧ bitSizeQ r ≤ M)
    (hfr : SubC_frC h g) (hPI : g.sc rPI = ((i : ℕ) : ℚ)) (A : ℕ)
    (hRB : SubC_RB (g.sc rCD) A A) :
    ∃ g', Runs L O (SubC_ASK o) g g' ∧ SubC_frC h g' ∧ g'.sc rE = g.sc rE ∧
      g'.sc rPI = g.sc rPI ∧ g'.sc rFL = g.sc rFL ∧
      g'.sc rCD = g.sc rCD + costQ O (i : ℕ) (D ∩ G owner i) ∧
      SubC_RB (g'.sc rCD) (A + M + 1) (A + M + 1) ∧
      g'.w ≤ g.w + ((M + 1000) ^ 3 + 6 * L.CW + 4 * A + 10 * n + 8 * M + 300) := by
  have hN := hc.hN
  obtain ⟨hgn, hg1, hg0⟩ := SubC_frC_E hfr L hc
  obtain ⟨gA, rA, a1, a2, a3, a4, a5, a6, a7, a8⟩ : ∃ gA, Runs L O
      (.seq (.const rT1 2) (.seq (.qst rZERO rT1) (.qst rONE rPI))) g gA ∧ SubC_frC h gA ∧
      gA.sc rE = g.sc rE ∧ gA.sc rPI = g.sc rPI ∧ gA.sc rCD = g.sc rCD ∧
      gA.sc rFL = g.sc rFL ∧ gA.qb 0 = 2 ∧ gA.qb 1 = ((i : ℕ) : ℚ) ∧
      gA.w = g.w + (23 + L.CW + 3 + L.CW + bitSizeQ (((i : ℕ) : ℚ))) := by
    refine ⟨_, Runs.seq (SubC_r_const 2 (by decide) g) (Runs.seq (SubC_r_qst (by decide)
      (by decide) _ 0 (by simp [upd, hg0]) (by omega))
      (SubC_r_qst (by decide) (by decide) _ 1 (by simp [upd, hg1]) (by omega))),
      SubC_frC_of hfr _ rfl rfl rfl (fun j a1 a2 a3 a4 a5 a6 a7 => by simp [upd, a3]),
      by simp [upd], by simp [upd], by simp [upd], by simp [upd], by simp [upd], by simp [upd, hPI],
      ?_⟩
    simp [upd, hPI, SubC_bQ2]; ring
  obtain ⟨gL, rL, l1, l2, l3, l4, l5, l6, l7⟩ := SubC_evalC_Q L O owner h gA hc hown o ho D hD M
    hM hCW hownb i hib a1 (by rw [a3, hPI]) a6 a7
  obtain ⟨hln, hl1, hl0⟩ := SubC_frC_E l1 L hc
  obtain ⟨r, hr, hrb⟩ := hcost i (D ∩ G owner i)
  have hcq : costQ O (i : ℕ) (D ∩ G owner i) = r := by simp [costQ, hr]
  have hRB' := SubC_RB_add hRB hrb
  unfold qList at l6
  refine ⟨_, SubC_Runs_assoc_in (SubC_Runs_assoc (Runs.seq rA (Runs.seq rL
    (Runs.seq (SubC_r_const 2 (by decide) gL)
      (Runs.seq (SubC_r_add (by decide) (by decide) (by decide) _)
        (Runs.seq (SubC_r_query (by decide) _ (n + 2) ?_ (by omega))
          (Runs.seq (SubC_r_rld (by decide) (by decide) _ 1 ?_ (by omega))
            (SubC_r_add (by decide) (by decide) (by decide) _)))))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [upd, hln]; ring
  · simp [upd, hl1]
  · exact SubC_frC_of l1 _ rfl rfl rfl (fun j a1 a2 a3 a4 a5 a6 a7 => by
      simp [upd, a1, a2, a3, a4, a5, a6, a7])
  · simp [upd, l2, a2]
  · simp [upd, l3, a3]
  · simp [upd, l5, a5]
  · simp only [upd, if_true, show ¬ (rONE = rT2) by decide, show ¬ (rCD = rT1) by decide,
      show ¬ (rCD = rT2) by decide, if_false, hl1, l4, a4, hcq]
    unfold qList; simp only; rw [l6, hr, SubC_ansBuf_one]
  · simp only [upd, if_true, show ¬ (rONE = rT2) by decide, show ¬ (rCD = rT1) by decide,
      show ¬ (rCD = rT2) by decide, if_false, hl1, l4, a4]
    unfold qList; simp only; rw [l6, hr, SubC_ansBuf_one]; exact hRB'
  · have e1 := SubC_listBits_enc (D ∩ G owner i)
    have e3 := SubC_bQ_nat_le (n + 2)
    have e4 := SubC_bQ_nat_le n
    have e5 := SubC_RB_bQ hRB
    have e6 := SubC_RB_bQ hRB'
    have e7 : (2 : ℚ) + n = ((n + 2 : ℕ) : ℚ) := by push_cast; ring
    simp only [upd, if_true, show ¬ (rONE = rT2) by decide, show ¬ (rCD = rT1) by decide,
      show ¬ (rCD = rT2) by decide, show ¬ (rN = rT2) by decide, if_false, hl1, hln, l4, a4,
      SubC_bQ2, e7] at ⊢
    unfold qList; simp only; rw [l6, hr, SubC_ansBuf_one]
    simp only [SubC_listBits_cons, SubC_listBits_single, SubC_bQ2]
    have : listBits [] = 0 := rfl
    omega

def SubC_S {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (D : Finset (Fin n)) (m : ℕ) : ℚ :=
  ∑ i ∈ (D.filter (fun f : Fin n => (f : ℕ) < m)).image owner, costQ O (i : ℕ) (D ∩ G owner i)

theorem SubC_S_new {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (D : Finset (Fin n)) (m : ℕ)
    (hm : m < n) (hmD : (⟨m, hm⟩ : Fin n) ∈ D)
    (hno : ¬ ∃ f : Fin n, (f : ℕ) < m ∧ f ∈ D ∧ owner f = owner ⟨m, hm⟩) :
    SubC_S O owner D (m + 1) =
      SubC_S O owner D m + costQ O (owner ⟨m, hm⟩ : ℕ) (D ∩ G owner (owner ⟨m, hm⟩)) := by
  unfold SubC_S
  rw [SubC_img_succ owner D m hm, if_pos hmD, sum_insert (by rw [SubC_img_mem]; exact hno),
    add_comm]

theorem SubC_S_old {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (D : Finset (Fin n)) (m : ℕ)
    (hm : m < n) (hmD : (⟨m, hm⟩ : Fin n) ∈ D)
    (hyes : ∃ f : Fin n, (f : ℕ) < m ∧ f ∈ D ∧ owner f = owner ⟨m, hm⟩) :
    SubC_S O owner D (m + 1) = SubC_S O owner D m := by
  unfold SubC_S
  rw [SubC_img_succ owner D m hm, if_pos hmD, insert_eq_of_mem (by rw [SubC_img_mem]; exact hyes)]

theorem SubC_S_skip {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (D : Finset (Fin n)) (m : ℕ)
    (hm : m < n) (hmD : (⟨m, hm⟩ : Fin n) ∉ D) :
    SubC_S O owner D (m + 1) = SubC_S O owner D m := by
  unfold SubC_S
  rw [SubC_img_succ owner D m hm, if_neg hmD]

theorem SubC_S_zero {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (D : Finset (Fin n)) :
    SubC_S O owner D 0 = 0 := by
  unfold SubC_S
  have : D.filter (fun f : Fin n => (f : ℕ) < 0) = ∅ := by ext f; simp
  rw [this]; simp

theorem SubC_S_all {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (D : Finset (Fin n)) :
    SubC_S O owner D n = costTot O owner D := by
  unfold SubC_S costTot; rw [SubC_filter_all]

def SubC_INNER (o : ℕ) : St :=
  seqs [.ld rPI aOWN rE, .const rFL 1, forUp rF rE (SubC_CHK o), ifEq rFL rONE (SubC_ASK o) .skip]

theorem SubC_evalC_inner (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h g : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (o : ℕ) (ho : o < 16) (D : Finset (Fin n))
    (hD : SetArr h o D) (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M)
    (hcost : ∀ (i : Fin k) (S : Finset (Fin n)), ∃ r : ℚ,
      O (2 :: ((i : ℕ) : ℚ) :: encSet S) = [r] ∧ bitSizeQ r ≤ M)
    (m : ℕ) (hm : m < n) (hmD : (⟨m, hm⟩ : Fin n) ∈ D)
    (hfr : SubC_frC h g) (hE : g.sc rE = ((m : ℕ) : ℚ)) (hCD : g.sc rCD = SubC_S O owner D m)
    (hRB : SubC_RB (g.sc rCD) ((m + 1) * (M + 1)) ((m + 1) * (M + 1))) :
    ∃ g', Runs L O (SubC_INNER o) g g' ∧ SubC_frC h g' ∧ g'.sc rE = ((m : ℕ) : ℚ) ∧
      g'.sc rCD = SubC_S O owner D (m + 1) ∧
      SubC_RB (g'.sc rCD) ((m + 2) * (M + 1)) ((m + 2) * (M + 1)) ∧
      g'.w ≤ g.w + (2 * (M + 1000) ^ 3 + 9 * L.CW + 4 * ((n + 1) * (M + 1)) + 10 * n + 9 * M +
        330) := by
  have hN := hc.hN
  obtain ⟨hgn, hg1, hg0⟩ := SubC_frC_E hfr L hc
  have hvo : g.ar aOWN m = ((owner ⟨m, hm⟩ : ℕ) : ℚ) := by rw [hfr.1]; exact hown ⟨m, hm⟩
  have hob := hownb ⟨m, hm⟩
  obtain ⟨g2, r2, b1, b2, b3, b4, b5, b6⟩ : ∃ g2, Runs L O (.seq (.ld rPI aOWN rE) (.const rFL 1))
      g g2 ∧ SubC_frC h g2 ∧ g2.sc rE = ((m : ℕ) : ℚ) ∧ g2.sc rPI = ((owner ⟨m, hm⟩ : ℕ) : ℚ) ∧
      g2.sc rFL = 1 ∧ g2.sc rCD = g.sc rCD ∧
      g2.w ≤ g.w + (L.CW + M + 22) := by
    refine ⟨_, Runs.seq (SubC_r_ld (by decide) (by decide) (by decide) g m hE (by omega))
      (SubC_r_const 1 (by decide) _), SubC_frC_of hfr _ rfl rfl rfl
        (fun j a1 a2 a3 a4 a5 a6 a7 => by simp [upd, a6, a7]),
      by simp [upd, hE], by simp [upd, hvo], by simp [upd], by simp [upd], ?_⟩
    simp only [SubC_bQ1]; rw [hvo]; omega
  obtain ⟨g3, r3, c1, c2, c3, c4, c5, c6⟩ := SubC_evalC_chk L O owner h g2 hc hown o ho D hD M hM
    hCW hownb ⟨m, hm⟩ b1 b2 b3 b4
  have hA : (m + 1) * (M + 1) ≤ (n + 1) * (M + 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨g4, r4, hQ, hw4⟩ := SubC_ifEq (L := L) (O := O) (x := rFL) (y := rONE)
    (s := SubC_ASK o) (t := .skip) (by decide) (by decide) g3
    (fun g' => SubC_frC h g' ∧ g'.sc rE = ((m : ℕ) : ℚ) ∧
      g'.sc rCD = SubC_S O owner D (m + 1) ∧
      SubC_RB (g'.sc rCD) ((m + 2) * (M + 1)) ((m + 2) * (M + 1)))
    ((M + 1000) ^ 3 + 6 * L.CW + 4 * ((n + 1) * (M + 1)) + 10 * n + 8 * M + 300)
    (fun heq w' => by
      have hfl : g3.sc rFL = 1 := by
        rw [heq]; exact (SubC_frC_E c1 L hc).2.1
      have hno : ¬ ∃ f : Fin n, (f : ℕ) < m ∧ f ∈ D ∧ owner f = owner ⟨m, hm⟩ := by
        rcases c5 with ⟨h0, _⟩ | ⟨_, h1⟩
        · rw [hfl] at h0; norm_num at h0
        · exact h1
      obtain ⟨g', r', d1, d2, d3, d4, d5, d6, d7⟩ := SubC_evalC_ask L O owner h
        { g3 with w := w' } hc hown o ho D hD M hM hCW hownb (owner ⟨m, hm⟩) hob hcost c1 c3
        ((m + 1) * (M + 1)) (by simp only; rw [c4, b5]; exact hRB)
      refine ⟨g', r', ⟨d1, by rw [d2]; exact c2, ?_, ?_⟩, ?_⟩
      · rw [d5]; simp only; rw [c4, b5, hCD, SubC_S_new O owner D m hm hmD hno]
      · have : (m + 1) * (M + 1) + M + 1 = (m + 2) * (M + 1) := by ring
        rw [← this]; exact d6
      · simp only at d7
        generalize (M + 1000) ^ 3 = X3 at *
        generalize (n + 1) * (M + 1) = NM at *
        generalize (m + 1) * (M + 1) = mM at *
        linarith)
    (fun hne w' => by
      have hyes : ∃ f : Fin n, (f : ℕ) < m ∧ f ∈ D ∧ owner f = owner ⟨m, hm⟩ := by
        rcases c5 with ⟨_, h0⟩ | ⟨h1, _⟩
        · exact h0
        · exfalso; apply hne; rw [h1]; exact (SubC_frC_E c1 L hc).2.1.symm
      refine ⟨_, Runs.skip, ⟨c1, c2, ?_, ?_⟩, by simp⟩
      · simp only; rw [c4, b5, hCD, SubC_S_old O owner D m hm hmD hyes]
      · simp only; rw [c4, b5]
        exact SubC_RB_mono hRB (Nat.mul_le_mul_right _ (by omega))
          (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨g4, SubC_Runs_assoc (Runs.seq r2 (Runs.seq r3 r4)), hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2, ?_⟩
  have e1 : bitSizeQ (g3.sc rFL) ≤ 2 := by
    rcases c5 with ⟨h0, _⟩ | ⟨h1, _⟩
    · rw [h0, SubC_bQ0]; norm_num
    · rw [h1, SubC_bQ1]
  have e2 : bitSizeQ (g3.sc rONE) = 2 := by rw [(SubC_frC_E c1 L hc).2.1, SubC_bQ1]
  generalize (M + 1000) ^ 3 = X3 at *
  generalize (n + 1) * (M + 1) = NM at *
  linarith

theorem SubC_aux3 {n M CW : ℕ} (hn : n ≤ M) (hCW : CW ≤ 100 * M + 1000) :
    13 * CW + 4 * ((n + 1) * (M + 1)) + 14 * n + 9 * M + 400 ≤ (M + 1000) ^ 3 := by
  have h1 : (n + 1) * (M + 1) ≤ (M + 1) * (M + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (M + 1000) ^ 3 = (M + 1000) * (M + 1000) * (M + 1000) := by ring
  rw [h2]
  nlinarith

theorem SubC_RB_bound {q : ℚ} {n M : ℕ} (hn : n ≤ M) (h : SubC_RB q ((n + 1) * (M + 1)) ((n + 1) * (M + 1))) :
    bitSizeQ q ≤ (M + 1000) ^ 3 := by
  have := SubC_RB_bQ h
  have h1 : (n + 1) * (M + 1) ≤ (M + 1) * (M + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (M + 1000) ^ 3 = (M + 1000) * (M + 1000) * (M + 1000) := by ring
  rw [h2]
  nlinarith

theorem evalC_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (o : ℕ) (ho : o < 16) (hoo : o ≠ aOWN)
    (D : Finset (Fin n)) (hD : SetArr h o D) (M : ℕ) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hcost : ∀ (i : Fin k) (S : Finset (Fin n)), ∃ r : ℚ,
      O (2 :: ((i : ℕ) : ℚ) :: encSet S) = [r] ∧ bitSizeQ r ≤ M)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O (evalC o) h h' ∧ h'.sc rCD = costTot O owner D ∧
      Frame h h' [rE, rF, rT1, rT2, rCD, rPI, rFL] [] ∧ bitSizeQ (h'.sc rCD) ≤ (M + 1000) ^ 3 ∧
      h'.w ≤ h.w + (M + 1000) ^ 6 := by
  have hN := hc.hN
  set Cin := 2 * (M + 1000) ^ 3 + 9 * L.CW + 4 * ((n + 1) * (M + 1)) + 10 * n + 9 * M + 330
    with hCin
  have hfr0 : SubC_frC h { h with sc := upd h.sc rCD 0, w := h.w + (20 + bitSizeQ 0) } :=
    SubC_frC_upd (SubC_frC_refl h) (by decide) _ _
  let P : ℕ → HS → Prop := fun m g =>
    SubC_frC h g ∧ g.sc rCD = SubC_S O owner D m ∧
    SubC_RB (g.sc rCD) ((m + 1) * (M + 1)) ((m + 1) * (M + 1))
  have key := SubC_forUp (L := L) (O := O) (i := rE) (bnd := rN)
    (body := seqs [.ld rT1 o rE, ifEq rT1 rONE (SubC_INNER o) .skip])
    (by decide) (by decide) (by decide) (by decide) n (Cin + 3 * L.CW + 10) P
    (fun m g w' hP => hP) { h with sc := upd h.sc rCD 0, w := h.w + (20 + bitSizeQ 0) }
    (by simp [upd, hc.h1]) (by simp [upd, hc.hn])
    ⟨SubC_frC_upd hfr0 (by decide) _ _, by simp [upd, SubC_S_zero],
      by simp only [upd, show ¬ (rCD = rE) by decide, if_false, if_true]
         exact SubC_RB_zero _ _ (by nlinarith) (by nlinarith)⟩ ?_
  · obtain ⟨hf, rf, ⟨p1, p2, p3⟩, -, hw⟩ := key
    refine ⟨hf, Runs.seq (SubC_r_const 0 (by decide) h) rf, by rw [p2, SubC_S_all], ⟨?_, ?_, ?_, ?_⟩,
      SubC_RB_bound hM p3, ?_⟩
    · intro j hj; simp at hj
      exact SubC_frC_sc p1 hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2.1
        hj.2.2.2.2.2.2
    · intro o' _; rw [p1.1]
    · exact p1.2.1
    · exact p1.2.2.1
    · simp only [SubC_bQ0] at hw
      have a1 := SubC_aux3 hM hCW
      have a2 : (n + 1) * (Cin + 3 * L.CW + 10 + L.CW + 4 * n + 40) ≤
          (M + 1000) * (3 * (M + 1000) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
      have a3 : (M + 1000) * (3 * (M + 1000) ^ 3) + 21 ≤ (M + 1000) ^ 6 := by
        have : (M + 1000) * (3 * (M + 1000) ^ 3) = 3 * (M + 1000) ^ 4 := by ring
        rw [this]
        have b1 : 4 * (M + 1000) ^ 4 ≤ (M + 1000) ^ 5 := SubC_absorb 4 (by omega) (by norm_num)
        have b2 : (M + 1000) ^ 5 ≤ (M + 1000) ^ 6 := SubC_pow_le (by omega) (by norm_num)
        have b3 : M + 1000 ≤ (M + 1000) ^ 4 := by
          simpa using SubC_pow_le (X := M + 1000) (a := 1) (b := 4) (by omega) (by norm_num)
        omega
      omega
  · intro m hm g hPg hgE hgb hg1
    obtain ⟨p1, p2, p3⟩ := hPg
    have hmN : m < L.N := by omega
    have hv : g.ar o m = if (⟨m, hm⟩ : Fin n) ∈ D then 1 else 0 := by
      rw [p1.1]; exact hD ⟨m, hm⟩
    obtain ⟨g1, r1, hg1d⟩ : ∃ g1, Runs L O (.ld rT1 o rE) g g1 ∧
        g1 = { g with sc := upd g.sc rT1 (g.ar o m), w := g.w + (L.CW + bitSizeQ (g.ar o m)) } :=
      ⟨_, SubC_r_ld (by decide) ho (by decide) g m hgE hmN, rfl⟩
    have hfr1 : SubC_frC h g1 := by
      rw [hg1d]; exact SubC_frC_upd p1 (by decide) _ _
    obtain ⟨g', rg, ⟨q1, q2, q3, q4⟩, hw⟩ := SubC_ifEq (L := L) (O := O) (x := rT1) (y := rONE)
      (s := SubC_INNER o) (t := .skip) (by decide) (by decide) g1
      (fun g' => SubC_frC h g' ∧ g'.sc rE = ((m : ℕ) : ℚ) ∧
        g'.sc rCD = SubC_S O owner D (m + 1) ∧
        SubC_RB (g'.sc rCD) ((m + 2) * (M + 1)) ((m + 2) * (M + 1))) Cin
      (fun heq w' => by
        have hmD : (⟨m, hm⟩ : Fin n) ∈ D := by
          rw [hg1d] at heq
          simp only [upd, if_true, show ¬ (rONE = rT1) by decide, if_false, hg1, hv,
            SubC_ind_eq1] at heq
          exact heq
        obtain ⟨g'', r'', d1, d2, d3, d4, d5⟩ := SubC_evalC_inner L O owner h { g1 with w := w' }
          hc hown o ho D hD M hM hCW hownb hcost m hm hmD (SubC_frC_w hfr1 w')
          (by rw [hg1d]; simp [upd, hgE]) (by rw [hg1d]; simp [upd, p2])
          (by rw [hg1d]; simpa [upd] using p3)
        exact ⟨g'', r'', ⟨d1, d2, d3, d4⟩, d5⟩)
      (fun hne w' => by
        have hmD : (⟨m, hm⟩ : Fin n) ∉ D := by
          rw [hg1d] at hne
          simp only [upd, if_true, show ¬ (rONE = rT1) by decide, if_false, hg1, hv, Ne,
            SubC_ind_eq1] at hne
          exact hne
        refine ⟨_, Runs.skip, ⟨SubC_frC_w hfr1 w', by rw [hg1d]; simp [upd, hgE], ?_, ?_⟩,
          by simp⟩
        · rw [hg1d]; simp only [upd, show ¬ (rCD = rT1) by decide, if_false]
          rw [p2, SubC_S_skip O owner D m hm hmD]
        · rw [hg1d]; simp only [upd, show ¬ (rCD = rT1) by decide, if_false]
          exact SubC_RB_mono p3 (Nat.mul_le_mul_right _ (by omega))
            (Nat.mul_le_mul_right _ (by omega)))
    obtain ⟨-, hn1, -⟩ := SubC_frC_E q1 L hc
    refine ⟨g', Runs.seq r1 rg, ?_, q2, (SubC_frC_E q1 L hc).1, (SubC_frC_E q1 L hc).2.1, ?_⟩
    · have e1 : bitSizeQ (g.ar o m) ≤ 2 := by rw [hv]; exact SubC_bQ_ind _
      have e2 : bitSizeQ (g1.sc rT1) ≤ 2 := by rw [hg1d]; simpa [upd] using e1
      have e3 : bitSizeQ (g1.sc rONE) = 2 := by
        rw [(SubC_frC_E hfr1 L hc).2.1, SubC_bQ1]
      have e4 : g1.w = g.w + (L.CW + bitSizeQ (g.ar o m)) := by rw [hg1d]
      linarith
    · refine ⟨SubC_frC_upd q1 (by decide) _ _, by simp [upd, q3], ?_⟩
      simp only [upd, show ¬ (rCD = rE) by decide, if_false]
      have : (m + 1 + 1) * (M + 1) = (m + 2) * (M + 1) := by ring
      rw [this]; exact q4

theorem SubC_Ctx_of {L : Lay} {n : ℕ} {h h' : HS} (hc : Ctx L n h) (h0 : h'.sc rN = h.sc rN)
    (h1 : h'.sc rONE = h.sc rONE) (h2 : h'.sc rZERO = h.sc rZERO) : Ctx L n h' :=
  ⟨h0.trans hc.hn, h1.trans hc.h1, h2.trans hc.h0, hc.hN⟩

theorem evalXY_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (o : ℕ) (ho : o < 16) (hoo : o ≠ aOWN)
    (D : Finset (Fin n)) (hD : SetArr h o D) (cd : Bool) (κ : ℚ)
    (hMD : h.sc rMD = if cd then 1 else 0) (hκ : h.sc rKAP = κ)
    (M : ℕ) (σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hκb : bitSizeQ κ ≤ (M + 1000) ^ 5) (hO : OK O owner σ)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O (evalXY o) h h' ∧ h'.sc rXD = Xf O owner cd κ D ∧
      h'.sc rYD = Yf O owner cd κ D ∧ h'.sc rVD = valQ O D ∧ h'.sc rCD = costTot O owner D ∧
      Frame h h' [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, rXD, rYD] [] ∧
      h'.w ≤ h.w + (M + 1000) ^ 7 := by
  obtain ⟨r, hr, hrb⟩ := hO.val D
  obtain ⟨h1, r1, v1, ⟨f1, f2, f3, f4⟩, w1⟩ :=
    evalV_spec L O h hc o ho D hD r hr M hM hCW (hrb.trans hσ)
  have hc1 : Ctx L n h1 := SubC_Ctx_of hc (f1 _ (by decide)) (f1 _ (by decide)) (f1 _ (by decide))
  have har1 : h1.ar = h.ar := funext fun o' => f2 o' (by simp)
  obtain ⟨h2, r2, v2, ⟨g1, g2, g3, g4⟩, bcd, w2⟩ := evalC_spec L O owner h1 hc1
    (by intro e; rw [har1]; exact hown e) o ho hoo D (by intro e; rw [har1]; exact hD e) M hM hCW
    (fun i S => by obtain ⟨r', h1', h2'⟩ := hO.cost i S; exact ⟨r', h1', h2'.trans hσ⟩) hownb
  have hvq : valQ O D = r := by simp [valQ, hr]
  have hVD2 : h2.sc rVD = r := by rw [g1 _ (by decide), v1]
  have hMD2 : h2.sc rMD = if cd then 1 else 0 := by
    rw [g1 _ (by decide), f1 _ (by decide), hMD]
  have hκ2 : h2.sc rKAP = κ := by rw [g1 _ (by decide), f1 _ (by decide), hκ]
  have hone2 : h2.sc rONE = 1 := by rw [g1 _ (by decide), f1 _ (by decide), hc.h1]
  have hzero2 : h2.sc rZERO = 0 := by rw [g1 _ (by decide), f1 _ (by decide), hc.h0]
  set X5 := (M + 1000) ^ 5 with hX5
  set X3 := (M + 1000) ^ 3 with hX3
  have hX35 : X3 ≤ X5 := SubC_pow_le (by omega) (by norm_num)
  have hMX : M ≤ X3 := by
    have : M + 1000 ≤ (M + 1000) ^ 3 := by
      simpa using SubC_pow_le (X := M + 1000) (a := 1) (b := 3) (by omega) (by norm_num)
    omega
  obtain ⟨h3, r3, hQ, w3⟩ := SubC_ite (L := L) (O := O) (x := rMD) (y := rONE)
    (s := seqs [.add rXD rCD rZERO, .add rYD rVD rZERO])
    (t := seqs [.add rXD rVD rZERO, .mul rT1 rKAP rCD, .sub rYD rVD rT1]) (by decide) (by decide) h2
    (fun g => g.sc rXD = Xf O owner cd κ D ∧ g.sc rYD = Yf O owner cd κ D ∧
      g.sc rVD = r ∧ g.sc rCD = costTot O owner D ∧ g.ar = h2.ar ∧ g.out = h2.out ∧
      g.olen = h2.olen ∧ ∀ j, j ≠ rXD → j ≠ rYD → j ≠ rT1 → g.sc j = h2.sc j)
    (20 * X5 + 200)
    (fun hlt w' => by
      have hcd : cd = false := by
        cases cd
        · rfl
        · simp [hMD2, hone2] at hlt
      subst hcd
      refine ⟨_, Runs.seq (SubC_r_add (by decide) (by decide) (by decide) _)
        (SubC_r_add (by decide) (by decide) (by decide) _), ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩, ?_⟩
      · simp [upd, hzero2, v2, Xf]
      · simp [upd, hzero2, hVD2, Yf, hvq]
      · simp [upd, hVD2]
      · simp [upd, v2]
      · intro j a1 a2 a3; simp [upd, a1, a2]
      · simp only [upd, if_true, show ¬ (rCD = rXD) by decide, show ¬ (rZERO = rXD) by decide,
          show ¬ (rVD = rXD) by decide, if_false, hzero2, add_zero, SubC_bQ0, hVD2]
        omega)
    (fun hge w' => by
      have hcd : cd = true := by
        cases cd
        · simp [hMD2, hone2] at hge
        · rfl
      subst hcd
      have e1 := SubC_bQ_mul κ (costTot O owner D)
      have e2 := SubC_bQ_sub r (κ * costTot O owner D)
      rw [v2] at bcd
      refine ⟨_, Runs.seq (SubC_r_add (by decide) (by decide) (by decide) _)
        (Runs.seq (SubC_r_mul (by decide) (by decide) (by decide) _)
          (SubC_r_sub (by decide) (by decide) (by decide) _)),
        ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩, ?_⟩
      · simp [upd, hzero2, hVD2, Xf, hvq]
      · simp [upd, hVD2, Yf, hvq, hκ2, v2]
      · simp [upd, hVD2]
      · simp [upd, v2]
      · intro j a1 a2 a3; simp [upd, a1, a2, a3]
      · simp only [upd, if_true, show ¬ (rVD = rXD) by decide, show ¬ (rZERO = rXD) by decide,
          show ¬ (rKAP = rXD) by decide, show ¬ (rCD = rXD) by decide,
          show ¬ (rVD = rT1) by decide, show ¬ (rKAP = rT1) by decide,
          show ¬ (rCD = rT1) by decide, if_false, hzero2, add_zero, SubC_bQ0, hVD2, hκ2, v2]
        omega)
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
  refine ⟨h3, Runs.seq r1 (Runs.seq r2 r3), q1, q2, by rw [q3, hvq], q4,
    ⟨fun j hj => ?_, fun o' _ => ?_, ?_, ?_⟩, ?_⟩
  · simp at hj
    rw [q8 j hj.2.2.2.2.2.2.2.2.1 hj.2.2.2.2.2.2.2.2.2 hj.2.2.1,
      g1 j (by simp; omega), f1 j (by simp; omega)]
  · rw [q5, g2 o' (by simp), f2 o' (by simp)]
  · rw [q6, g3, f3]
  · rw [q7, g4, f4]
  · have e1 : bitSizeQ (h2.sc rMD) ≤ 2 := by
      rw [hMD2]; split_ifs <;> simp [SubC_bQ0, SubC_bQ1]
    have e2 : bitSizeQ (h2.sc rONE) = 2 := by rw [hone2, SubC_bQ1]
    have hl := SubC_lin_le5 M
    have a1 : (M + 1000) ^ 6 ≤ (M + 1000) ^ 7 := SubC_pow_le (by omega) (by norm_num)
    have a2 : 30 * X5 ≤ (M + 1000) ^ 6 := SubC_absorb 5 (by omega) (by norm_num)
    have a3 : 2 * (M + 1000) ^ 6 ≤ (M + 1000) ^ 7 := SubC_absorb 6 (by omega) (by norm_num)
    omega

theorem SubC_ansD_enc {n : ℕ} (O : Oracle) (p : ℚ) (A D : Finset (Fin n))
    (hD : O (0 :: p :: encSet A) = encSet D) : ansD O p A = D := by
  ext e
  simp only [ansD, mem_filter, mem_univ, true_and, hD, SubC_encSet_getD D e e.2]
  split_ifs with h <;> simp [h]

theorem probe_spec (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (h : HS)
    (hc : Ctx L n h) (hown : OwnArr h owner) (A : Finset (Fin n)) (hA : SetArr h aSA A)
    (cd : Bool) (κ t : ℚ) (hMD : h.sc rMD = if cd then 1 else 0) (hκ : h.sc rKAP = κ)
    (ht : h.sc rTT = t) (ht0 : 0 ≤ t) (ht1 : cd = true → t < 1) (hκ0 : 0 ≤ κ)
    (M : ℕ) (σ : ℕ) (hσ : σ ≤ M) (hM : n ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hκb : bitSizeQ κ ≤ (M + 1000) ^ 5) (htb : bitSizeQ t ≤ (M + 1000) ^ 5) (hO : OK O owner σ)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O probe h h' ∧ SetArr h' aDD (ansF O cd κ A t) ∧
      ansF O cd κ A t ⊆ A ∧ h'.sc rPR = priceF cd κ t ∧
      h'.sc rXD = Xf O owner cd κ (ansF O cd κ A t) ∧ h'.sc rYD = Yf O owner cd κ (ansF O cd κ A t) ∧
      Frame h h' [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, rXD, rYD, rPR] [aDD] ∧
      h'.w ≤ h.w + (M + 1000) ^ 8 := by
  obtain ⟨h1, r1, p1, ⟨f1, f2, f3, f4⟩, -, -, pb, w1⟩ :=
    price_spec L O h hc cd κ t hMD hκ ht M hM hCW hκb htb
  have hp0 : 0 ≤ priceF cd κ t := by
    cases cd
    · simpa [priceF] using ht0
    · simp only [priceF, if_true]
      exact div_nonneg hκ0 (by linarith [ht1 rfl])
  obtain ⟨D, hDA, hDq⟩ := hO.dem (priceF cd κ t) A hp0
  have hc1 : Ctx L n h1 := SubC_Ctx_of hc (f1 _ (by decide)) (f1 _ (by decide)) (f1 _ (by decide))
  have har1 : h1.ar = h.ar := funext fun o' => f2 o' (by simp)
  obtain ⟨h2, r2, sD, ⟨g1, g2, g3, g4⟩, w2⟩ := demq_spec L O h1 hc1 A D
    (by intro e; rw [har1]; exact hA e) (by rw [p1]; exact hDq) M hM hCW pb
  have hc2 : Ctx L n h2 := SubC_Ctx_of hc1 (g1 _ (by decide)) (g1 _ (by decide)) (g1 _ (by decide))
  have hown2 : OwnArr h2 owner := by
    intro e; rw [g2 aOWN (by decide), har1]; exact hown e
  have hansF : ansF O cd κ A t = D := SubC_ansD_enc O _ A D hDq
  obtain ⟨h3, r3, x1, x2, -, -, ⟨k1, k2, k3, k4⟩, w3⟩ := evalXY_spec L O owner h2 hc2 hown2
    aDD (by decide) (by decide) D sD cd κ
    (by rw [g1 _ (by decide), f1 _ (by decide), hMD]) (by rw [g1 _ (by decide), f1 _ (by decide), hκ])
    M σ hσ hM hCW hκb hO hownb
  rw [hansF]
  refine ⟨h3, Runs.seq r1 (Runs.seq r2 r3), ?_, hDA, ?_, x1, x2, ⟨fun j hj => ?_, fun o' ho' => ?_,
    ?_, ?_⟩, ?_⟩
  · intro e; rw [k2 aDD (by simp)]; exact sD e
  · rw [k1 _ (by decide), g1 _ (by decide), p1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11⟩ := hj
    have m1 : j ∉ [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, rXD, rYD] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10⟩
    have m2 : j ∉ [rE, rT1, rT2] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨j1, j3, j4⟩
    have m3 : j ∉ [rT1, rPR] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨j3, j11⟩
    rw [k1 j m1, g1 j m2, f1 j m3]
  · simp at ho'
    rw [k2 o' (by simp), g2 o' (by simp; exact ho'), f2 o' (by simp)]
  · rw [k3, g3, f3]
  · rw [k4, g4, f4]
  · have a1 : (M + 1000) ^ 6 ≤ (M + 1000) ^ 7 := SubC_pow_le (by omega) (by norm_num)
    have a2 : 3 * (M + 1000) ^ 7 ≤ (M + 1000) ^ 8 := SubC_absorb 7 (by omega) (by norm_num)
    omega

end P47



namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

end P47



namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

def SBD_Ht (a : ℕ) (q : ℚ) : Prop :=
  ∃ p : ℤ, ∃ d : ℕ, 0 < d ∧ p.natAbs ≤ 2 ^ a ∧ d ≤ 2 ^ a ∧ q = (p : ℚ) / (d : ℚ)

theorem SBD_Ht_mono {a b : ℕ} {q : ℚ} (hab : a ≤ b) (h : SBD_Ht a q) : SBD_Ht b q := by
  obtain ⟨p, d, hd, hp, hd2, rfl⟩ := h
  have : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  exact ⟨p, d, hd, hp.trans this, hd2.trans this, rfl⟩

theorem SBD_Ht_of_bQ {q : ℚ} {s : ℕ} (h : bitSizeQ q ≤ s) : SBD_Ht s q := by
  unfold bitSizeQ at h
  refine ⟨q.num, q.den, q.den_pos, ?_, ?_, (Rat.num_div_den q).symm⟩
  · have h1 := Nat.lt_size_self q.num.natAbs
    have h2 : 2 ^ Nat.size q.num.natAbs ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have h1 := Nat.lt_size_self q.den
    have h2 : 2 ^ Nat.size q.den ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem SBD_size_le {x a : ℕ} (h : x ≤ 2 ^ a) : Nat.size x ≤ a + 1 := by
  rw [Nat.size_le]
  calc x ≤ 2 ^ a := h
    _ < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem SBD_bQ_of_Ht {a : ℕ} {q : ℚ} (h : SBD_Ht a q) : bitSizeQ q ≤ 2 * a + 2 := by
  obtain ⟨p, d, hd, hp, hd2, rfl⟩ := h
  have hq : (p : ℚ) / (d : ℚ) = Rat.divInt p (d : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [hq]
  unfold bitSizeQ
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : (Rat.divInt p d).den ≤ d := by
    have := Rat.den_dvd p d
    have h' : ((Rat.divInt p d).den : ℤ) ≤ d := Int.le_of_dvd (by exact_mod_cast hd) this
    exact_mod_cast h'
  have h2 : (Rat.divInt p d).num.natAbs ≤ p.natAbs := by
    by_cases hp0 : p = 0
    · subst hp0; simp
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hp0)
        (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd p hd0))
  have := SBD_size_le (h2.trans hp)
  have := SBD_size_le (h1.trans hd2)
  omega

theorem SBD_pos_ge {a : ℕ} {q : ℚ} (h : SBD_Ht a q) (hq : 0 < q) : 1 / (2 : ℚ) ^ a ≤ q := by
  obtain ⟨p, d, hd, hp, hd2, rfl⟩ := h
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hp1 : (0 : ℚ) < p := by
    by_contra hc
    push Not at hc
    have : (p : ℚ) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hdq.le
    linarith
  have hp1' : (1 : ℚ) ≤ p := by
    have : (0 : ℤ) < p := by exact_mod_cast hp1
    exact_mod_cast this
  have hd2' : (d : ℚ) ≤ 2 ^ a := by exact_mod_cast hd2
  rw [div_le_div_iff₀ (by positivity) hdq]
  nlinarith

theorem SBD_Ht_zero (a : ℕ) : SBD_Ht a 0 :=
  ⟨0, 1, by norm_num, by simp, Nat.one_le_two_pow, by simp⟩

theorem SBD_Ht_int {a : ℕ} (z : ℤ) (hz : z.natAbs ≤ 2 ^ a) : SBD_Ht a (z : ℚ) :=
  ⟨z, 1, by norm_num, hz, Nat.one_le_two_pow, by simp⟩

theorem SBD_Ht_one (a : ℕ) : SBD_Ht a 1 := by
  have := SBD_Ht_int (a := a) 1 (by simp [Nat.one_le_two_pow])
  simpa using this

theorem SBD_Ht_neg {a : ℕ} {q : ℚ} (h : SBD_Ht a q) : SBD_Ht a (-q) := by
  obtain ⟨p, d, hd, hp, hd2, rfl⟩ := h
  exact ⟨-p, d, hd, by simpa using hp, hd2, by push_cast; ring⟩

theorem SBD_Ht_mul {a b : ℕ} {x y : ℚ} (hx : SBD_Ht a x) (hy : SBD_Ht b y) :
    SBD_Ht (a + b) (x * y) := by
  obtain ⟨p1, d1, hd1, hp1, hd1', rfl⟩ := hx
  obtain ⟨p2, d2, hd2, hp2, hd2', rfl⟩ := hy
  refine ⟨p1 * p2, d1 * d2, Nat.mul_pos hd1 hd2, ?_, ?_, ?_⟩
  · rw [Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul hp1 hp2
  · rw [pow_add]; exact Nat.mul_le_mul hd1' hd2'
  · push_cast
    rw [div_mul_div_comm]

theorem SBD_Ht_add {a b : ℕ} {x y : ℚ} (hx : SBD_Ht a x) (hy : SBD_Ht b y) :
    SBD_Ht (a + b + 1) (x + y) := by
  obtain ⟨p1, d1, hd1, hp1, hd1', rfl⟩ := hx
  obtain ⟨p2, d2, hd2, hp2, hd2', rfl⟩ := hy
  refine ⟨p1 * d2 + p2 * d1, d1 * d2, Nat.mul_pos hd1 hd2, ?_, ?_, ?_⟩
  · have e1 : (p1 * (d2 : ℤ)).natAbs ≤ 2 ^ a * 2 ^ b := by
      rw [Int.natAbs_mul]; simp only [Int.natAbs_natCast]; exact Nat.mul_le_mul hp1 hd2'
    have e2 : (p2 * (d1 : ℤ)).natAbs ≤ 2 ^ a * 2 ^ b := by
      rw [Int.natAbs_mul]; simp only [Int.natAbs_natCast]
      rw [Nat.mul_comm (2 ^ a)]; exact Nat.mul_le_mul hp2 hd1'
    have := Int.natAbs_add_le (p1 * d2) (p2 * d1)
    rw [pow_succ, pow_add]; omega
  · rw [pow_succ, pow_add]
    have := Nat.mul_le_mul hd1' hd2'
    omega
  · have : (d1 : ℚ) ≠ 0 := by exact_mod_cast hd1.ne'
    have : (d2 : ℚ) ≠ 0 := by exact_mod_cast hd2.ne'
    push_cast
    field_simp

theorem SBD_Ht_sub {a b : ℕ} {x y : ℚ} (hx : SBD_Ht a x) (hy : SBD_Ht b y) :
    SBD_Ht (a + b + 1) (x - y) := by
  rw [sub_eq_add_neg]; exact SBD_Ht_add hx (SBD_Ht_neg hy)

theorem SBD_Ht_inv {a : ℕ} {x : ℚ} (hx : SBD_Ht a x) : SBD_Ht a x⁻¹ := by
  obtain ⟨p, d, hd, hp, hd', rfl⟩ := hx
  rcases lt_trichotomy p 0 with h | h | h
  · refine ⟨-(d : ℤ), p.natAbs, by omega, by simpa using hd', hp, ?_⟩
    have : ((p.natAbs : ℕ) : ℚ) = -p := by
      rw [Nat.cast_natAbs]; push_cast; exact abs_of_neg (by exact_mod_cast h)
    rw [this, inv_div]; push_cast
    rw [neg_div_neg_eq]
  · subst h; simpa using SBD_Ht_zero a
  · refine ⟨(d : ℤ), p.natAbs, by omega, by simpa using hd', hp, ?_⟩
    have : ((p.natAbs : ℕ) : ℚ) = p := by
      rw [Nat.cast_natAbs]; push_cast; exact abs_of_pos (by exact_mod_cast h)
    rw [this, inv_div]; push_cast; rfl

theorem SBD_Ht_div {a b : ℕ} {x y : ℚ} (hx : SBD_Ht a x) (hy : SBD_Ht b y) :
    SBD_Ht (a + b) (x / y) := by
  rw [div_eq_mul_inv]; exact SBD_Ht_mul hx (SBD_Ht_inv hy)

theorem SBD_Ht_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) {a m : ℕ} (hm : s.card ≤ m)
    (hf : ∀ i ∈ s, SBD_Ht a (f i)) : SBD_Ht (m * (a + 1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simpa using SBD_Ht_zero _
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    rw [Finset.card_insert_of_notMem hj] at hm
    have h1 := ih (m := m - 1) (by omega) (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 := SBD_Ht_add (hf j (Finset.mem_insert_self j s)) h1
    refine SBD_Ht_mono ?_ h2
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith

theorem SBD_Ht_dyadic {a j e : ℕ} (ha : a ≤ 2 ^ (e + j)) :
    SBD_Ht (e + j) ((a : ℚ) / 2 ^ j) := by
  refine ⟨a, 2 ^ j, by positivity, by simpa using ha, Nat.pow_le_pow_right (by norm_num) (by omega), ?_⟩
  push_cast; rfl

theorem SBD_abs_le {a : ℕ} {q : ℚ} (h : SBD_Ht a q) : |q| ≤ 2 ^ a := by
  obtain ⟨p, d, hd, hp, hd2, rfl⟩ := h
  have hdq : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hp' : |(p : ℚ)| ≤ 2 ^ a := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hp
  rw [abs_div, abs_of_pos (by linarith : (0 : ℚ) < d)]
  calc |(p : ℚ)| / d ≤ |(p : ℚ)| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) one_pos hdq
    _ ≤ 2 ^ a := by simpa using hp'

section Abstract
variable {n : ℕ}

def SBD_Opt (X Y : Finset (Fin n) → ℚ) (A : Finset (Fin n)) (t : ℚ) (D : Finset (Fin n)) :
    Prop :=
  D ⊆ A ∧ ∀ T, T ⊆ A → Y T - t * X T ≤ Y D - t * X D

def SBD_Inv (X Y : Finset (Fin n) → ℚ) (A : Finset (Fin n)) (β : ℚ) (cd : Bool) (e j : ℕ)
    (s : SSt n) : Prop :=
  ∃ a : ℕ, s.lo = (a : ℚ) / 2 ^ j ∧ s.hi = ((a : ℚ) + 2 ^ e) / 2 ^ j ∧ a + 2 ^ e ≤ 2 ^ (e + j) ∧
    SBD_Opt X Y A s.lo s.Dlo ∧ SBD_Opt X Y A s.hi s.Dhi ∧ β < X s.Dlo ∧ X s.Dhi ≤ β ∧
    (cd = true → s.hi ≤ 1)

theorem SBD_iter_succ (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (β : ℚ) (cd : Bool)
    (j : ℕ) (s : SSt n) :
    iter ans X Y β cd (j + 1) s = match round ans X Y β cd (iter ans X Y β cd j s) with
      | none => iter ans X Y β cd j s
      | some s' => s' := by
  induction j generalizing s with
  | zero => simp only [iter]; cases round ans X Y β cd s <;> rfl
  | succ j ih =>
    rw [iter]
    cases h : round ans X Y β cd s with
    | none => simp [iter, h]
    | some s' => simp only; rw [ih s']; simp [iter, h]

theorem SBD_iter_stop (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (β : ℚ) (cd : Bool)
    (s : SSt n) (R : ℕ) (hR : round ans X Y β cd (iter ans X Y β cd R s) = none) :
    ∀ m, iter ans X Y β cd (R + m) s = iter ans X Y β cd R s := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, SBD_iter_succ, ih, hR]

theorem SBD_gap_num (xl yl xh yh xs ys l h μ : ℚ) (hx : xh < xl) (hμ : μ * (xl - xh) = yl - yh)
    (h1 : ys - l * xs ≤ yl - l * xl) (h2 : ys - h * xs ≤ yh - h * xh)
    (h3 : yl - μ * xl < ys - μ * xs)
    (h4 : yh - l * xh ≤ yl - l * xl) (h5 : yl - h * xl ≤ yh - h * xh) :
    0 < (ys - yh) / (xs - xh) - (yl - ys) / (xl - xs) ∧
      (ys - yh) / (xs - xh) - (yl - ys) / (xl - xs) ≤ h - l := by
  have hd : 0 < xl - xh := by linarith
  have hμl : l ≤ μ := by
    by_contra hc; push Not at hc
    have : μ * (xl - xh) < l * (xl - xh) := mul_lt_mul_of_pos_right hc hd
    linarith
  have hμh : μ ≤ h := by
    by_contra hc; push Not at hc
    have : h * (xl - xh) < μ * (xl - xh) := mul_lt_mul_of_pos_right hc hd
    linarith

  have hA : 0 < (μ - l) * (xl - xs) := by nlinarith
  have hxs1 : 0 < xl - xs := by
    rcases lt_or_eq_of_le hμl with h' | h'
    · exact pos_of_mul_pos_right hA (by linarith) |> fun h => by
        by_contra hc; push Not at hc; nlinarith
    · rw [h'] at hA; simp at hA
  have hB : 0 < (h - μ) * (xs - xh) := by nlinarith
  have hxs2 : 0 < xs - xh := by
    rcases lt_or_eq_of_le hμh with h' | h'
    · by_contra hc; push Not at hc; nlinarith
    · rw [h'] at hB; simp at hB
  have b1l : l ≤ (yl - ys) / (xl - xs) := by rw [le_div_iff₀ hxs1]; linarith
  have b1u : (yl - ys) / (xl - xs) < μ := by rw [div_lt_iff₀ hxs1]; linarith
  have b2l : μ < (ys - yh) / (xs - xh) := by rw [lt_div_iff₀ hxs2]; nlinarith
  have b2u : (ys - yh) / (xs - xh) ≤ h := by rw [div_le_iff₀ hxs2]; linarith
  constructor <;> linarith

theorem SBD_slope_ge (X Y : Finset (Fin n) → ℚ) (A : Finset (Fin n)) (β : ℚ) (s : SSt n)
    (hOl : SBD_Opt X Y A s.lo s.Dlo) (hOh : SBD_Opt X Y A s.hi s.Dhi)
    (hbl : β < X s.Dlo) (hbh : X s.Dhi ≤ β) :
    s.lo ≤ slope X Y s ∧ slope X Y s * (X s.Dlo - X s.Dhi) = Y s.Dlo - Y s.Dhi := by
  have hd : 0 < X s.Dlo - X s.Dhi := by linarith
  have heq : slope X Y s * (X s.Dlo - X s.Dhi) = Y s.Dlo - Y s.Dhi := by
    unfold slope; field_simp
  refine ⟨?_, heq⟩
  have h4 := hOl.2 s.Dhi hOh.1
  by_contra hc; push Not at hc
  have : slope X Y s * (X s.Dlo - X s.Dhi) < s.lo * (X s.Dlo - X s.Dhi) :=
    mul_lt_mul_of_pos_right hc hd
  linarith

theorem SBD_slope_Ht (X Y : Finset (Fin n) → ℚ) (s : SSt n) {xb yb : ℕ}
    (hx : ∀ S, SBD_Ht xb (X S)) (hy : ∀ S, SBD_Ht yb (Y S)) :
    SBD_Ht (2 * xb + 2 * yb + 2) (slope X Y s) := by
  unfold slope
  exact SBD_Ht_mono (by omega) (SBD_Ht_div (SBD_Ht_sub (hy _) (hy _)) (SBD_Ht_sub (hx _) (hx _)))

theorem SBD_round_some (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (β : ℚ)
    (cd : Bool) (s s' : SSt n) (hr : round ans X Y β cd s = some s') :
    (cd = true → slope X Y s < 1) ∧
    Y s.Dlo - slope X Y s * X s.Dlo < Y (ans (slope X Y s)) - slope X Y s * X (ans (slope X Y s)) := by
  unfold round at hr
  split_ifs at hr with hc1 hc2
  · refine ⟨fun h => ?_, hc2⟩
    by_contra hc; exact hc1 ⟨h, hc⟩
  · refine ⟨fun h => ?_, hc2⟩
    by_contra hc; exact hc1 ⟨h, hc⟩

theorem SBD_bound (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (A : Finset (Fin n))
    (β : ℚ) (cd : Bool) (e j : ℕ) (s s' : SSt n) {xb yb : ℕ}
    (hx : ∀ S, SBD_Ht xb (X S)) (hy : ∀ S, SBD_Ht yb (Y S))
    (hopt : ∀ t, 0 ≤ t → (cd = true → t < 1) → SBD_Opt X Y A t (ans t))
    (hinv : SBD_Inv X Y A β cd e j s) (hr : round ans X Y β cd s = some s') :
    j ≤ e + (4 * xb + 4 * yb + 5) := by
  obtain ⟨hμv, hc2⟩ := SBD_round_some ans X Y β cd s s' hr
  obtain ⟨a, hlo, hhi, ha, hOl, hOh, hbl, hbh, hcd⟩ := hinv
  obtain ⟨hμl, hμeq⟩ := SBD_slope_ge X Y A β s hOl hOh hbl hbh
  have h2j : (0 : ℚ) < 2 ^ j := by positivity
  have hlo0 : 0 ≤ s.lo := by rw [hlo]; positivity
  have hdiff : s.hi - s.lo = 2 ^ e / 2 ^ j := by rw [hlo, hhi]; ring
  have hsO := hopt _ (le_trans hlo0 hμl) hμv
  obtain ⟨g1, g2⟩ := SBD_gap_num (X s.Dlo) (Y s.Dlo) (X s.Dhi) (Y s.Dhi)
    (X (ans (slope X Y s))) (Y (ans (slope X Y s))) s.lo s.hi (slope X Y s) (by linarith) hμeq
    (hOl.2 _ hsO.1) (hOh.2 _ hsO.1) hc2 (hOl.2 _ hOh.1) (hOh.2 _ hOl.1)
  have hH := SBD_Ht_mono (b := 4 * xb + 4 * yb + 5) (by omega)
    (SBD_Ht_sub (SBD_Ht_div (SBD_Ht_sub (hy (ans (slope X Y s))) (hy s.Dhi))
        (SBD_Ht_sub (hx (ans (slope X Y s))) (hx s.Dhi)))
      (SBD_Ht_div (SBD_Ht_sub (hy s.Dlo) (hy (ans (slope X Y s))))
        (SBD_Ht_sub (hx s.Dlo) (hx (ans (slope X Y s))))))
  have h1 := SBD_pos_ge hH g1
  have key : (1 : ℚ) / 2 ^ (4 * xb + 4 * yb + 5) ≤ 2 ^ e / 2 ^ j := by linarith
  rw [div_le_div_iff₀ (by positivity) h2j] at key
  have h3 : (2 : ℚ) ^ j ≤ 2 ^ (e + (4 * xb + 4 * yb + 5)) := by rw [pow_add]; linarith
  have h4 : 2 ^ j ≤ 2 ^ (e + (4 * xb + 4 * yb + 5)) := by exact_mod_cast h3
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h4

theorem SBD_step (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (A : Finset (Fin n))
    (β : ℚ) (cd : Bool) (e j : ℕ) (s s' : SSt n) {xb yb : ℕ}
    (hx : ∀ S, SBD_Ht xb (X S)) (hy : ∀ S, SBD_Ht yb (Y S))
    (hopt : ∀ t, 0 ≤ t → (cd = true → t < 1) → SBD_Opt X Y A t (ans t))
    (hinv : SBD_Inv X Y A β cd e j s) (hr : round ans X Y β cd s = some s') :
    SBD_Inv X Y A β cd e (j + 1) s' ∧ j ≤ e + (4 * xb + 4 * yb + 5) := by
  have hb := SBD_bound ans X Y A β cd e j s s' hx hy hopt hinv hr
  obtain ⟨a, hlo, hhi, ha, hOl, hOh, hbl, hbh, hcd⟩ := hinv
  obtain ⟨hμl, hμeq⟩ := SBD_slope_ge X Y A β s hOl hOh hbl hbh
  have h2j : (0 : ℚ) < 2 ^ j := by positivity
  have h2e : (0 : ℚ) < 2 ^ e := by positivity
  have hlo0 : 0 ≤ s.lo := by rw [hlo]; positivity
  have hlohi : s.lo < s.hi := by
    rw [hlo, hhi]; apply div_lt_div_of_pos_right _ h2j; linarith
  have hdiff : s.hi - s.lo = 2 ^ e / 2 ^ j := by rw [hlo, hhi]; ring
  have hmid0 : 0 ≤ (s.lo + s.hi) / 2 := by linarith
  have hmid1 : cd = true → (s.lo + s.hi) / 2 < 1 := fun h => by have := hcd h; linarith
  have hmidO := hopt _ hmid0 hmid1
  unfold round at hr
  split_ifs at hr with hc1 hc2 hc3
  · refine ⟨?_, hb⟩
    · cases hr
      refine ⟨2 * a + 2 ^ e, ?_, ?_, ?_, hmidO, hOh, hc3, hbh, hcd⟩
      · simp only; rw [hlo, hhi]; push_cast; rw [pow_succ]; field_simp; ring
      · simp only; rw [hhi]; push_cast; rw [pow_succ]; field_simp; ring
      · rw [show e + (j + 1) = (e + j) + 1 by omega, pow_succ]
        have : 0 < 2 ^ e := by positivity
        omega
  · cases hr
    refine ⟨?_, hb⟩
    refine ⟨2 * a, ?_, ?_, ?_, hOl, hmidO, hbl, not_lt.mp hc3, fun h => by
      have := hcd h; simp only; linarith⟩
    · simp only; rw [hlo]; push_cast; rw [pow_succ]; field_simp
    · simp only; rw [hlo, hhi]; push_cast; rw [pow_succ]; field_simp; ring
    · rw [show e + (j + 1) = (e + j) + 1 by omega, pow_succ]
      have : 2 ^ e ≤ 2 ^ (e + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 0 < 2 ^ e := by positivity
      omega

theorem SBD_inv_all (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (A : Finset (Fin n))
    (β : ℚ) (cd : Bool) (e : ℕ) (s0 : SSt n) {xb yb : ℕ}
    (hx : ∀ S, SBD_Ht xb (X S)) (hy : ∀ S, SBD_Ht yb (Y S))
    (hopt : ∀ t, 0 ≤ t → (cd = true → t < 1) → SBD_Opt X Y A t (ans t))
    (h0 : SBD_Inv X Y A β cd e 0 s0) :
    ∀ j, (∀ i < j, (round ans X Y β cd (iter ans X Y β cd i s0)).isSome) →
      SBD_Inv X Y A β cd e j (iter ans X Y β cd j s0) := by
  intro j
  induction j with
  | zero => intro _; simpa [iter] using h0
  | succ j ih =>
    intro hs
    have hj := ih (fun i hi => hs i (by omega))
    have hsj := hs j (by omega)
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hsj
    rw [SBD_iter_succ, hs']
    exact (SBD_step ans X Y A β cd e j _ s' hx hy hopt hj hs').1

theorem SBD_run (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (A : Finset (Fin n))
    (β : ℚ) (cd : Bool) (e : ℕ) (s0 : SSt n) {xb yb : ℕ}
    (hx : ∀ S, SBD_Ht xb (X S)) (hy : ∀ S, SBD_Ht yb (Y S))
    (hopt : ∀ t, 0 ≤ t → (cd = true → t < 1) → SBD_Opt X Y A t (ans t))
    (h0 : SBD_Inv X Y A β cd e 0 s0) :
    ∃ R, R ≤ e + (4 * xb + 4 * yb + 5) + 1 ∧
      (∀ j < R, (round ans X Y β cd (iter ans X Y β cd j s0)).isSome) ∧
      round ans X Y β cd (iter ans X Y β cd R s0) = none ∧
      ∀ j ≤ R, SBD_Inv X Y A β cd e j (iter ans X Y β cd j s0) := by
  classical
  have hall := SBD_inv_all ans X Y A β cd e s0 hx hy hopt h0
  have hex : ∃ j, round ans X Y β cd (iter ans X Y β cd j s0) = none := by
    by_contra hc
    push Not at hc
    have hs : ∀ i, (round ans X Y β cd (iter ans X Y β cd i s0)).isSome :=
      fun i => Option.isSome_iff_ne_none.mpr (hc i)
    set J := e + (4 * xb + 4 * yb + 5) + 1
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (hs J)
    have := SBD_bound ans X Y A β cd e J _ s' hx hy hopt (hall J (fun i _ => hs i)) hs'
    omega
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex, ?_⟩
  · by_contra hc
    push Not at hc
    set J := e + (4 * xb + 4 * yb + 5) + 1
    have hs : ∀ i ≤ J, (round ans X Y β cd (iter ans X Y β cd i s0)).isSome :=
      fun i hi => Option.isSome_iff_ne_none.mpr (Nat.find_min hex (by omega))
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (hs J le_rfl)
    have := SBD_bound ans X Y A β cd e J _ s' hx hy hopt
      (hall J (fun i hi => hs i hi.le)) hs'
    omega
  · intro j hj
    exact Option.isSome_iff_ne_none.mpr (Nat.find_min hex hj)
  · intro j hj
    apply hall j
    intro i hi
    exact Option.isSome_iff_ne_none.mpr (Nat.find_min hex (by omega))

end Abstract

theorem SBD_dbl {n : ℕ} (ans : ℚ → Finset (Fin n)) (X : Finset (Fin n) → ℚ) (β : ℚ) (d : ℕ)
    (hlt : ∀ j < d, β < X (ans (2 ^ j))) (hd : ¬ β < X (ans (2 ^ d))) :
    ∀ f i, i ≤ d → dbl ans X β f (2 ^ i) = 2 ^ (min (i + f) d) := by
  intro f
  induction f with
  | zero => intro i hi; simp [dbl, Nat.min_eq_left hi]
  | succ f ih =>
    intro i hi
    rcases lt_or_eq_of_le hi with h | h
    · simp only [dbl, if_pos (hlt i h)]
      rw [← pow_succ', ih (i + 1) (by omega)]
      congr 2; omega
    · subst h
      simp only [dbl, if_neg hd]
      congr 1; omega

section Oracle
variable {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k) (O : Oracle)

theorem SBD_valQ (σ : ℕ) (hrat : IsRatInstance σ v c) (hO : IsInstanceOracle owner v c O)
    (S : Finset (Fin n)) : ((valQ O S : ℚ) : ℝ) = v S ∧ bitSizeQ (valQ O S) ≤ σ := by
  obtain ⟨r, hr, hrv⟩ := hO.2.1 S
  obtain ⟨q, hq, hqb⟩ := hrat.1 S
  have : r = q := by exact_mod_cast hrv.trans hq.symm
  subst this
  unfold valQ; rw [hr]
  exact ⟨hrv, hqb⟩

theorem SBD_costQ (σ : ℕ) (hrat : IsRatInstance σ v c) (hO : IsInstanceOracle owner v c O)
    (i : Fin k) (S : Finset (Fin n)) :
    ((costQ O (i : ℕ) S : ℚ) : ℝ) = c i S ∧ bitSizeQ (costQ O (i : ℕ) S) ≤ σ := by
  obtain ⟨r, hr, hrv⟩ := hO.2.2 i S
  obtain ⟨q, hq, hqb⟩ := hrat.2 i S
  have : r = q := by exact_mod_cast hrv.trans hq.symm
  subst this
  unfold costQ; rw [hr]
  exact ⟨hrv, hqb⟩

theorem SBD_costTot (σ : ℕ) (hc : ∀ i, IsCostFn owner i (c i)) (hrat : IsRatInstance σ v c)
    (hO : IsInstanceOracle owner v c O) (S : Finset (Fin n)) :
    ((costTot O owner S : ℚ) : ℝ) = totalCost owner c S ∧
      SBD_Ht (n * (σ + 1)) (costTot O owner S) := by
  classical
  constructor
  · unfold costTot totalCost
    push_cast
    rw [Finset.sum_subset (Finset.subset_univ (S.image owner))]
    · apply Finset.sum_congr rfl
      intro i _
      exact (SBD_costQ owner v c O σ hrat hO i _).1
    · intro i _ hi
      have : S ∩ G owner i = ∅ := by
        ext e
        simp only [Finset.mem_inter, G, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro he heq
        exact hi (heq ▸ Finset.mem_image_of_mem owner he)
      rw [this, (SBD_costQ owner v c O σ hrat hO i _).1]; exact (hc i).2.1
  · unfold costTot
    apply SBD_Ht_sum
    · exact (Finset.card_image_le).trans ((Finset.card_le_univ S).trans (by simp))
    · intro i _
      exact SBD_Ht_of_bQ (SBD_costQ owner v c O σ hrat hO i _).2

theorem SBD_ansD (hO : IsInstanceOracle owner v c O) (p : ℚ) (A : Finset (Fin n)) (hp : 0 ≤ p) :
    ansD O p A ⊆ A ∧ ∀ T, T ⊆ A → v T - p * totalCost owner c T ≤
      v (ansD O p A) - p * totalCost owner c (ansD O p A) := by
  obtain ⟨D, hD, hDA, hopt⟩ := hO.1 p A hp
  have : ansD O p A = D := by
    unfold ansD; rw [hD]
    ext e
    simp [encSet]
  rw [this]
  exact ⟨hDA, hopt⟩

theorem SBD_cost_nonneg (σ : ℕ) (hc : ∀ i, IsCostFn owner i (c i)) (hrat : IsRatInstance σ v c)
    (hO : IsInstanceOracle owner v c O) (S : Finset (Fin n)) : 0 ≤ costTot O owner S := by
  have h := (SBD_costTot owner v c O σ hc hrat hO S).1
  have : (0 : ℝ) ≤ totalCost owner c S := by
    unfold totalCost
    apply Finset.sum_nonneg
    intro i _
    have := (hc i).2.2 ∅ (S ∩ G owner i) (Finset.empty_subset _)
    rw [(hc i).2.1] at this; exact this
  rw [← h] at this; exact_mod_cast this

theorem SBD_optF (_hv : IsValuation v) (σ : ℕ) (hc : ∀ i, IsCostFn owner i (c i))
    (hrat : IsRatInstance σ v c) (hO : IsInstanceOracle owner v c O) (A : Finset (Fin n))
    (cd : Bool) (κ : ℚ) (hκ : cd = true → 0 < κ) :
    ∀ t, 0 ≤ t → (cd = true → t < 1) →
      SBD_Opt (Xf O owner cd κ) (Yf O owner cd κ) A t (ansF O cd κ A t) := by
  intro t ht0 ht1
  cases cd with
  | false =>
    have hp : priceF false κ t = t := by simp [priceF]
    obtain ⟨hsub, hopt⟩ := SBD_ansD owner v c O hO t A ht0
    refine ⟨by simpa [ansF, hp] using hsub, fun T hT => ?_⟩
    simp only [Xf, Yf, ansF, hp, Bool.false_eq_true, if_false]
    have h := hopt T hT
    rw [← (SBD_valQ owner v c O σ hrat hO T).1, ← (SBD_valQ owner v c O σ hrat hO _).1,
      ← (SBD_costTot owner v c O σ hc hrat hO T).1,
      ← (SBD_costTot owner v c O σ hc hrat hO _).1] at h
    exact_mod_cast h
  | true =>
    have ht1' := ht1 rfl
    have hκ' := hκ rfl
    have h1t : (0 : ℚ) < 1 - t := by linarith
    have hp0 : 0 ≤ κ / (1 - t) := div_nonneg hκ'.le h1t.le
    have hp : priceF true κ t = κ / (1 - t) := by simp [priceF]
    obtain ⟨hsub, hopt⟩ := SBD_ansD owner v c O hO (κ / (1 - t)) A hp0
    refine ⟨by simpa [ansF, hp] using hsub, fun T hT => ?_⟩
    simp only [Xf, Yf, ansF, hp, if_true]
    have h := hopt T hT
    rw [← (SBD_valQ owner v c O σ hrat hO T).1, ← (SBD_valQ owner v c O σ hrat hO _).1,
      ← (SBD_costTot owner v c O σ hc hrat hO T).1,
      ← (SBD_costTot owner v c O σ hc hrat hO _).1] at h
    have h' : valQ O T - κ / (1 - t) * costTot O owner T ≤
        valQ O (ansD O (κ / (1 - t)) A) - κ / (1 - t) * costTot O owner (ansD O (κ / (1 - t)) A) := by
      exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_left h' h1t.le
    have hk : (1 - t) * (κ / (1 - t)) = κ := by field_simp
    have e1 : (1 - t) * (valQ O T - κ / (1 - t) * costTot O owner T) =
        valQ O T - κ * costTot O owner T - t * valQ O T := by
      rw [mul_sub, ← mul_assoc, hk]; ring
    have e2 : (1 - t) * (valQ O (ansD O (κ / (1 - t)) A) - κ / (1 - t) *
        costTot O owner (ansD O (κ / (1 - t)) A)) =
        valQ O (ansD O (κ / (1 - t)) A) - κ * costTot O owner (ansD O (κ / (1 - t)) A) -
          t * valQ O (ansD O (κ / (1 - t)) A) := by
      rw [mul_sub, ← mul_assoc, hk]; ring
    linarith

theorem SBD_opt_empty (hv : IsValuation v) (σ : ℕ) (hc : ∀ i, IsCostFn owner i (c i))
    (hrat : IsRatInstance σ v c) (hO : IsInstanceOracle owner v c O) (A : Finset (Fin n))
    (κ : ℚ) (hκ : 0 < κ) :
    SBD_Opt (Xf O owner true κ) (Yf O owner true κ) A 1 ∅ := by
  have hv0 : valQ O (∅ : Finset (Fin n)) = 0 := by
    have := (SBD_valQ owner v c O σ hrat hO ∅).1
    rw [hv.1] at this; exact_mod_cast this
  have hc0 : costTot O owner (∅ : Finset (Fin n)) = 0 := by simp [costTot]
  refine ⟨Finset.empty_subset _, fun T _ => ?_⟩
  simp only [Xf, Yf, if_true, hv0, hc0]
  have := SBD_cost_nonneg owner v c O σ hc hrat hO T
  nlinarith

end Oracle

theorem SBD_solveL_eq {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (cd : Bool)
    (A : Finset (Fin n)) (β κ : ℚ) (F : ℕ)
    (h : ∀ f ≥ F, solveF O owner cd A β κ f = solveF O owner cd A β κ F) :
    solveL O owner cd A β κ = solveF O owner cd A β κ F := by
  have hex : ∃ F, ∀ f ≥ F, solveF O owner cd A β κ f = solveF O owner cd A β κ F := ⟨F, h⟩
  unfold solveL
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [← hs (max F (Classical.choose hex)) (le_max_right _ _), h _ (le_max_left _ _)]

theorem SBD_inv_facts {n : ℕ} (X Y : Finset (Fin n) → ℚ) (A : Finset (Fin n)) (β : ℚ) (cd : Bool)
    (e j : ℕ) (s : SSt n) {xb yb : ℕ}
    (hx : ∀ S, SBD_Ht xb (X S)) (hy : ∀ S, SBD_Ht yb (Y S))
    (hinv : SBD_Inv X Y A β cd e j s) :
    0 ≤ s.lo ∧ s.lo < s.hi ∧ (cd = true → s.hi ≤ 1) ∧ bitSizeQ s.lo ≤ 2 * (e + j) + 2 ∧
      bitSizeQ s.hi ≤ 2 * (e + j) + 2 ∧ 0 ≤ slope X Y s ∧
      bitSizeQ (slope X Y s) ≤ 2 * (2 * xb + 2 * yb + 2) + 2 := by
  obtain ⟨a, hlo, hhi, ha, hOl, hOh, hbl, hbh, hcd⟩ := hinv
  obtain ⟨hμl, _⟩ := SBD_slope_ge X Y A β s hOl hOh hbl hbh
  have h2j : (0 : ℚ) < 2 ^ j := by positivity
  have hlo0 : 0 ≤ s.lo := by rw [hlo]; positivity
  refine ⟨hlo0, ?_, hcd, ?_, ?_, le_trans hlo0 hμl, SBD_bQ_of_Ht (SBD_slope_Ht X Y s hx hy)⟩
  · rw [hlo, hhi]; apply div_lt_div_of_pos_right _ h2j
    have : (0 : ℚ) < 2 ^ e := by positivity
    linarith
  · rw [hlo]; exact SBD_bQ_of_Ht (SBD_Ht_dyadic (le_trans (Nat.le_add_right a (2 ^ e)) ha))
  · have : ((a : ℚ) + 2 ^ e) / 2 ^ j = (((a + 2 ^ e : ℕ) : ℚ)) / 2 ^ j := by push_cast; rfl
    rw [hhi, this]; exact SBD_bQ_of_Ht (SBD_Ht_dyadic ha)

theorem SBD_pows (M : ℕ) : 1000 * (M + 1000) ≤ (M + 1000) ^ 2 ∧
    1000 * (M + 1000) ^ 2 ≤ (M + 1000) ^ 3 ∧ 1000 * (M + 1000) ^ 3 ≤ (M + 1000) ^ 4 ∧
    (M + 1000) ^ 4 ≤ (M + 1000) ^ 5 ∧ M * (M + 1) ≤ (M + 1000) ^ 2 ∧ M ≤ M + 1000 := by
  have h1 : 1000 ≤ M + 1000 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [pow_two]; exact Nat.mul_le_mul_right _ h1
  · rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ h1
  · rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ h1
  · rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  · rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem solve_bounds {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (hv : IsValuation v) (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i)) (σ : ℕ)
    (hrat : IsRatInstance σ v c) (O : Oracle) (hO : IsInstanceOracle owner v c O)
    (A : Finset (Fin n)) (cd : Bool) (β κ : ℚ) (hβ : 0 < β) (hκ : cd = true → 0 < κ)
    (hκ0 : cd = false → κ = 0) (M : ℕ) (hnM : n ≤ M) (hσM : σ ≤ M)
    (hβb : if cd then bitSizeQ β ≤ 2 * (M + 1000) ^ 3 else bitSizeQ β ≤ M)
    (hκb : bitSizeQ κ ≤ 2 * (M + 1000) ^ 3) :
    (∀ S : Finset (Fin n), bitSizeQ (Xf O owner cd κ S) ≤ (M + 1000) ^ 4 ∧
      bitSizeQ (Yf O owner cd κ S) ≤ (M + 1000) ^ 4) ∧
    Xf O owner cd κ ∅ = 0 ∧ Yf O owner cd κ ∅ = 0 ∧
    ∃ d R : ℕ, d ≤ 3 * M + 3 ∧ R ≤ (M + 1000) ^ 4 ∧
      (∀ f ≥ d + R, solveF O owner cd A β κ f = solveL O owner cd A β κ) ∧
      (β < Xf O owner cd κ (ansF O cd κ A 0) →
        (cd = false → (∀ j < d, β < Xf O owner cd κ (ansF O cd κ A (2 ^ j))) ∧
          ¬ β < Xf O owner cd κ (ansF O cd κ A (2 ^ d))) ∧
        (∀ j < R, (round (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd
          (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j
            (st0 O owner cd A β κ d))).isSome) ∧
        round (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd
          (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)) = none ∧
        (∀ j ≤ R,
          0 ≤ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j
            (st0 O owner cd A β κ d)).lo ∧
          (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j
            (st0 O owner cd A β κ d)).lo <
          (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j
            (st0 O owner cd A β κ d)).hi ∧
          (cd = true → (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j
            (st0 O owner cd A β κ d)).hi ≤ 1) ∧
          bitSizeQ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j
            (st0 O owner cd A β κ d)).lo ≤ (M + 1000) ^ 4 ∧
          bitSizeQ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j
            (st0 O owner cd A β κ d)).hi ≤ (M + 1000) ^ 4 ∧
          0 ≤ slope (Xf O owner cd κ) (Yf O owner cd κ)
            (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j
              (st0 O owner cd A β κ d)) ∧
          bitSizeQ (slope (Xf O owner cd κ) (Yf O owner cd κ)
            (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j
              (st0 O owner cd A β κ d))) ≤ (M + 1000) ^ 5)) ∧
      bitSizeQ (solveL O owner cd A β κ).val ≤ (if cd then (M + 1000) ^ 5 else (M + 1000) ^ 3) ∧
      bitSizeQ (solveL O owner cd A β κ).th ≤ (M + 1000) ^ 5 := by
  classical
  obtain ⟨p2, p3, p4, p5, pM, pM'⟩ := SBD_pows M
  generalize hHdef : M + 1000 = H at *
  have hval : ∀ S, SBD_Ht M (valQ O S) := fun S =>
    SBD_Ht_mono hσM (SBD_Ht_of_bQ (SBD_valQ owner v c O σ hrat hO S).2)
  have hcost : ∀ S, SBD_Ht (M * (M + 1)) (costTot O owner S) := fun S =>
    SBD_Ht_mono (Nat.mul_le_mul hnM (by omega)) (SBD_costTot owner v c O σ hc hrat hO S).2
  have hκH : SBD_Ht (2 * H ^ 3) κ := SBD_Ht_of_bQ hκb
  have hv0 : valQ O (∅ : Finset (Fin n)) = 0 := by
    have := (SBD_valQ owner v c O σ hrat hO ∅).1
    rw [hv.1] at this; exact_mod_cast this
  have hc0 : costTot O owner (∅ : Finset (Fin n)) = 0 := by simp [costTot]
  obtain ⟨xb, yb, bβ, hX, hY, hβH, hxb, hyb, hbβ, hval5⟩ : ∃ xb yb bβ : ℕ,
      (∀ S, SBD_Ht xb (Xf O owner cd κ S)) ∧ (∀ S, SBD_Ht yb (Yf O owner cd κ S)) ∧
      SBD_Ht bβ β ∧ xb ≤ 3 * H ^ 3 ∧ yb ≤ 3 * H ^ 3 ∧
      bβ ≤ 2 * H ^ 3 ∧
      4 * bβ + 12 * xb + 4 * yb + 14 ≤ (if cd then H ^ 5 else H ^ 3) := by
    cases cd with
    | false =>
      refine ⟨M * (M + 1), M, M, fun S => by simpa [Xf] using hcost S,
        fun S => by simpa [Yf] using hval S, SBD_Ht_of_bQ (by simpa using hβb), ?_, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
      · simp only [Bool.false_eq_true, if_false]; nlinarith
    | true =>
      refine ⟨M, M + (2 * H ^ 3 + M * (M + 1)) + 1, 2 * H ^ 3,
        fun S => by simpa [Xf] using hval S,
        fun S => by simpa [Yf] using SBD_Ht_sub (hval S) (SBD_Ht_mul hκH (hcost S)),
        SBD_Ht_of_bQ (by simpa using hβb), ?_, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
      · simp only [if_true]; nlinarith
  have hopt := SBD_optF owner v c O hv σ hc hrat hO A cd κ hκ
  have hXY : ∀ S : Finset (Fin n), bitSizeQ (Xf O owner cd κ S) ≤ H ^ 4 ∧
      bitSizeQ (Yf O owner cd κ S) ≤ H ^ 4 := fun S =>
    ⟨(SBD_bQ_of_Ht (hX S)).trans (by nlinarith), (SBD_bQ_of_Ht (hY S)).trans (by nlinarith)⟩
  have hX0 : Xf O owner cd κ ∅ = 0 := by cases cd <;> simp [Xf, hv0, hc0]
  have hY0 : Yf O owner cd κ ∅ = 0 := by cases cd <;> simp [Yf, hv0, hc0]
  have hres : ∀ f, SBD_Ht (2 * bβ + 6 * xb + 2 * yb + 6) (solveF O owner cd A β κ f).val ∧
      SBD_Ht (bβ + 3 * xb + 2) (solveF O owner cd A β κ f).th := by
    intro f
    unfold solveF
    split_ifs
    · dsimp only
      have hth := SBD_Ht_div (SBD_Ht_sub hβH (hX (iter (ansF O cd κ A) (Xf O owner cd κ)
          (Yf O owner cd κ) β cd f (st0 O owner cd A β κ f)).Dhi))
        (SBD_Ht_sub (hX (iter (ansF O cd κ A) (Xf O owner cd κ)
          (Yf O owner cd κ) β cd f (st0 O owner cd A β κ f)).Dlo) (hX (iter (ansF O cd κ A)
          (Xf O owner cd κ) (Yf O owner cd κ) β cd f (st0 O owner cd A β κ f)).Dhi))
      refine ⟨SBD_Ht_mono (by omega) (SBD_Ht_add (SBD_Ht_mul hth (hY _))
        (SBD_Ht_mul (SBD_Ht_sub (SBD_Ht_one 0) hth) (hY _))), SBD_Ht_mono (by omega) hth⟩
    · exact ⟨SBD_Ht_mono (by omega) (hY _), SBD_Ht_one _⟩
  have hfin : ∀ F, solveL O owner cd A β κ = solveF O owner cd A β κ F →
      bitSizeQ (solveL O owner cd A β κ).val ≤
        (if cd then H ^ 5 else H ^ 3) ∧
      bitSizeQ (solveL O owner cd A β κ).th ≤ H ^ 5 := by
    intro F hF
    rw [hF]
    refine ⟨(SBD_bQ_of_Ht (hres F).1).trans (by omega),
      (SBD_bQ_of_Ht (hres F).2).trans (by nlinarith)⟩
  by_cases hmain : β < Xf O owner cd κ (ansF O cd κ A 0)
  · obtain ⟨d, e, hdM, hed, hdbl, hst0, hinv0⟩ : ∃ d e : ℕ, d ≤ 2 * M ∧ e ≤ d ∧
        (cd = false → (∀ j < d, β < Xf O owner cd κ (ansF O cd κ A (2 ^ j))) ∧
          ¬ β < Xf O owner cd κ (ansF O cd κ A (2 ^ d))) ∧
        (∀ f ≥ d, st0 O owner cd A β κ f = st0 O owner cd A β κ d) ∧
        SBD_Inv (Xf O owner cd κ) (Yf O owner cd κ) A β cd e 0 (st0 O owner cd A β κ d) := by
      cases cd with
      | false =>
        have hβM : SBD_Ht M β := SBD_Ht_of_bQ (by simpa using hβb)
        have hfail : ¬ β < Xf O owner false κ (ansF O false κ A (2 ^ (2 * M))) := by
          intro hlt
          have ht : (0 : ℚ) ≤ 2 ^ (2 * M) := by positivity
          have hO' := hopt (2 ^ (2 * M)) ht (fun h => absurd h (by simp))
          have h1 := hO'.2 ∅ (Finset.empty_subset _)
          rw [hX0, hY0] at h1
          have hY' : Yf O owner false κ (ansF O false κ A (2 ^ (2 * M))) ≤ 2 ^ M := by
            have := SBD_abs_le (hval (ansF O false κ A (2 ^ (2 * M))))
            simp only [Yf, Bool.false_eq_true, if_false]
            exact (le_abs_self _).trans this
          have hβ1 := SBD_pos_ge hβM hβ
          have hpow : (2 : ℚ) ^ (2 * M) = 2 ^ M * 2 ^ M := by rw [two_mul, pow_add]
          have hM : (0 : ℚ) < 2 ^ M := by positivity
          have : (2 : ℚ) ^ (2 * M) * β < 2 ^ (2 * M) *
              Xf O owner false κ (ansF O false κ A (2 ^ (2 * M))) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          have h3 : (2 : ℚ) ^ M ≤ 2 ^ (2 * M) * β := by
            rw [hpow]
            have : (2 : ℚ) ^ M * 2 ^ M * (1 / 2 ^ M) = 2 ^ M := by field_simp
            nlinarith
          linarith
        have hex : ∃ j, ¬ β < Xf O owner false κ (ansF O false κ A (2 ^ j)) := ⟨2 * M, hfail⟩
        have hlt : ∀ j < Nat.find hex, β < Xf O owner false κ (ansF O false κ A (2 ^ j)) :=
          fun j hj => not_not.mp (Nat.find_min hex hj)
        have hdb := SBD_dbl (ansF O false κ A) (Xf O owner false κ) β (Nat.find hex) hlt
          (Nat.find_spec hex)
        have hd1 : ∀ f ≥ Nat.find hex,
            dbl (ansF O false κ A) (Xf O owner false κ) β f 1 = 2 ^ Nat.find hex := by
          intro f hf
          have := hdb f 0 (Nat.zero_le _)
          rw [pow_zero] at this
          rw [this]; congr 1; omega
        have hst : ∀ f ≥ Nat.find hex, st0 O owner false A β κ f =
            ⟨0, 2 ^ Nat.find hex, ansF O false κ A 0, ansF O false κ A (2 ^ Nat.find hex)⟩ := by
          intro f hf
          unfold st0
          simp only [Bool.false_eq_true, if_false]
          rw [hd1 f hf]
        refine ⟨Nat.find hex, Nat.find hex, Nat.find_le hfail, le_rfl, ?_, ?_, ?_⟩
        · exact fun _ => ⟨hlt, Nat.find_spec hex⟩
        · exact fun f hf => by rw [hst f hf, hst _ le_rfl]
        rw [hst _ le_rfl]
        refine ⟨0, by simp, by simp, by simp, hopt 0 le_rfl (fun h => absurd h (by simp)),
          hopt _ (by positivity) (fun h => absurd h (by simp)), hmain,
          not_lt.mp (Nat.find_spec hex), fun h => absurd h (by simp)⟩
      | true =>
        refine ⟨0, 0, Nat.zero_le _, le_rfl, fun h => absurd h (by simp),
          fun f _ => by unfold st0; simp, ?_⟩
        have hst : st0 O owner true A β κ 0 = ⟨0, 1, ansF O true κ A 0, ∅⟩ := by
          unfold st0; simp
        rw [hst]
        refine ⟨0, by simp, by norm_num, by simp, hopt 0 le_rfl (fun _ => by norm_num),
          SBD_opt_empty owner v c O hv σ hc hrat hO A κ (hκ rfl), hmain,
          by rw [hX0]; exact hβ.le, fun _ => le_rfl⟩
    obtain ⟨R, hR, hsome, hnone, hinvR⟩ := SBD_run (ansF O cd κ A) (Xf O owner cd κ)
      (Yf O owner cd κ) A β cd e (st0 O owner cd A β κ d) hX hY hopt hinv0
    have hit : ∀ f ≥ R, iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd f
        (st0 O owner cd A β κ d) = iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
        (st0 O owner cd A β κ d) := fun f hf => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hf
      exact SBD_iter_stop _ _ _ _ _ _ R hnone m
    have hstab : ∀ f ≥ d + R, solveF O owner cd A β κ f = solveF O owner cd A β κ (d + R) := by
      intro f hf
      unfold solveF
      rw [if_pos hmain, if_pos hmain, hst0 f (by omega), hst0 (d + R) (by omega),
        hit f (by omega), hit (d + R) (by omega)]
    have hL := SBD_solveL_eq O owner cd A β κ (d + R) hstab
    obtain ⟨hv5, ht5⟩ := hfin _ hL
    have hH1 : H ≤ H ^ 3 := by nlinarith
    have hRb : R ≤ H ^ 4 := by linarith
    refine ⟨hXY, hX0, hY0, d, R, by omega, hRb, fun f hf => (hstab f hf).trans hL.symm,
      fun _ => ⟨hdbl, hsome, hnone, fun j hj => ?_⟩, hv5, ht5⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ :=
      SBD_inv_facts (Xf O owner cd κ) (Yf O owner cd κ) A β cd e j
        (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j (st0 O owner cd A β κ d))
        hX hY (hinvR j hj)
    have hb4 : 2 * (e + j) + 2 ≤ H ^ 4 := by linarith
    have hb5 : 2 * (2 * xb + 2 * yb + 2) + 2 ≤ H ^ 5 := by linarith
    exact ⟨f1, f2, f3, f4.trans hb4, f5.trans hb4, f6, f7.trans hb5⟩
  · have hstab : ∀ f ≥ 0, solveF O owner cd A β κ f = solveF O owner cd A β κ 0 := by
      intro f _
      unfold solveF
      rw [if_neg hmain, if_neg hmain]
    have hL := SBD_solveL_eq O owner cd A β κ 0 hstab
    obtain ⟨hv5, ht5⟩ := hfin 0 hL
    refine ⟨hXY, hX0, hY0, 0, 0, by omega, by positivity, fun f hf => (hstab f (by omega)).trans
      hL.symm, fun h => absurd h hmain, hv5, ht5⟩

end P47



namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

section SMD
variable {n k : ℕ}

theorem SMD_decode (D : Finset (Fin n)) :
    univ.filter (fun e : Fin n => (encSet D).getD e 0 = 1) = D := by
  ext e
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have : (encSet D).getD e 0 = if e ∈ D then 1 else 0 := by
    unfold encSet
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [this]
  split_ifs with h <;> simp [h]

theorem SMD_valQ (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (S : Finset (Fin n)) : ((valQ O S : ℚ) : ℝ) = v S := by
  obtain ⟨r, hr, hrv⟩ := hO.2.1 S
  simp [valQ, hr, hrv]

theorem SMD_costQ (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (i : Fin k) (S : Finset (Fin n)) :
    ((costQ O (i : ℕ) S : ℚ) : ℝ) = c i S := by
  obtain ⟨r, hr, hrv⟩ := hO.2.2 i S
  simp [costQ, hr, hrv]

theorem SMD_cost_nonneg (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (S : Finset (Fin n)) : 0 ≤ totalCost owner c S := by
  unfold totalCost
  refine sum_nonneg (fun i _ => ?_)
  have h := (hc i).2.2 ∅ (S ∩ G owner i) (empty_subset _)
  rw [(hc i).2.1] at h
  exact h

theorem SMD_costTot (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (S : Finset (Fin n)) :
    ((costTot O owner S : ℚ) : ℝ) = totalCost owner c S := by
  unfold costTot totalCost
  push_cast
  simp_rw [SMD_costQ owner v c O hO]
  refine sum_subset (subset_univ _) (fun i _ hi => ?_)
  have : S ∩ G owner i = ∅ := by
    ext e
    simp only [mem_inter, G, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro he hown
    exact hi (mem_image.mpr ⟨e, he, hown⟩)
  rw [this]
  exact (hc i).2.1

theorem SMD_ansD (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (p : ℚ) (hp : 0 ≤ p) (A : Finset (Fin n)) :
    ansD O p A ⊆ A ∧ ∀ T, T ⊆ A →
      v T - p * totalCost owner c T ≤ v (ansD O p A) - p * totalCost owner c (ansD O p A) := by
  obtain ⟨D, hD, hDA, hmax⟩ := hO.1 p A hp
  have : ansD O p A = D := by
    unfold ansD
    rw [hD]
    exact SMD_decode D
  rw [this]
  exact ⟨hDA, hmax⟩

theorem SMD_ansF_max (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (O : Oracle) (hO : IsInstanceOracle owner v c O)
    (cd : Bool) (κ : ℚ) (hκ : 0 ≤ κ) (A : Finset (Fin n)) (t : ℚ) (ht : 0 ≤ t)
    (ht1 : cd = true → t < 1) :
    ansF O cd κ A t ⊆ A ∧ ∀ T, T ⊆ A →
      Yf O owner cd κ T - t * Xf O owner cd κ T ≤
        Yf O owner cd κ (ansF O cd κ A t) - t * Xf O owner cd κ (ansF O cd κ A t) := by
  cases cd with
  | false =>
    have h := SMD_ansD owner v c O hO t ht A
    refine ⟨h.1, fun T hT => ?_⟩
    have h2 := h.2 T hT
    have : ((Yf O owner false κ T - t * Xf O owner false κ T : ℚ) : ℝ) ≤
        ((Yf O owner false κ (ansF O false κ A t) - t * Xf O owner false κ (ansF O false κ A t)
          : ℚ) : ℝ) := by
      simp only [Yf, Xf, ansF, priceF, Bool.false_eq_true, if_false]
      push_cast
      rw [SMD_valQ owner v c O hO, SMD_valQ owner v c O hO, SMD_costTot owner v c hc O hO,
        SMD_costTot owner v c hc O hO]
      exact h2
    exact_mod_cast this
  | true =>
    have ht1' := ht1 rfl
    have hpos : (0 : ℚ) < 1 - t := by linarith
    have hp : 0 ≤ κ / (1 - t) := div_nonneg hκ hpos.le
    have h := SMD_ansD owner v c O hO (κ / (1 - t)) hp A
    refine ⟨h.1, fun T hT => ?_⟩
    have h2 := mul_le_mul_of_nonneg_left (h.2 T hT) (show (0 : ℝ) ≤ 1 - (t : ℝ) by
      exact_mod_cast hpos.le)
    have hpp : (1 - (t : ℝ)) * ((κ / (1 - t) : ℚ) : ℝ) = κ := by
      push_cast
      field_simp [show (1 - (t : ℝ)) ≠ 0 by
        have : (0 : ℝ) < 1 - (t : ℝ) := by exact_mod_cast hpos
        exact this.ne']
    have e : ∀ x y : ℝ, (1 - (t : ℝ)) * (x - ((κ / (1 - t) : ℚ) : ℝ) * y) =
        (1 - t) * x - κ * y := by
      intro x y
      rw [← hpp]
      ring
    rw [e, e] at h2
    have : ((Yf O owner true κ T - t * Xf O owner true κ T : ℚ) : ℝ) ≤
        ((Yf O owner true κ (ansF O true κ A t) - t * Xf O owner true κ (ansF O true κ A t)
          : ℚ) : ℝ) := by
      simp only [Yf, Xf, ansF, priceF, if_true]
      push_cast
      rw [SMD_valQ owner v c O hO, SMD_valQ owner v c O hO, SMD_costTot owner v c hc O hO,
        SMD_costTot owner v c hc O hO]
      linarith
    exact_mod_cast this

structure SMD_Inv (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (A : Finset (Fin n))
    (β : ℚ) (cd : Bool) (s : SSt n) : Prop where
  lo0 : 0 ≤ s.lo
  lohi : s.lo < s.hi
  hi1 : cd = true → s.hi ≤ 1
  sl : s.Dlo ⊆ A
  sh : s.Dhi ⊆ A
  ml : ∀ T, T ⊆ A → Y T - s.lo * X T ≤ Y s.Dlo - s.lo * X s.Dlo
  mh : ∀ T, T ⊆ A → Y T - s.hi * X T ≤ Y s.Dhi - s.hi * X s.Dhi
  bl : β < X s.Dlo
  bh : X s.Dhi ≤ β

theorem SMD_inv_round (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ)
    (A : Finset (Fin n)) (β : ℚ) (cd : Bool)
    (hmax : ∀ t, 0 ≤ t → (cd = true → t < 1) → ans t ⊆ A ∧
      ∀ T, T ⊆ A → Y T - t * X T ≤ Y (ans t) - t * X (ans t))
    (s s' : SSt n) (hs : SMD_Inv ans X Y A β cd s) (hr : round ans X Y β cd s = some s') :
    SMD_Inv ans X Y A β cd s' := by
  have hm0 : 0 ≤ (s.lo + s.hi) / 2 := by linarith [hs.lo0, hs.lohi]
  have hm1 : cd = true → (s.lo + s.hi) / 2 < 1 := fun h => by linarith [hs.lohi, hs.hi1 h]
  have hM := hmax _ hm0 hm1
  unfold round at hr
  split_ifs at hr with h1 h2 h3
  · simp only [Option.some.injEq] at hr
    subst hr
    exact ⟨hm0, by linarith [hs.lohi], hs.hi1, hM.1, hs.sh, hM.2, hs.mh, h3, hs.bh⟩
  · simp only [Option.some.injEq] at hr
    subst hr
    exact ⟨hs.lo0, by linarith [hs.lohi], fun h => (hm1 h).le, hs.sl, hM.1, hs.ml, hM.2, hs.bl, not_lt.mp h3⟩

theorem SMD_inv_iter (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ)
    (A : Finset (Fin n)) (β : ℚ) (cd : Bool)
    (hmax : ∀ t, 0 ≤ t → (cd = true → t < 1) → ans t ⊆ A ∧
      ∀ T, T ⊆ A → Y T - t * X T ≤ Y (ans t) - t * X (ans t)) :
    ∀ (j : ℕ) (s : SSt n), SMD_Inv ans X Y A β cd s →
      SMD_Inv ans X Y A β cd (iter ans X Y β cd j s) := by
  intro j
  induction j with
  | zero => intro s hs; exact hs
  | succ j ih =>
    intro s hs
    simp only [iter]
    cases hr : round ans X Y β cd s with
    | none => exact hs
    | some s' => exact ih s' (SMD_inv_round ans X Y A β cd hmax s s' hs hr)

theorem SMD_iter_stop (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (β : ℚ) (cd : Bool) :
    ∀ (R m : ℕ) (s : SSt n), round ans X Y β cd (iter ans X Y β cd R s) = none →
      iter ans X Y β cd (R + m) s = iter ans X Y β cd R s := by
  intro R
  induction R with
  | zero =>
    intro m s h
    cases m with
    | zero => rfl
    | succ m => simp only [iter] at h ⊢; rw [h]
  | succ R ih =>
    intro m s h
    rw [show R + 1 + m = (R + m) + 1 by omega]
    simp only [iter] at h ⊢
    cases hr : round ans X Y β cd s with
    | none => rfl
    | some s' =>
      rw [hr] at h
      exact ih m s' h

theorem SMD_dbl (ans : ℚ → Finset (Fin n)) (X : Finset (Fin n) → ℚ) (β : ℚ) :
    ∀ (m r : ℕ) (h : ℚ), (∀ j < m, β < X (ans (2 ^ j * h))) →
      dbl ans X β (m + r) h = dbl ans X β r (2 ^ m * h) := by
  intro m
  induction m with
  | zero => intro r h _; simp
  | succ m ih =>
    intro r h hj
    rw [show m + 1 + r = (m + r) + 1 by omega]
    simp only [dbl]
    rw [if_pos (by simpa using hj 0 (by omega))]
    rw [ih r (2 * h) (fun j hj' => by
      have := hj (j + 1) (by omega)
      rwa [pow_succ, mul_assoc] at this)]
    rw [pow_succ, mul_assoc]

theorem SMD_dbl_stop (ans : ℚ → Finset (Fin n)) (X : Finset (Fin n) → ℚ) (β h : ℚ)
    (hn : ¬ β < X (ans h)) : ∀ r, dbl ans X β r h = h := by
  intro r
  cases r with
  | zero => rfl
  | succ r => simp [dbl, hn]

theorem SMD_term (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ)
    (A : Finset (Fin n)) (β : ℚ) (cd : Bool)
    (hmax : ∀ t, 0 ≤ t → (cd = true → t < 1) → ans t ⊆ A ∧
      ∀ T, T ⊆ A → Y T - t * X T ≤ Y (ans t) - t * X (ans t))
    (hX0 : X ∅ = 0) (hY0 : Y ∅ = 0)
    (s : SSt n) (hs : SMD_Inv ans X Y A β cd s) (hr : round ans X Y β cd s = none) :
    ∃ a μ : ℚ, 0 ≤ a ∧ 0 ≤ μ ∧ (∀ T, T ⊆ A → Y T ≤ a + μ * X T) ∧
      Y s.Dlo = a + μ * X s.Dlo ∧ Y s.Dhi = a + μ * X s.Dhi := by
  have hXd : 0 < X s.Dlo - X s.Dhi := by linarith [hs.bl, hs.bh]
  set μ := slope X Y s with hμ
  have hμdef : μ * (X s.Dlo - X s.Dhi) = Y s.Dlo - Y s.Dhi := by
    rw [hμ, slope]
    field_simp

  have hlo : s.lo ≤ μ := by
    have h := hs.ml s.Dhi hs.sh
    by_contra hc
    push Not at hc
    have : μ * (X s.Dlo - X s.Dhi) < s.lo * (X s.Dlo - X s.Dhi) :=
      mul_lt_mul_of_pos_right hc hXd
    nlinarith
  have hhi : μ ≤ s.hi := by
    have h := hs.mh s.Dlo hs.sl
    by_contra hc
    push Not at hc
    have : s.hi * (X s.Dlo - X s.Dhi) < μ * (X s.Dlo - X s.Dhi) :=
      mul_lt_mul_of_pos_right hc hXd
    nlinarith
  have hμ0 : 0 ≤ μ := le_trans hs.lo0 hlo
  have hline : Y s.Dhi - μ * X s.Dhi = Y s.Dlo - μ * X s.Dlo := by linarith
  have hcert : ∀ T, T ⊆ A → Y T - μ * X T ≤ Y s.Dlo - μ * X s.Dlo := by
    unfold round at hr
    split_ifs at hr with h1 h2
    ·
      have hh1 := hs.hi1 h1.1
      have : μ = s.hi := by
        have : ¬ μ < 1 := h1.2
        linarith
      intro T hT
      rw [← hline, this]
      exact hs.mh T hT
    · intro T hT
      have hM := hmax μ hμ0 (fun hc => by
        by_contra h'
        exact h1 ⟨hc, h'⟩)
      have := hM.2 T hT
      rw [← hμ] at h2
      linarith
  refine ⟨Y s.Dlo - μ * X s.Dlo, μ, ?_, hμ0, fun T hT => by linarith [hcert T hT], by ring,
    by linarith⟩
  have := hcert ∅ (empty_subset _)
  rw [hX0, hY0] at this
  linarith

theorem SMD_sum_mix (r : SRes n) (f : Finset (Fin n) → ℝ) :
    ∑ S, f S * mixSol r S = (r.th : ℝ) * f r.D1 + (1 - (r.th : ℝ)) * f r.D2 := by
  simp only [mixSol, mul_add, sum_add_distrib]
  have h1 : ∑ S, f S * ((r.th : ℝ) * (if S = r.D1 then 1 else 0)) = (r.th : ℝ) * f r.D1 := by
    rw [sum_eq_single r.D1 (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ _) h)]
    simp; ring
  have h2 : ∑ S, f S * ((1 - (r.th : ℝ)) * (if S = r.D2 then 1 else 0)) =
      (1 - (r.th : ℝ)) * f r.D2 := by
    rw [sum_eq_single r.D2 (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ _) h)]
    simp; ring
  rw [h1, h2]

def SMD_Cert (X Y : Finset (Fin n) → ℚ) (A : Finset (Fin n)) (β : ℚ) (r : SRes n) : Prop :=
  0 ≤ r.th ∧ r.th ≤ 1 ∧ r.D1 ⊆ A ∧ r.D2 ⊆ A ∧
    r.th * X r.D1 + (1 - r.th) * X r.D2 ≤ β ∧
    r.val = r.th * Y r.D1 + (1 - r.th) * Y r.D2 ∧
    ∃ a μ : ℚ, 0 ≤ a ∧ 0 ≤ μ ∧ (∀ T, T ⊆ A → Y T ≤ a + μ * X T) ∧ a + μ * β ≤ r.val

theorem SMD_lp (X Y : Finset (Fin n) → ℚ) (A : Finset (Fin n)) (β : ℚ) (r : SRes n)
    (hC : SMD_Cert X Y A β r) :
    (∀ S, 0 ≤ mixSol r S) ∧ (∀ S, ¬ S ⊆ A → mixSol r S = 0) ∧
    ∑ S, ((X S : ℚ) : ℝ) * mixSol r S ≤ β ∧ ∑ S, mixSol r S ≤ 1 ∧
    ∑ S, ((Y S : ℚ) : ℝ) * mixSol r S = r.val ∧
    ∀ y : Finset (Fin n) → ℝ, (∀ S, 0 ≤ y S) → (∀ S, ¬ S ⊆ A → y S = 0) →
      ∑ S, ((X S : ℚ) : ℝ) * y S ≤ β → ∑ S, y S ≤ 1 → ∑ S, ((Y S : ℚ) : ℝ) * y S ≤ r.val := by
  obtain ⟨h0, h1, hD1, hD2, hX, hval, a, μ, ha, hμ, hcert, hab⟩ := hC
  have h0' : (0 : ℝ) ≤ r.th := by exact_mod_cast h0
  have h1' : (r.th : ℝ) ≤ 1 := by exact_mod_cast h1
  refine ⟨fun S => ?_, fun S hS => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mixSol]
    have : (0 : ℝ) ≤ 1 - r.th := by linarith
    positivity
  · have e1 : S ≠ r.D1 := fun h => hS (h ▸ hD1)
    have e2 : S ≠ r.D2 := fun h => hS (h ▸ hD2)
    simp [mixSol, e1, e2]
  · rw [SMD_sum_mix]
    exact_mod_cast hX
  · have := SMD_sum_mix r (fun _ => 1)
    simp only [mul_one, one_mul] at this
    rw [this]
    linarith
  · rw [SMD_sum_mix, hval]
    push_cast
    ring
  · intro y hy0 hyA hyX hy1
    have hpt : ∀ S, ((Y S : ℚ) : ℝ) * y S ≤ ((a : ℝ) + μ * ((X S : ℚ) : ℝ)) * y S := by
      intro S
      by_cases hS : S ⊆ A
      · apply mul_le_mul_of_nonneg_right _ (hy0 S)
        exact_mod_cast hcert S hS
      · simp [hyA S hS]
    calc ∑ S, ((Y S : ℚ) : ℝ) * y S ≤ ∑ S, ((a : ℝ) + μ * ((X S : ℚ) : ℝ)) * y S :=
          sum_le_sum (fun S _ => hpt S)
      _ = (a : ℝ) * ∑ S, y S + (μ : ℝ) * ∑ S, ((X S : ℚ) : ℝ) * y S := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl (fun S _ => by ring)
      _ ≤ (a : ℝ) * 1 + (μ : ℝ) * β := by
          have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
          have hμ' : (0 : ℝ) ≤ μ := by exact_mod_cast hμ
          gcongr
      _ ≤ r.val := by
          have : ((a + μ * β : ℚ) : ℝ) ≤ r.val := by exact_mod_cast hab
          push_cast at this
          linarith

theorem SMD_le_pow (x : ℕ) : x ≤ 2 * (x + 1000) ^ 3 := by
  have : x + 1000 ≤ (x + 1000) ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

theorem SMD_solveL_cert (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (hv : IsValuation v) (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i)) (σ : ℕ)
    (hrat : IsRatInstance σ v c) (O : Oracle) (hO : IsInstanceOracle owner v c O)
    (A : Finset (Fin n)) (cd : Bool) (β κ : ℚ) (hβ : 0 < β) (hκ : cd = true → 0 < κ)
    (hκ0 : cd = false → κ = 0) (M : ℕ) (hnM : n ≤ M) (hσM : σ ≤ M)
    (hβb : if cd then bitSizeQ β ≤ 2 * (M + 1000) ^ 3 else bitSizeQ β ≤ M)
    (hκb : bitSizeQ κ ≤ 2 * (M + 1000) ^ 3) :
    SMD_Cert (Xf O owner cd κ) (Yf O owner cd κ) A β (solveL O owner cd A β κ) := by
  have hκnn : 0 ≤ κ := by
    cases cd with
    | false => rw [hκ0 rfl]
    | true => exact (hκ rfl).le
  have hmax := fun t ht ht1 => SMD_ansF_max owner v c hc O hO cd κ hκnn A t ht ht1
  obtain ⟨_, hX0, hY0, d, R, _, _, hstab, hmain, _, _⟩ :=
    solve_bounds owner v hv c hc σ hrat O hO A cd β κ hβ hκ hκ0 M hnM hσM hβb hκb
  have hL : solveL O owner cd A β κ = solveF O owner cd A β κ (d + R) := (hstab (d + R) le_rfl).symm
  rw [hL]
  by_cases hb : β < Xf O owner cd κ (ansF O cd κ A 0)
  · obtain ⟨hdbl, _, hR, _⟩ := hmain hb
    have hst : st0 O owner cd A β κ (d + R) = st0 O owner cd A β κ d := by
      cases cd with
      | true => rfl
      | false =>
        obtain ⟨hlt, hnot⟩ := hdbl rfl
        have e : ∀ r, dbl (ansF O false κ A) (Xf O owner false κ) β (d + r) 1 = 2 ^ d := by
          intro r
          rw [SMD_dbl _ _ _ d r 1 (by simpa using hlt)]
          simpa using SMD_dbl_stop _ _ _ (2 ^ d * 1) (by simpa using hnot) r
        have e0 : dbl (ansF O false κ A) (Xf O owner false κ) β d 1 = 2 ^ d := by
          simpa using e 0
        simp only [st0, Bool.false_eq_true, if_false, e R, e0]
    have hI0 : SMD_Inv (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) A β cd
        (st0 O owner cd A β κ d) := by
      cases cd with
      | true =>
        refine ⟨le_rfl, zero_lt_one, fun _ => le_rfl, (hmax 0 le_rfl (fun _ => zero_lt_one)).1,
          empty_subset _, (hmax 0 le_rfl (fun _ => zero_lt_one)).2, ?_, hb, ?_⟩
        · intro T _
          show Yf O owner true κ T - 1 * Xf O owner true κ T ≤
            Yf O owner true κ ∅ - 1 * Xf O owner true κ ∅
          rw [hX0, hY0]
          have hct : (0 : ℚ) ≤ costTot O owner T := by
            have := SMD_cost_nonneg owner c hc T
            rw [← SMD_costTot owner v c hc O hO T] at this
            exact_mod_cast this
          simp only [Yf, Xf, if_true]
          nlinarith
        · show Xf O owner true κ ∅ ≤ β
          rw [hX0]; exact hβ.le
      | false =>
        obtain ⟨hlt, hnot⟩ := hdbl rfl
        have hp : (0 : ℚ) ≤ 2 ^ d := by positivity
        simp only [st0, Bool.false_eq_true, if_false]
        have e0 : dbl (ansF O false κ A) (Xf O owner false κ) β d 1 = 2 ^ d := by
          have := SMD_dbl (ansF O false κ A) (Xf O owner false κ) β d 0 1 (by simpa using hlt)
          simpa using this.trans (SMD_dbl_stop _ _ _ (2 ^ d * 1) (by simpa using hnot) 0)
        rw [e0]
        exact ⟨le_rfl, by positivity, fun h => absurd h (by simp),
          (hmax 0 le_rfl (fun h => absurd h (by simp))).1,
          (hmax _ hp (fun h => absurd h (by simp))).1,
          (hmax 0 le_rfl (fun h => absurd h (by simp))).2,
          (hmax _ hp (fun h => absurd h (by simp))).2, hb, not_lt.mp hnot⟩
    have hit : iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd (d + R)
        (st0 O owner cd A β κ (d + R)) =
        iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
          (st0 O owner cd A β κ d) := by
      rw [hst, show d + R = R + d by omega]
      exact SMD_iter_stop _ _ _ _ _ R d _ hR
    have hInv := SMD_inv_iter _ _ _ A β cd hmax R _ hI0
    obtain ⟨a, μ, ha, hμ, hcert, hYl, hYh⟩ := SMD_term _ _ _ A β cd hmax hX0 hY0 _ hInv hR
    simp only [solveF, if_pos hb]
    rw [hit]
    generalize iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
      (st0 O owner cd A β κ d) = t at hInv hYl hYh
    have hXd : 0 < Xf O owner cd κ t.Dlo - Xf O owner cd κ t.Dhi := by
      linarith [hInv.bl, hInv.bh]
    have hXid : (β - Xf O owner cd κ t.Dhi) / (Xf O owner cd κ t.Dlo - Xf O owner cd κ t.Dhi) *
        Xf O owner cd κ t.Dlo + (1 - (β - Xf O owner cd κ t.Dhi) /
          (Xf O owner cd κ t.Dlo - Xf O owner cd κ t.Dhi)) * Xf O owner cd κ t.Dhi = β := by
      field_simp
      ring
    refine ⟨div_nonneg (by linarith [hInv.bh]) hXd.le,
      (div_le_one hXd).mpr (by linarith [hInv.bl]), hInv.sl, hInv.sh, hXid.le, rfl,
      a, μ, ha, hμ, hcert, ?_⟩
    show a + μ * β ≤ _
    rw [hYl, hYh]
    nth_rewrite 1 [← hXid]
    ring_nf
    exact le_rfl
  · have hM0 := hmax 0 le_rfl (fun _ => zero_lt_one)
    simp only [solveF, if_neg hb]
    refine ⟨zero_le_one, le_rfl, hM0.1, hM0.1, by simpa using not_lt.mp hb, by ring,
      Yf O owner cd κ (ansF O cd κ A 0), 0, ?_, le_rfl, fun T hT => ?_, by simp⟩
    · have := hM0.2 ∅ (empty_subset _)
      rw [hX0, hY0] at this
      simpa using this
    · simpa using hM0.2 T hT

theorem OK_of_correct (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k)
    (σ : ℕ) (hrat : IsRatInstance σ v c) (O : Oracle) (hO : IsInstanceOracle owner v c O) :
    OK O owner σ := by
  refine ⟨fun p A hp => ?_, fun S => ?_, fun i S => ?_⟩
  · obtain ⟨D, hD, hDA, _⟩ := hO.1 p A hp
    exact ⟨D, hDA, hD⟩
  · obtain ⟨r, hr, hrv⟩ := hO.2.1 S
    obtain ⟨q, hq, hqb⟩ := hrat.1 S
    have : r = q := by exact_mod_cast hrv.trans hq.symm
    exact ⟨r, hr, this ▸ hqb⟩
  · obtain ⟨r, hr, hrv⟩ := hO.2.2 i S
    obtain ⟨q, hq, hqb⟩ := hrat.2 i S
    have : r = q := by exact_mod_cast hrv.trans hq.symm
    exact ⟨r, hr, this ▸ hqb⟩

theorem solveL_BF (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i)) (σ : ℕ) (hrat : IsRatInstance σ v c)
    (O : Oracle) (hO : IsInstanceOracle owner v c O) (A : Finset (Fin n)) (B : ℚ) (hB : 0 < B) :
    (((solveL O owner false A B 0).val : ℚ) : ℝ) = lpStar owner v (B : ℝ) c A := by
  set M := n + σ + bitSizeQ B + bitSizeQ 0 with hM
  have hC := SMD_solveL_cert owner v hv c hc σ hrat O hO A false B 0 hB (fun h => absurd h (by simp))
    (fun _ => rfl) M (by omega) (by omega) (by simp only [Bool.false_eq_true, if_false]; omega)
    (le_trans (by omega) (SMD_le_pow M))
  obtain ⟨h0, hsup, hX, h1, hval, hub⟩ := SMD_lp _ _ A B _ hC
  have hXc : ∀ S, ((Xf O owner false 0 S : ℚ) : ℝ) = totalCost owner c S := fun S => by
    simp only [Xf, Bool.false_eq_true, if_false]
    exact SMD_costTot owner v c hc O hO S
  have hYv : ∀ S, ((Yf O owner false 0 S : ℚ) : ℝ) = v S := fun S => by
    simp only [Yf, Bool.false_eq_true, if_false]
    exact SMD_valQ owner v c O hO S
  simp only [hXc, hYv] at hX hval hub
  unfold lpStar
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨mixSol (solveL O owner false A B 0), ⟨h0, hsup, hX, h1⟩, hval⟩, ?_⟩
  rintro _ ⟨y, ⟨hy0, hyA, hyX, hy1⟩, rfl⟩
  exact hub y hy0 hyA hyX hy1

theorem solveL_CD (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i)) (σ : ℕ) (hrat : IsRatInstance σ v c)
    (O : Oracle) (hO : IsInstanceOracle owner v c O) (A : Finset (Fin n)) (κ Val : ℚ)
    (hκ : 0 < κ) (hVal : 0 < Val) :
    IsCDLPOptimal owner v c A (κ : ℝ) (Val : ℝ) (mixSol (solveL O owner true A Val κ)) ∧
    (((solveL O owner true A Val κ).val : ℚ) : ℝ) =
      cdlpObj owner v c (κ : ℝ) (mixSol (solveL O owner true A Val κ)) ∧
    0 ≤ (solveL O owner true A Val κ).th ∧ (solveL O owner true A Val κ).th ≤ 1 ∧
    (solveL O owner true A Val κ).D1 ⊆ A ∧ (solveL O owner true A Val κ).D2 ⊆ A := by
  set M := n + σ + bitSizeQ Val + bitSizeQ κ with hM
  have hC := SMD_solveL_cert owner v hv c hc σ hrat O hO A true Val κ hVal (fun _ => hκ)
    (fun h => absurd h (by simp)) M (by omega) (by omega)
    (by simp only [if_true]; exact le_trans (by omega) (SMD_le_pow M))
    (le_trans (by omega) (SMD_le_pow M))
  obtain ⟨h0, hsup, hX, h1, hval, hub⟩ := SMD_lp _ _ A Val _ hC
  have hXc : ∀ S, ((Xf O owner true κ S : ℚ) : ℝ) = v S := fun S => by
    simp only [Xf, if_true]
    exact SMD_valQ owner v c O hO S
  have hYv : ∀ S, ((Yf O owner true κ S : ℚ) : ℝ) = v S - κ * totalCost owner c S := fun S => by
    simp only [Yf, if_true]
    push_cast
    rw [SMD_valQ owner v c O hO S, SMD_costTot owner v c hc O hO S]
  simp only [hXc, hYv] at hX hval hub
  obtain ⟨t0, t1, d1, d2, -⟩ := hC
  refine ⟨⟨⟨h0, hsup, hX, h1⟩, fun y ⟨hy0, hyA, hyX, hy1⟩ => ?_⟩, ?_, t0, t1, d1, d2⟩
  · unfold cdlpObj
    rw [hval]
    exact hub y hy0 hyA hyX hy1
  · unfold cdlpObj
    rw [hval]

end SMD

end P47


def MBFM47_C2_marker : ℕ := 0


