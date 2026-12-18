-- Prove2me | solution 1 for LocalDecodersFT.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:02:42.710896+00:00
-- url     : https://prove2.me/submissions/8a5e94d6-cf82-4f4d-bbbd-28cb94c436d9

import Mathlib
import Definitions.hex_44.hex_98.Def_LocalDecodersFT_Layout

open LocalDecodersFT

namespace L72

/-- position of a site: `P_k(r) = n^k (r + 1/2)` -/
noncomputable def P (n : ℕ) (x : HSite) : ℝ × ℝ :=
  ((n : ℝ) ^ x.k * (2 * x.r.1 + 1) / 2, (n : ℝ) ^ x.k * (2 * x.r.2 + 1) / 2)

/-- the wires: straight street segments for same-slice wires, a two-segment Manhattan path for
promotion wires -/
noncomputable def wireOf (n : ℕ) : WireId → List (ℝ × ℝ)
  | .nn x d => if d = 0 then [P n x, P n x + ((n : ℝ) ^ x.k, 0)]
      else [P n x, P n x + (0, (n : ℝ) ^ x.k)]
  | .up x => [P n x, ((P n (x.parent n)).1, (P n x).2), P n (x.parent n)]

lemma pow_mul_div {n K L k : ℕ} (hL : n ^ K ∣ L) (hk : k < K) : n ^ k * (L / n ^ k) = L :=
  Nat.mul_div_cancel' (dvd_trans (pow_dvd_pow n hk.le) hL)

/-- the key integer fact: different streets never coincide modulo `2L` -/
lemma KL {n K L : ℕ} (hn : Even n) (hn1 : 1 < n) (hL : n ^ K ∣ L) {k j a b : ℕ}
    (hk : k < K) (hj : j < K) (ha : a < L / n ^ k) (hb : b < L / n ^ j) (hne : (k, a) ≠ (j, b))
    (m : ℤ) : (n : ℤ) ^ k * (2 * a + 1) - (n : ℤ) ^ j * (2 * b + 1) - 2 * L * m ≠ 0 := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  -- the general case k < j
  have key : ∀ k j a b : ℕ, k < j → j < K → ∀ m : ℤ,
      (n : ℤ) ^ k * (2 * a + 1) - (n : ℤ) ^ j * (2 * b + 1) - 2 * L * m ≠ 0 := by
    intro k j a b hkj hjK m
    obtain ⟨d, rfl⟩ : ∃ d, j = k + d + 1 := ⟨j - k - 1, by omega⟩
    have hLk := pow_mul_div hL (show k < K by omega)
    set M := L / n ^ k with hM
    have hLz : (L : ℤ) = (n : ℤ) ^ k * M := by exact_mod_cast hLk.symm
    have hev : Even ((n : ℤ) ^ (d + 1)) := by
      have : Even (n : ℤ) := by exact_mod_cast hn
      exact this.pow_of_ne_zero (by omega)
    have hodd : Odd ((2 * a + 1 : ℤ) - (n : ℤ) ^ (d + 1) * (2 * b + 1) - 2 * M * m) := by
      have h1 : Odd (2 * (a : ℤ) + 1) := ⟨a, rfl⟩
      have h2 : Even ((n : ℤ) ^ (d + 1) * (2 * b + 1)) := hev.mul_right _
      have h3 : Even (2 * (M : ℤ) * m) := ⟨M * m, by ring⟩
      exact (h1.sub_even h2).sub_even h3
    intro hcon
    have : (n : ℤ) ^ k * ((2 * a + 1 : ℤ) - (n : ℤ) ^ (d + 1) * (2 * b + 1) - 2 * M * m) = 0 := by
      rw [← hcon, hLz]
      ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (pow_ne_zero _ hn0.ne')
    · obtain ⟨c, hc⟩ := hodd
      omega
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · exact key k j a b hkj hj m
  · have hab : a ≠ b := fun h => hne (by rw [h])
    have hLk := pow_mul_div hL hk
    set M := L / n ^ k with hM
    have hLz : (L : ℤ) = (n : ℤ) ^ k * M := by exact_mod_cast hLk.symm
    intro hcon
    have : (n : ℤ) ^ k * (2 * ((a : ℤ) - b - M * m)) = 0 := by
      rw [← hcon, hLz]
      ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (pow_ne_zero _ hn0.ne')
    · have h' : (a : ℤ) - b = M * m := by linarith
      have haM : (a : ℤ) < M := by exact_mod_cast ha
      have hbM : (b : ℤ) < M := by exact_mod_cast hb
      rcases lt_trichotomy m 0 with hm | hm | hm
      · have : (M : ℤ) * m ≤ -M := by nlinarith
        omega
      · subst hm
        simp at h'
        omega
      · have : (M : ℤ) ≤ M * m := by nlinarith
        omega
  · intro hcon
    apply key j k b a hjk hk (-m)
    rw [← neg_eq_zero, ← hcon]
    ring

/-- distinct streets are `1/2` apart modulo `L` -/
lemma sep {n K L : ℕ} (hn : Even n) (hn1 : 1 < n) (hL : n ^ K ∣ L) {k j a b : ℕ}
    (hk : k < K) (hj : j < K) (ha : a < L / n ^ k) (hb : b < L / n ^ j) (hne : (k, a) ≠ (j, b))
    (m : ℤ) :
    (1 / 2 : ℝ) ≤ |(n : ℝ) ^ k * (2 * a + 1) / 2 - ((n : ℝ) ^ j * (2 * b + 1) / 2 + L * m)| := by
  have hN := KL hn hn1 hL hk hj ha hb hne m
  set N : ℤ := (n : ℤ) ^ k * (2 * a + 1) - (n : ℤ) ^ j * (2 * b + 1) - 2 * L * m with hNdef
  have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN
    exact_mod_cast this
  have h2 : (n : ℝ) ^ k * (2 * a + 1) / 2 - ((n : ℝ) ^ j * (2 * b + 1) / 2 + L * m) =
      (N : ℝ) / 2 := by
    rw [hNdef]; push_cast; ring
  rw [h2, abs_div, abs_two]
  linarith

lemma uniq {n K L : ℕ} (hn : Even n) (hn1 : 1 < n) (hL : n ^ K ∣ L) {k j a b : ℕ}
    (hk : k < K) (hj : j < K) (ha : a < L / n ^ k) (hb : b < L / n ^ j) {w : ℝ} {m₁ m₂ : ℤ}
    (h1 : w = (n : ℝ) ^ k * (2 * a + 1) / 2 + L * m₁)
    (h2 : w = (n : ℝ) ^ j * (2 * b + 1) / 2 + L * m₂) : k = j ∧ a = b := by
  by_contra hcon
  have hne : (k, a) ≠ (j, b) := fun h => hcon ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have := sep hn hn1 hL hk hj ha hb hne (m₂ - m₁)
  have h3 : (n : ℝ) ^ k * (2 * a + 1) / 2 -
      ((n : ℝ) ^ j * (2 * b + 1) / 2 + L * ((m₂ - m₁ : ℤ) : ℝ)) = 0 := by
    push_cast; linarith
  rw [h3, abs_zero] at this
  norm_num at this

lemma floor_idx {n K L k r : ℕ} (hn1 : 1 < n) (hL : n ^ K ∣ L) (hk : k < K)
    (hr : r < L / n ^ k) {w t : ℝ} {m : ℤ}
    (hw : w = (n : ℝ) ^ k * (2 * r + 1) / 2 + (n : ℝ) ^ k * t + L * m) :
    (r : ℤ) = (⌊w / (n : ℝ) ^ k - 1 / 2⌋ - ⌊t⌋) % ((L / n ^ k : ℕ) : ℤ) := by
  have hLk := pow_mul_div hL hk
  set M := L / n ^ k with hM
  have hpos : (0 : ℝ) < (n : ℝ) ^ k := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hLr : (L : ℝ) = (n : ℝ) ^ k * M := by exact_mod_cast hLk.symm
  have hu : w / (n : ℝ) ^ k - 1 / 2 = t + ((r + M * m : ℤ) : ℝ) := by
    rw [hw, hLr]
    field_simp
    push_cast
    ring
  rw [hu, Int.floor_add_intCast]
  have : ⌊t⌋ + ((r : ℤ) + M * m) - ⌊t⌋ = r + M * m := by ring
  rw [this, Int.add_mul_emod_self_left]
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)]

lemma torusDist_le {L : ℕ} {a b b' : ℝ × ℝ} (h : TorusEq L b' b) :
    torusDistR L a b ≤ eucl a b' := by
  obtain ⟨m, hm1, hm2⟩ := h
  have hbdd : BddBelow (Set.range fun m : ℤ × ℤ => eucl a (b.1 + L * m.1, b.2 + L * m.2)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact Real.sqrt_nonneg _⟩
  have := ciInf_le hbdd m
  have hb' : b' = (b.1 + L * m.1, b.2 + L * m.2) := Prod.ext hm1 hm2
  rw [hb']
  exact this

lemma eucl_ge_fst (a b : ℝ × ℝ) : |a.1 - b.1| ≤ eucl a b := by
  unfold eucl
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a.2 - b.2)]

lemma eucl_ge_snd (a b : ℝ × ℝ) : |a.2 - b.2| ≤ eucl a b := by
  unfold eucl
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a.1 - b.1)]

lemma eucl_shift_x (a : ℝ × ℝ) (t : ℝ) (ht : 0 ≤ t) : eucl a (a + (t, 0)) = t := by
  unfold eucl
  simp only [Prod.fst_add, Prod.snd_add, add_zero, sub_self]
  rw [show (a.1 - (a.1 + t)) ^ 2 + 0 ^ 2 = t ^ 2 by ring]
  exact Real.sqrt_sq ht

lemma eucl_shift_y (a : ℝ × ℝ) (t : ℝ) (ht : 0 ≤ t) : eucl a (a + (0, t)) = t := by
  unfold eucl
  simp only [Prod.fst_add, Prod.snd_add, add_zero, sub_self]
  rw [show (0 : ℝ) ^ 2 + (a.2 - (a.2 + t)) ^ 2 = t ^ 2 by ring]
  exact Real.sqrt_sq ht

lemma eucl_horiz (a b : ℝ) (y : ℝ) : eucl (a, y) (b, y) = |a - b| := by
  unfold eucl
  simp only [sub_self]
  rw [show (a - b) ^ 2 + (0 : ℝ) ^ 2 = (a - b) ^ 2 by ring]
  exact Real.sqrt_sq_eq_abs _

lemma eucl_vert (x : ℝ) (a b : ℝ) : eucl (x, a) (x, b) = |a - b| := by
  unfold eucl
  simp only [sub_self]
  rw [show (0 : ℝ) ^ 2 + (a - b) ^ 2 = (a - b) ^ 2 by ring]
  exact Real.sqrt_sq_eq_abs _

lemma onPath2 {L : ℕ} {z a b : ℝ × ℝ} (h : OnPath L z [a, b]) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ TorusEq L z (a + s • (b - a)) := by
  obtain ⟨i, hi, s, hs0, hs1, hT⟩ := h
  simp only [List.length_cons, List.length_nil] at hi
  have : i = 0 := by omega
  subst this
  exact ⟨s, hs0, hs1, by simpa using hT⟩

lemma onPath3 {L : ℕ} {z a b c : ℝ × ℝ} (h : OnPath L z [a, b, c]) :
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ TorusEq L z (a + s • (b - a))) ∨
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ TorusEq L z (b + s • (c - b))) := by
  obtain ⟨i, hi, s, hs0, hs1, hT⟩ := h
  simp only [List.length_cons, List.length_nil] at hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · left; exact ⟨s, hs0, hs1, by simpa using hT⟩
  · right; exact ⟨s, hs0, hs1, by simpa using hT⟩

open Classical in
/-- the street (slice, index) of a coordinate, if it lies on one -/
noncomputable def street (n K L : ℕ) (w : ℝ) : ℕ × ℕ :=
  if h : ∃ p : ℕ × ℕ, p.1 < K ∧ p.2 < L / n ^ p.1 ∧
      ∃ m : ℤ, w = (n : ℝ) ^ p.1 * (2 * p.2 + 1) / 2 + L * m then h.choose else (0, 0)

lemma street_spec {n K L : ℕ} (hn : Even n) (hn1 : 1 < n) (hL : n ^ K ∣ L) {k a : ℕ}
    (hk : k < K) (ha : a < L / n ^ k) {w : ℝ} {m : ℤ}
    (hw : w = (n : ℝ) ^ k * (2 * a + 1) / 2 + L * m) : street n K L w = (k, a) := by
  have hex : ∃ p : ℕ × ℕ, p.1 < K ∧ p.2 < L / n ^ p.1 ∧
      ∃ m : ℤ, w = (n : ℝ) ^ p.1 * (2 * p.2 + 1) / 2 + L * m := ⟨(k, a), hk, ha, m, hw⟩
  unfold street
  rw [dif_pos hex]
  obtain ⟨h1, h2, m', h3⟩ := hex.choose_spec
  obtain ⟨e1, e2⟩ := uniq hn hn1 hL h1 hk h2 ha h3 hw
  exact Prod.ext e1 e2

/-- the index along a street of slice `k` at coordinate `w`, shifted by `i` -/
noncomputable def idx (n L k : ℕ) (w : ℝ) (i : ℤ) : ℕ :=
  ((⌊w / (n : ℝ) ^ k - 1 / 2⌋ - i) % ((L / n ^ k : ℕ) : ℤ)).toNat

lemma idx_spec {n K L k r : ℕ} (hn1 : 1 < n) (hL : n ^ K ∣ L) (hk : k < K)
    (hr : r < L / n ^ k) {w t : ℝ} {m : ℤ}
    (hw : w = (n : ℝ) ^ k * (2 * r + 1) / 2 + (n : ℝ) ^ k * t + L * m) :
    idx n L k w ⌊t⌋ = r := by
  unfold idx
  rw [← floor_idx hn1 hL hk hr hw]
  simp

open Classical in
/-- the candidate wires through a point -/
noncomputable def cands (n K L : ℕ) (z : ℝ × ℝ) : Finset WireId :=
  ((Finset.range 2).image fun i : ℕ =>
      WireId.nn ⟨(street n K L z.2).1, (idx n L (street n K L z.2).1 z.1 i,
        (street n K L z.2).2)⟩ 0) ∪
  ((Finset.range 2).image fun i : ℕ =>
      WireId.nn ⟨(street n K L z.1).1, ((street n K L z.1).2,
        idx n L (street n K L z.1).1 z.2 i)⟩ 1) ∪
  ((Finset.range (n + 1)).image fun i : ℕ =>
      WireId.up ⟨(street n K L z.2).1, (idx n L (street n K L z.2).1 z.1 ((i : ℤ) - (n / 2 : ℕ)),
        (street n K L z.2).2)⟩) ∪
  ((Finset.range n ×ˢ Finset.range (n + 1)).image fun q : ℕ × ℕ =>
      WireId.up ⟨(street n K L z.1).1 - 1, (n * (street n K L z.1).2 + q.1,
        idx n L ((street n K L z.1).1 - 1) z.2 ((q.2 : ℤ) - (n / 2 : ℕ)))⟩)

lemma cands_card (n K L : ℕ) (z : ℝ × ℝ) :
    (cands n K L z).card ≤ n * (n + 1) + n + 5 := by
  classical
  unfold cands
  refine le_trans (Finset.card_union_le _ _) ?_
  refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) ?_
  have h1 := (Finset.card_image_le (s := Finset.range 2)
    (f := fun i : ℕ => WireId.nn ⟨(street n K L z.2).1, (idx n L (street n K L z.2).1 z.1 i,
        (street n K L z.2).2)⟩ 0))
  have h2 := (Finset.card_image_le (s := Finset.range 2)
    (f := fun i : ℕ => WireId.nn ⟨(street n K L z.1).1, ((street n K L z.1).2,
        idx n L (street n K L z.1).1 z.2 i)⟩ 1))
  have h3 := (Finset.card_image_le (s := Finset.range (n + 1))
    (f := fun i : ℕ =>
      WireId.up ⟨(street n K L z.2).1, (idx n L (street n K L z.2).1 z.1 ((i : ℤ) - (n / 2 : ℕ)),
        (street n K L z.2).2)⟩))
  have h4 := (Finset.card_image_le (s := Finset.range n ×ˢ Finset.range (n + 1))
    (f := fun q : ℕ × ℕ =>
      WireId.up ⟨(street n K L z.1).1 - 1, (n * (street n K L z.1).2 + q.1,
        idx n L ((street n K L z.1).1 - 1) z.2 ((q.2 : ℤ) - (n / 2 : ℕ)))⟩))
  simp only [Finset.card_range, Finset.card_product] at h1 h2 h3 h4
  omega

lemma P_nbr0 {n K L : ℕ} (hL : n ^ K ∣ L) (x : HSite) (hx : x.Valid L n K) :
    TorusEq L (P n x + ((n : ℝ) ^ x.k, 0)) (P n (x.nbr L n 0)) := by
  have hLk := pow_mul_div hL hx.1
  have h := Nat.div_add_mod (x.r.1 + 1) (L / n ^ x.k)
  have h' : ((x.r.1 : ℝ) + 1) = ((L / n ^ x.k : ℕ) : ℝ) * (((x.r.1 + 1) / (L / n ^ x.k) : ℕ) : ℝ) +
      (((x.r.1 + 1) % (L / n ^ x.k) : ℕ) : ℝ) := by
    exact_mod_cast h.symm
  have hLr : (L : ℝ) = (n : ℝ) ^ x.k * ((L / n ^ x.k : ℕ) : ℝ) := by exact_mod_cast hLk.symm
  refine ⟨(((x.r.1 + 1) / (L / n ^ x.k) : ℕ), 0), ?_, ?_⟩
  · simp only [P, HSite.nbr, Prod.fst_add, Int.cast_natCast, if_true]
    rw [hLr]
    linear_combination (n : ℝ) ^ x.k * h'
  · simp [P, HSite.nbr]

lemma P_nbr1 {n K L : ℕ} (hL : n ^ K ∣ L) (x : HSite) (hx : x.Valid L n K) :
    TorusEq L (P n x + (0, (n : ℝ) ^ x.k)) (P n (x.nbr L n 1)) := by
  have hLk := pow_mul_div hL hx.1
  have h := Nat.div_add_mod (x.r.2 + 1) (L / n ^ x.k)
  have h' : ((x.r.2 : ℝ) + 1) = ((L / n ^ x.k : ℕ) : ℝ) * (((x.r.2 + 1) / (L / n ^ x.k) : ℕ) : ℝ) +
      (((x.r.2 + 1) % (L / n ^ x.k) : ℕ) : ℝ) := by
    exact_mod_cast h.symm
  have hLr : (L : ℝ) = (n : ℝ) ^ x.k * ((L / n ^ x.k : ℕ) : ℝ) := by exact_mod_cast hLk.symm
  refine ⟨(0, ((x.r.2 + 1) / (L / n ^ x.k) : ℕ)), ?_, ?_⟩
  · simp [P, HSite.nbr]
  · simp only [P, HSite.nbr, Prod.snd_add]
    simp only [show (1 : Fin 2) ≠ 0 from by decide, if_false, Int.cast_natCast]
    rw [hLr]
    linear_combination (n : ℝ) ^ x.k * h'

lemma par_diff (n : ℕ) (k r : ℕ) :
    (n : ℝ) ^ (k + 1) * (2 * ((r / n : ℕ) : ℝ) + 1) / 2 - (n : ℝ) ^ k * (2 * (r : ℝ) + 1) / 2 =
      (n : ℝ) ^ k * ((n : ℝ) - 2 * ((r % n : ℕ) : ℝ) - 1) / 2 := by
  have h := Nat.div_add_mod r n
  have h' : (r : ℝ) = n * ((r / n : ℕ) : ℝ) + ((r % n : ℕ) : ℝ) := by exact_mod_cast h.symm
  rw [h', pow_succ]
  ring

lemma t_bounds {n : ℕ} (hn : Even n) (hn1 : 1 < n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {a : ℕ}
    (ha : a < n) :
    0 ≤ ⌊s * ((n : ℝ) - 2 * a - 1) / 2⌋ + ((n / 2 : ℕ) : ℤ) ∧
      ⌊s * ((n : ℝ) - 2 * a - 1) / 2⌋ + ((n / 2 : ℕ) : ℤ) < n + 1 := by
  obtain ⟨h, rfl⟩ := hn
  have hh : (h + h) / 2 = h := by omega
  rw [hh]
  have ha' : (a : ℝ) + 1 ≤ (h : ℝ) + h := by exact_mod_cast (show a + 1 ≤ h + h by omega)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hx1 : ((h + h : ℕ) : ℝ) - 2 * a - 1 ≤ (h : ℝ) + h - 1 := by push_cast; linarith
  have hx2 : -((h : ℝ) + h - 1) ≤ ((h + h : ℕ) : ℝ) - 2 * a - 1 := by push_cast; linarith
  have hpos : (0 : ℝ) ≤ (h : ℝ) + h - 1 := by
    have : (1 : ℝ) ≤ (h : ℝ) + h := by exact_mod_cast (show 1 ≤ h + h by omega)
    linarith
  set x : ℝ := ((h + h : ℕ) : ℝ) - 2 * a - 1 with hxdef
  have hu : s * x ≤ (h : ℝ) + h - 1 := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hx1), mul_nonneg (sub_nonneg.2 hs1) hpos]
  have hl : -((h : ℝ) + h - 1) ≤ s * x := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hx2), mul_nonneg (sub_nonneg.2 hs1) hpos]
  have f1 : -(h : ℤ) ≤ ⌊s * x / 2⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith
  have f2 : ⌊s * x / 2⌋ < h := by
    rw [Int.floor_lt]
    push_cast
    linarith
  constructor
  · omega
  · push_cast
    omega

lemma parent_valid {n K L : ℕ} (hL : n ^ K ∣ L) {x : HSite} (hx : x.Valid L n K)
    (hk : x.k + 1 < K) : (x.parent n).Valid L n K := by
  have hdvd : n ^ x.k * n ∣ L := by
    rw [← pow_succ]; exact dvd_trans (pow_dvd_pow n hk.le) hL
  have hn : n ∣ L / n ^ x.k := Nat.dvd_div_of_mul_dvd hdvd
  have he : L / n ^ x.k / n = L / n ^ (x.k + 1) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  refine ⟨hk, ?_, ?_⟩
  · show x.r.1 / n < L / n ^ (x.k + 1)
    rw [← he]
    exact Nat.div_lt_div_of_lt_of_dvd hn hx.2.1
  · show x.r.2 / n < L / n ^ (x.k + 1)
    rw [← he]
    exact Nat.div_lt_div_of_lt_of_dvd hn hx.2.2

lemma mem_cands {n K L : ℕ} (hn : Even n) (hn1 : 1 < n) (hL : n ^ K ∣ L) (z : ℝ × ℝ)
    (w : WireId) (hv : w.Valid L n K) (hp : OnPath L z (wireOf n w)) : w ∈ cands n K L z := by
  classical
  have hnpos : 0 < n := by omega
  cases w with
  | nn x d =>
    have hx : x.Valid L n K := hv
    obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
    · -- horizontal same-slice wire
      rw [show wireOf n (.nn x 0) = [P n x, P n x + ((n : ℝ) ^ x.k, 0)] from by simp [wireOf]]
        at hp
      obtain ⟨s, hs0, hs1, m, hm1, hm2⟩ := onPath2 hp
      have hz1 : z.1 = (n : ℝ) ^ x.k * (2 * x.r.1 + 1) / 2 + (n : ℝ) ^ x.k * s + L * m.1 := by
        rw [hm1]; simp [P]; ring
      have hz2 : z.2 = (n : ℝ) ^ x.k * (2 * x.r.2 + 1) / 2 + L * m.2 := by
        rw [hm2]; simp [P]
      have e2 := street_spec hn hn1 hL hx.1 hx.2.2 hz2
      have e1 := idx_spec hn1 hL hx.1 hx.2.1 hz1
      have f0 : 0 ≤ ⌊s⌋ := Int.floor_nonneg.mpr hs0
      have f1 : ⌊s⌋ ≤ 1 := by
        have := Int.floor_mono hs1
        rwa [Int.floor_one] at this
      unfold cands
      refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2
        (Or.inl (Finset.mem_image.2 ⟨⌊s⌋.toNat, Finset.mem_range.2 (by omega), ?_⟩))))))
      rw [e2]
      have : ((⌊s⌋.toNat : ℕ) : ℤ) = ⌊s⌋ := Int.toNat_of_nonneg f0
      simp only [this, e1]
    · -- vertical same-slice wire
      rw [show wireOf n (.nn x 1) = [P n x, P n x + (0, (n : ℝ) ^ x.k)] from by simp [wireOf]]
        at hp
      obtain ⟨s, hs0, hs1, m, hm1, hm2⟩ := onPath2 hp
      have hz2 : z.2 = (n : ℝ) ^ x.k * (2 * x.r.2 + 1) / 2 + (n : ℝ) ^ x.k * s + L * m.2 := by
        rw [hm2]; simp [P]; ring
      have hz1 : z.1 = (n : ℝ) ^ x.k * (2 * x.r.1 + 1) / 2 + L * m.1 := by
        rw [hm1]; simp [P]
      have e1 := street_spec hn hn1 hL hx.1 hx.2.1 hz1
      have e2 := idx_spec hn1 hL hx.1 hx.2.2 hz2
      have f0 : 0 ≤ ⌊s⌋ := Int.floor_nonneg.mpr hs0
      have f1 : ⌊s⌋ ≤ 1 := by
        have := Int.floor_mono hs1
        rwa [Int.floor_one] at this
      unfold cands
      refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2
        (Or.inr (Finset.mem_image.2 ⟨⌊s⌋.toNat, Finset.mem_range.2 (by omega), ?_⟩))))))
      rw [e1]
      have : ((⌊s⌋.toNat : ℕ) : ℤ) = ⌊s⌋ := Int.toNat_of_nonneg f0
      simp only [this, e2]
  | up x =>
    obtain ⟨hx, hk⟩ : x.Valid L n K ∧ x.k + 1 < K := hv
    have hpx := parent_valid hL hx hk
    simp only [wireOf] at hp
    rcases onPath3 hp with ⟨s, hs0, hs1, m, hm1, hm2⟩ | ⟨s, hs0, hs1, m, hm1, hm2⟩
    · -- horizontal segment on the child's street
      set t : ℝ := s * ((n : ℝ) - 2 * ((x.r.1 % n : ℕ) : ℝ) - 1) / 2 with ht
      have hz1 : z.1 = (n : ℝ) ^ x.k * (2 * x.r.1 + 1) / 2 + (n : ℝ) ^ x.k * t + L * m.1 := by
        rw [hm1]
        have hd := par_diff n x.k x.r.1
        simp only [P, HSite.parent, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        rw [hd, ht]
        ring
      have hz2 : z.2 = (n : ℝ) ^ x.k * (2 * x.r.2 + 1) / 2 + L * m.2 := by
        rw [hm2]; simp [P]
      have e2 := street_spec hn hn1 hL hx.1 hx.2.2 hz2
      have e1 := idx_spec hn1 hL hx.1 hx.2.1 hz1
      have hb := t_bounds hn hn1 hs0 hs1 (Nat.mod_lt x.r.1 hnpos)
      rw [← ht] at hb
      unfold cands
      refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
        (Finset.mem_image.2 ⟨(⌊t⌋ + ((n / 2 : ℕ) : ℤ)).toNat, Finset.mem_range.2 (by omega), ?_⟩))))
      rw [e2]
      have : (((⌊t⌋ + ((n / 2 : ℕ) : ℤ)).toNat : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ) = ⌊t⌋ := by
        rw [Int.toNat_of_nonneg hb.1]; ring
      simp only [this, e1]
    · -- vertical segment on the parent's street
      set t : ℝ := s * ((n : ℝ) - 2 * ((x.r.2 % n : ℕ) : ℝ) - 1) / 2 with ht
      have hz2 : z.2 = (n : ℝ) ^ x.k * (2 * x.r.2 + 1) / 2 + (n : ℝ) ^ x.k * t + L * m.2 := by
        rw [hm2]
        have hd := par_diff n x.k x.r.2
        simp only [P, HSite.parent, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        rw [hd, ht]
        ring
      have hz1 : z.1 = (n : ℝ) ^ (x.k + 1) * (2 * ((x.r.1 / n : ℕ) : ℝ) + 1) / 2 + L * m.1 := by
        rw [hm1]; simp [P, HSite.parent]
      have e1 : street n K L z.1 = (x.k + 1, x.r.1 / n) := street_spec hn hn1 hL hpx.1 hpx.2.1 hz1
      have e2 := idx_spec hn1 hL hx.1 hx.2.2 hz2
      have hb := t_bounds hn hn1 hs0 hs1 (Nat.mod_lt x.r.2 hnpos)
      rw [← ht] at hb
      unfold cands
      refine Finset.mem_union.2 (Or.inr (Finset.mem_image.2
        ⟨(x.r.1 % n, (⌊t⌋ + ((n / 2 : ℕ) : ℤ)).toNat),
          Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hnpos),
            Finset.mem_range.2 (by omega)⟩, ?_⟩))
      rw [e1]
      have : (((⌊t⌋ + ((n / 2 : ℕ) : ℤ)).toNat : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ) = ⌊t⌋ := by
        rw [Int.toNat_of_nonneg hb.1]; ring
      have h3 : n * (x.r.1 / n) + x.r.1 % n = x.r.1 := Nat.div_add_mod _ _
      simp only [this, Nat.add_sub_cancel, h3, e2]

/-- the layout of the proof of Lemma 7.2 -/
noncomputable def lay (n K L : ℕ) (hL : n ^ K ∣ L) : HLayout L n K where
  pos := P n
  wire := wireOf n
  ends_nn := by
    intro x d hx
    obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
    · exact ⟨P n x, P n x + ((n : ℝ) ^ x.k, 0), by simp [wireOf], by simp [wireOf],
        ⟨(0, 0), by simp, by simp⟩, P_nbr0 hL x hx⟩
    · exact ⟨P n x, P n x + (0, (n : ℝ) ^ x.k), by simp [wireOf], by simp [wireOf],
        ⟨(0, 0), by simp, by simp⟩, P_nbr1 hL x hx⟩
  ends_up := by
    intro x hx hk
    exact ⟨P n x, P n (x.parent n), by simp [wireOf], by simp [wireOf],
      ⟨(0, 0), by simp, by simp⟩, ⟨(0, 0), by simp, by simp⟩⟩

lemma up_coord_bound (n : ℕ) (hn1 : 1 < n) (k r : ℕ) :
    |(n : ℝ) ^ k * (2 * (r : ℝ) + 1) / 2 - (n : ℝ) ^ (k + 1) * (2 * ((r / n : ℕ) : ℝ) + 1) / 2|
      ≤ (n : ℝ) ^ (k + 1) / 2 := by
  have hd := par_diff n k r
  have ha : ((r % n : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (show r % n + 1 ≤ n from Nat.mod_lt r (by omega))
  have ha0 : (0 : ℝ) ≤ ((r % n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
  rw [abs_sub_comm, hd, pow_succ]
  rw [abs_le]
  constructor <;> nlinarith

theorem main (n : ℕ) (hn : Even n) (hn1 : 1 < n) :
    ∃ (δ C : ℝ) (c : ℕ), 0 < δ ∧ 0 < C ∧
      ∀ (K L : ℕ), 0 < L → n ^ K ∣ L → ∃ lay : HLayout L n K,
        (∀ x y : HSite, x.Valid L n K → y.Valid L n K → x ≠ y →
          δ ≤ torusDistR L (lay.pos x) (lay.pos y)) ∧
        (∀ x d, x.Valid L n K →
          torusDistR L (lay.pos x) (lay.pos (x.nbr L n d)) ≤ C * (n : ℝ) ^ x.k) ∧
        (∀ x d, x.Valid L n K → pathLength (lay.wire (.nn x d)) ≤ C * (n : ℝ) ^ x.k) ∧
        (∀ x, x.Valid L n K → x.k + 1 < K →
          pathLength (lay.wire (.up x)) ≤ C * (n : ℝ) ^ (x.k + 1)) ∧
        ∀ z : ℝ × ℝ, {i : WireId | i.Valid L n K ∧ OnPath L z (lay.wire i)}.encard ≤ c := by
  refine ⟨1 / 2, 1, n * (n + 1) + n + 5, by norm_num, by norm_num, ?_⟩
  intro K L _ hL
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨lay n K L hL, ?_, ?_, ?_, ?_, ?_⟩
  · -- separation
    intro x y hx hy hxy
    show (1 / 2 : ℝ) ≤ torusDistR L (P n x) (P n y)
    unfold torusDistR
    apply le_ciInf
    intro m
    by_cases h1 : (x.k, x.r.1) = (y.k, y.r.1)
    · have h2 : (x.k, x.r.2) ≠ (y.k, y.r.2) := by
        intro h2
        apply hxy
        obtain ⟨xk, ⟨x1, x2⟩⟩ := x
        obtain ⟨yk, ⟨y1, y2⟩⟩ := y
        simp only [Prod.mk.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨_, rfl⟩ := h2
        rfl
      have := sep hn hn1 hL hx.1 hy.1 hx.2.2 hy.2.2 h2 m.2
      refine le_trans this (le_trans (le_of_eq ?_) (eucl_ge_snd _ _))
      simp [P]
    · have := sep hn hn1 hL hx.1 hy.1 hx.2.1 hy.2.1 h1 m.1
      refine le_trans this (le_trans (le_of_eq ?_) (eucl_ge_fst _ _))
      simp [P]
  · -- neighbour distance
    intro x d hx
    show torusDistR L (P n x) (P n (x.nbr L n d)) ≤ 1 * (n : ℝ) ^ x.k
    obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
    · refine le_trans (torusDist_le (P_nbr0 hL x hx)) ?_
      rw [eucl_shift_x _ _ (by positivity)]
      simp
    · refine le_trans (torusDist_le (P_nbr1 hL x hx)) ?_
      rw [eucl_shift_y _ _ (by positivity)]
      simp
  · -- same-slice wire length
    intro x d hx
    show pathLength (wireOf n (.nn x d)) ≤ 1 * (n : ℝ) ^ x.k
    obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
    · rw [show wireOf n (.nn x 0) = [P n x, P n x + ((n : ℝ) ^ x.k, 0)] from by simp [wireOf]]
      simp only [pathLength]
      rw [eucl_shift_x _ _ (by positivity)]
      simp
    · rw [show wireOf n (.nn x 1) = [P n x, P n x + (0, (n : ℝ) ^ x.k)] from by simp [wireOf]]
      simp only [pathLength]
      rw [eucl_shift_y _ _ (by positivity)]
      simp
  · -- promotion wire length
    intro x hx hk
    show pathLength (wireOf n (.up x)) ≤ 1 * (n : ℝ) ^ (x.k + 1)
    simp only [wireOf, pathLength, add_zero]
    have e1 : eucl (P n x) ((P n (x.parent n)).1, (P n x).2) =
        |(P n x).1 - (P n (x.parent n)).1| := by
      rw [show P n x = ((P n x).1, (P n x).2) from rfl, eucl_horiz]
    have e2 : eucl ((P n (x.parent n)).1, (P n x).2) (P n (x.parent n)) =
        |(P n x).2 - (P n (x.parent n)).2| := by
      rw [show P n (x.parent n) = ((P n (x.parent n)).1, (P n (x.parent n)).2) from rfl,
        eucl_vert]
    rw [e1, e2]
    have b1 := up_coord_bound n hn1 x.k x.r.1
    have b2 := up_coord_bound n hn1 x.k x.r.2
    simp only [P, HSite.parent]
    linarith
  · -- bounded density
    intro z
    show {i : WireId | i.Valid L n K ∧ OnPath L z (wireOf n i)}.encard ≤
      ((n * (n + 1) + n + 5 : ℕ) : ℕ∞)
    have hsub : {i : WireId | i.Valid L n K ∧ OnPath L z (wireOf n i)} ⊆
        ↑(cands n K L z) := by
      rintro w ⟨hv, hp⟩
      exact mem_cands hn hn1 hL z w hv hp
    calc _ ≤ (↑(cands n K L z) : Set WireId).encard := Set.encard_le_encard hsub
      _ = (cands n K L z).card := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ _ := by exact_mod_cast cands_card n K L z

end L72

theorem solution (n : ℕ) (hn : Even n) (hn1 : 1 < n) :
    ∃ (δ C : ℝ) (c : ℕ), 0 < δ ∧ 0 < C ∧
      ∀ (K L : ℕ), 0 < L → n ^ K ∣ L → ∃ lay : HLayout L n K,
        (∀ x y : HSite, x.Valid L n K → y.Valid L n K → x ≠ y →
          δ ≤ torusDistR L (lay.pos x) (lay.pos y)) ∧
        (∀ x d, x.Valid L n K →
          torusDistR L (lay.pos x) (lay.pos (x.nbr L n d)) ≤ C * (n : ℝ) ^ x.k) ∧
        (∀ x d, x.Valid L n K → pathLength (lay.wire (.nn x d)) ≤ C * (n : ℝ) ^ x.k) ∧
        (∀ x, x.Valid L n K → x.k + 1 < K →
          pathLength (lay.wire (.up x)) ≤ C * (n : ℝ) ^ (x.k + 1)) ∧
        ∀ z : ℝ × ℝ, {i : WireId | i.Valid L n K ∧ OnPath L z (lay.wire i)}.encard ≤ c :=
  L72.main n hn hn1
