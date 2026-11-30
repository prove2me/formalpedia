-- Prove2me | solution 1 for BraidDisk.braid_relation
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T03:02:46.742474+00:00
-- url     : https://prove2.me/submissions/8050a3aa-e5c7-4345-b432-a4b9e404ffc2

import Mathlib
import Definitions.hex_2e.hex_8c.Def_BraidDisk_eBraid

namespace Sol_BD_braid_relation

open scoped unitInterval
open Set BraidDisk

/-! ### Straight-line homotopies of strand tuples -/

/-- Pointwise linear interpolation in the level plane. -/
def lerp (t : ℝ) (a b : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

theorem lerp_zero (a b : ℝ × ℝ) : lerp 0 a b = a := by
  simp [lerp]

theorem lerp_one (a b : ℝ × ℝ) : lerp 1 a b = b := by
  simp [lerp]

theorem lerp_self (t : ℝ) (a : ℝ × ℝ) : lerp t a a = a := by
  refine Prod.ext ?_ ?_ <;> simp only [lerp] <;> ring

/-- Two interpolated points differ if one coordinate is weakly ordered at one end
and strictly (in the right direction) at the other. -/
theorem lerp_ne {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {a b a' b' : ℝ × ℝ}
    (h : (b.1 ≤ a.1 ∧ b'.1 < a'.1) ∨ (b.2 < a.2 ∧ b'.2 ≤ a'.2)) :
    lerp t a a' ≠ lerp t b b' := by
  intro hc
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  simp only [lerp] at h1 h2
  rcases h with ⟨u, v⟩ | ⟨u, v⟩
  · nlinarith [mul_le_mul_of_nonneg_left u (by linarith : (0:ℝ) ≤ 1 - t),
      mul_lt_mul_of_pos_left v ht0]
  · nlinarith [mul_lt_mul_of_pos_left u (by linarith : (0:ℝ) < 1 - t),
      mul_le_mul_of_nonneg_left v ht0.le]

/-- A straight-line homotopy between two geometric braids with the same permutation
is an isotopy as soon as the interpolated strands stay disjoint in the interior. -/
theorem straight_isotopic {n : ℕ} (β γ : GeoBraid n) (hπ : β.π = γ.π)
    (hsep : ∀ t : ℝ, 0 < t → t < 1 → ∀ z : I, 0 < (z : ℝ) → (z : ℝ) < 1 →
      ∀ k l : Fin n, k ≠ l →
      lerp t (β.strand k z) (γ.strand k z) ≠ lerp t (β.strand l z) (γ.strand l z)) :
    Isotopic β γ := by
  have hB := braidTuple_of_geoBraid β
  have hG := braidTuple_of_geoBraid γ
  refine ⟨hπ, ⟨⟨fun t k z => lerp (t : ℝ) (β.strand k z) (γ.strand k z), ?_, ?_, ?_, ?_⟩⟩⟩
  · intro k
    have ht : Continuous fun p : I × I => ((p.1 : I) : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hb' : Continuous fun p : I × I => β.strand k p.2 := (hB.2.2.1 k).comp continuous_snd
    have hg' : Continuous fun p : I × I => γ.strand k p.2 := (hG.2.2.1 k).comp continuous_snd
    exact (((continuous_const.sub ht).mul (continuous_fst.comp hb')).add
        (ht.mul (continuous_fst.comp hg'))).prodMk
      (((continuous_const.sub ht).mul (continuous_snd.comp hb')).add
        (ht.mul (continuous_snd.comp hg')))
  · intro t
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k z => ?_, fun z k l hkl => ?_⟩
    · show lerp _ (β.strand k 0) (γ.strand k 0) = _
      rw [hB.1 k, hG.1 k, lerp_self]
    · show lerp _ (β.strand k 1) (γ.strand k 1) = _
      rw [hB.2.1 k, hG.2.1 k, hπ, lerp_self]
    · have hb' := hB.2.2.1 k
      have hg' := hG.2.2.1 k
      exact (((continuous_const.mul (continuous_fst.comp hb')).add
          (continuous_const.mul (continuous_fst.comp hg')))).prodMk
        (((continuous_const.mul (continuous_snd.comp hb')).add
          (continuous_const.mul (continuous_snd.comp hg'))))
    · obtain ⟨a0, a1⟩ := hB.2.2.2.1 k z
      obtain ⟨b0, b1⟩ := hG.2.2.2.1 k z
      obtain ⟨t0, t1⟩ := t.2
      show (1 - (t : ℝ)) * (β.strand k z).1 + (t : ℝ) * (γ.strand k z).1 ∈ Icc (0 : ℝ) 1
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 t1) a0, mul_nonneg t0 b0]
      · nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 t1),
          mul_le_mul_of_nonneg_left b1 t0]
    · show lerp _ (β.strand k z) (γ.strand k z) ≠ lerp _ (β.strand l z) (γ.strand l z)
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht, lerp_zero, lerp_zero]; exact hB.2.2.2.2 z k l hkl
      rcases eq_or_lt_of_le t.2.2 with ht' | ht'
      · rw [ht', lerp_one, lerp_one]; exact hG.2.2.2.2 z k l hkl
      rcases eq_or_lt_of_le z.2.1 with hz | hz
      · have hz0 : z = 0 := Subtype.ext hz.symm
        subst hz0
        rw [hB.1 k, hG.1 k, hB.1 l, hG.1 l, lerp_self, lerp_self]
        exact fun hc => hkl (anchor_inj n hc)
      rcases eq_or_lt_of_le z.2.2 with hz' | hz'
      · have hz1 : z = 1 := Subtype.ext hz'
        subst hz1
        rw [hB.2.1 k, hG.2.1 k, hB.2.1 l, hG.2.1 l, ← hπ, lerp_self, lerp_self]
        exact fun hc => hkl (β.π.injective (anchor_inj n hc))
      exact hsep t ht ht' z hz hz' k l hkl
  · intro k z
    show lerp ((0 : I) : ℝ) _ _ = _
    rw [val_zero_I, lerp_zero]
  · intro k z
    show lerp ((1 : I) : ℝ) _ _ = _
    rw [val_one_I, lerp_one]

/-! ### Facts about the elementary braids -/

theorem ya_lt {n : ℕ} {k l : Fin n} (h : (k : ℕ) < l) : (anchor n k).2 < (anchor n l).2 := by
  simp only [anchor]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_div_iff_of_pos_right hn]
  have : ((k : ℕ) : ℝ) < ((l : ℕ) : ℝ) := by exact_mod_cast h
  linarith

theorem front (n : ℕ) (j : Fin (n - 1)) (s : I) :
    1 / 2 ≤ (eStrand n j (embed n j) s).1 ∧
      (anchor n (embed n j)).2 ≤ (eStrand n j (embed n j) s).2 ∧
      (eStrand n j (embed n j) s).2 ≤ (anchor n (iSucc n j)).2 := by
  rw [eStrand_embed]
  obtain ⟨t0, t1⟩ := tent_mem s
  obtain ⟨s0, s1⟩ := s.2
  have hlt := ya_lt (embed_lt_iSucc n j)
  refine ⟨by simp only; linarith, ?_, ?_⟩
  · show _ ≤ (1 - (s : ℝ)) * _ + (s : ℝ) * _
    nlinarith
  · show (1 - (s : ℝ)) * _ + (s : ℝ) * _ ≤ _
    nlinarith

theorem back (n : ℕ) (j : Fin (n - 1)) (s : I) :
    (eStrand n j (iSucc n j) s).1 ≤ 1 / 2 ∧
      (anchor n (embed n j)).2 ≤ (eStrand n j (iSucc n j) s).2 ∧
      (eStrand n j (iSucc n j) s).2 ≤ (anchor n (iSucc n j)).2 := by
  rw [eStrand_iSucc]
  obtain ⟨t0, t1⟩ := tent_mem s
  obtain ⟨s0, s1⟩ := s.2
  have hlt := ya_lt (embed_lt_iSucc n j)
  refine ⟨by simp only; linarith, ?_, ?_⟩
  · show _ ≤ (1 - (s : ℝ)) * _ + (s : ℝ) * _
    nlinarith
  · show (1 - (s : ℝ)) * _ + (s : ℝ) * _ ≤ _
    nlinarith

/-- Case analysis for a strand of a triple concatenation `(σ_a σ_b) σ_c`. -/
theorem e3_cases {n : ℕ} (a b c : Fin (n - 1)) (k : Fin n) (z : I) (P : ℝ × ℝ → Prop)
    (h1 : (z : ℝ) ≤ 1 / 4 → ∀ s, P (eStrand n a k s))
    (h2 : 1 / 4 < (z : ℝ) → (z : ℝ) ≤ 1 / 2 →
      ∀ s, P (eStrand n b (Equiv.swap (embed n a) (iSucc n a) k) s))
    (h3 : 1 / 2 < (z : ℝ) → ∀ s, P (eStrand n c (Equiv.swap (embed n b) (iSucc n b)
      (Equiv.swap (embed n a) (iSucc n a) k)) s)) :
    P ((concat (concat (eBraid n a) (eBraid n b)) (eBraid n c)).strand k z) := by
  rw [concat_strand]
  split_ifs with hz
  · rw [concat_strand]
    split_ifs with hz'
    · rw [isoDouble_val, min_eq_left (by linarith)] at hz'
      exact h1 (by linarith) _
    · rw [isoDouble_val, min_eq_left (by linarith)] at hz'
      exact h2 (by linarith) hz _
  · exact h3 (by linarith) _

/-! ### The three strands -/

section Triple

variable {n : ℕ} {i i' : Fin (n - 1)}

theorem hq (h : (i' : ℕ) = i + 1) : embed n i' = iSucc n i :=
  Fin.ext (by simp [embed, iSucc, h])

theorem val_p : ((embed n i : Fin n) : ℕ) = i := rfl
theorem val_q : ((iSucc n i : Fin n) : ℕ) = i + 1 := rfl
theorem val_r (h : (i' : ℕ) = i + 1) : ((iSucc n i' : Fin n) : ℕ) = i + 2 := by
  simp [iSucc, h]

theorem classify (h : (i' : ℕ) = i + 1) (k : Fin n) :
    k = embed n i ∨ k = iSucc n i ∨ k = iSucc n i' ∨
      ((k : ℕ) < i ∨ (i : ℕ) + 2 < k) := by
  rcases lt_trichotomy (k : ℕ) i with h1 | h1 | h1
  · right; right; right; left; exact h1
  · left; exact Fin.ext h1
  rcases lt_trichotomy (k : ℕ) (i + 1) with h2 | h2 | h2
  · omega
  · right; left; exact Fin.ext h2
  rcases lt_trichotomy (k : ℕ) (i + 2) with h3 | h3 | h3
  · omega
  · right; right; left; exact Fin.ext (by rw [h3, val_r h])
  · right; right; right; right; exact h3

theorem ne_of_out (h : (i' : ℕ) = i + 1) {k : Fin n} (hk : (k : ℕ) < i ∨ (i : ℕ) + 2 < k) :
    k ≠ embed n i ∧ k ≠ iSucc n i ∧ k ≠ iSucc n i' := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩ <;>
    have := congrArg Fin.val hc
  · rw [val_p] at this; omega
  · rw [val_q] at this; omega
  · rw [val_r h] at this; omega

theorem y_out (h : (i' : ℕ) = i + 1) {k : Fin n} (hk : (k : ℕ) < i ∨ (i : ℕ) + 2 < k) :
    (anchor n k).2 < (anchor n (embed n i)).2 ∨
      (anchor n (iSucc n i')).2 < (anchor n k).2 := by
  rcases hk with hk | hk
  · left; exact ya_lt (by rw [val_p]; exact hk)
  · right; exact ya_lt (by rw [val_r h]; exact hk)

theorem y_pq : (anchor n (embed n i)).2 < (anchor n (iSucc n i)).2 :=
  ya_lt (by rw [val_p, val_q]; omega)

theorem y_qr (h : (i' : ℕ) = i + 1) : (anchor n (iSucc n i)).2 < (anchor n (iSucc n i')).2 :=
  ya_lt (by rw [val_q, val_r h]; omega)

theorem y_mid (h : (i' : ℕ) = i + 1) :
    2 * (anchor n (iSucc n i)).2 = (anchor n (embed n i)).2 + (anchor n (iSucc n i')).2 := by
  have h' : (((iSucc n i' : Fin n) : ℕ) : ℝ) = (i : ℝ) + 2 := by
    rw [val_r h]; push_cast; ring
  simp only [anchor]
  rw [h', val_p, val_q]
  push_cast
  ring

theorem hrp (h : (i' : ℕ) = i + 1) : iSucc n i' ≠ embed n i := fun hc => by
  have := congrArg Fin.val hc; rw [val_r h, val_p] at this; omega

theorem hrq (h : (i' : ℕ) = i + 1) : iSucc n i' ≠ iSucc n i := fun hc => by
  have := congrArg Fin.val hc; rw [val_r h, val_q] at this; omega

theorem hpq : embed n i ≠ iSucc n i := embed_ne_iSucc n i

/-! ### The left braid `(σ_i σ_{i+1}) σ_i` -/

/-- `(σ_i σ_{i+1}) σ_i`. -/
noncomputable def LB (n : ℕ) (i i' : Fin (n - 1)) : GeoBraid n :=
  concat (concat (eBraid n i) (eBraid n i')) (eBraid n i)

/-- `(σ_{i+1} σ_i) σ_{i+1}`. -/
noncomputable def RB (n : ℕ) (i i' : Fin (n - 1)) : GeoBraid n :=
  concat (concat (eBraid n i') (eBraid n i)) (eBraid n i')

theorem L_P (h : (i' : ℕ) = i + 1) (z : I) :
    1 / 2 ≤ ((LB n i i').strand (embed n i) z).1 ∧
    (anchor n (embed n i)).2 ≤ ((LB n i i').strand (embed n i) z).2 ∧
    ((LB n i i').strand (embed n i) z).2 ≤ (anchor n (iSucc n i')).2 ∧
    (1 / 2 < (z : ℝ) → ((LB n i i').strand (embed n i) z).2 = (anchor n (iSucc n i')).2) := by
  have hqr := y_qr h
  have hpq' := y_pq (n := n) (i := i)
  refine e3_cases i i' i _ z (fun v => 1 / 2 ≤ v.1 ∧ (anchor n (embed n i)).2 ≤ v.2 ∧
    v.2 ≤ (anchor n (iSucc n i')).2 ∧ (1 / 2 < (z : ℝ) → v.2 = (anchor n (iSucc n i')).2))
    ?_ ?_ ?_
  · intro hz s
    obtain ⟨a, b, c⟩ := front n i s
    exact ⟨a, b, by linarith, fun hc => absurd hc (by linarith)⟩
  · intro hz hz' s
    rw [Equiv.swap_apply_left]
    have := front n i' s
    rw [hq h] at this
    obtain ⟨a, b, c⟩ := this
    exact ⟨a, by linarith, c, fun hc => absurd hc (by linarith)⟩
  · intro hz s
    rw [Equiv.swap_apply_left, hq h, Equiv.swap_apply_left,
      eStrand_other n i (hrp h) (hrq h)]
    exact ⟨by simp [anchor], by linarith, le_rfl, fun _ => rfl⟩

theorem L_Q (h : (i' : ℕ) = i + 1) (z : I) :
    (anchor n (embed n i)).2 ≤ ((LB n i i').strand (iSucc n i) z).2 ∧
    ((LB n i i').strand (iSucc n i) z).2 ≤ (anchor n (iSucc n i)).2 ∧
    ((z : ℝ) ≤ 1 / 2 → ((LB n i i').strand (iSucc n i) z).1 ≤ 1 / 2) ∧
    (1 / 4 < (z : ℝ) → 1 / 2 ≤ ((LB n i i').strand (iSucc n i) z).1) := by
  have hqr := y_qr h
  have hpq' := y_pq (n := n) (i := i)
  refine e3_cases i i' i _ z (fun v => (anchor n (embed n i)).2 ≤ v.2 ∧
    v.2 ≤ (anchor n (iSucc n i)).2 ∧ ((z : ℝ) ≤ 1 / 2 → v.1 ≤ 1 / 2) ∧
    (1 / 4 < (z : ℝ) → 1 / 2 ≤ v.1)) ?_ ?_ ?_
  · intro hz s
    obtain ⟨a, b, c⟩ := back n i s
    exact ⟨b, c, fun _ => a, fun hc => absurd hc (by linarith)⟩
  · intro hz hz' s
    rw [Equiv.swap_apply_right]
    have hp1 : embed n i ≠ embed n i' := by rw [hq h]; exact hpq
    have hp2 : embed n i ≠ iSucc n i' := fun hc => hrp h hc.symm
    rw [eStrand_other n i' hp1 hp2]
    exact ⟨le_rfl, by linarith, fun _ => by simp [anchor], fun _ => by simp [anchor]⟩
  · intro hz s
    have hp1 : embed n i ≠ embed n i' := by rw [hq h]; exact hpq
    have hp2 : embed n i ≠ iSucc n i' := fun hc => hrp h hc.symm
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp1 hp2]
    obtain ⟨a, b, c⟩ := front n i s
    exact ⟨b, c, fun hc => absurd hc (by linarith), fun _ => a⟩

theorem L_R (h : (i' : ℕ) = i + 1) (z : I) :
    ((LB n i i').strand (iSucc n i') z).1 ≤ 1 / 2 ∧
    (anchor n (embed n i)).2 ≤ ((LB n i i').strand (iSucc n i') z).2 ∧
    ((LB n i i').strand (iSucc n i') z).2 ≤ (anchor n (iSucc n i')).2 ∧
    ((z : ℝ) ≤ 1 / 4 → ((LB n i i').strand (iSucc n i') z).2 = (anchor n (iSucc n i')).2) := by
  have hqr := y_qr h
  have hpq' := y_pq (n := n) (i := i)
  refine e3_cases i i' i _ z (fun v => v.1 ≤ 1 / 2 ∧ (anchor n (embed n i)).2 ≤ v.2 ∧
    v.2 ≤ (anchor n (iSucc n i')).2 ∧ ((z : ℝ) ≤ 1 / 4 → v.2 = (anchor n (iSucc n i')).2))
    ?_ ?_ ?_
  · intro hz s
    rw [eStrand_other n i (hrp h) (hrq h)]
    exact ⟨by simp [anchor], by linarith, le_rfl, fun _ => rfl⟩
  · intro hz hz' s
    rw [Equiv.swap_apply_of_ne_of_ne (hrp h) (hrq h)]
    obtain ⟨a, b, c⟩ := back n i' s
    rw [hq h] at b
    exact ⟨a, by linarith, c, fun hc => absurd hc (by linarith)⟩
  · intro hz s
    rw [Equiv.swap_apply_of_ne_of_ne (hrp h) (hrq h), hq h, Equiv.swap_apply_right]
    obtain ⟨a, b, c⟩ := back n i s
    exact ⟨a, b, by linarith, fun hc => absurd hc (by linarith)⟩

theorem L_o (h : (i' : ℕ) = i + 1) (z : I) {k : Fin n}
    (hk : (k : ℕ) < i ∨ (i : ℕ) + 2 < k) :
    ((LB n i i').strand k z).1 = 1 / 2 ∧ ((LB n i i').strand k z).2 = (anchor n k).2 := by
  obtain ⟨k1, k2, k3⟩ := ne_of_out h hk
  have k1' : k ≠ embed n i' := by rw [hq h]; exact k2
  refine e3_cases i i' i _ z (fun v => v.1 = 1 / 2 ∧ v.2 = (anchor n k).2) ?_ ?_ ?_
  · intro _ s
    rw [eStrand_other n i k1 k2]; exact ⟨rfl, rfl⟩
  · intro _ _ s
    rw [Equiv.swap_apply_of_ne_of_ne k1 k2, eStrand_other n i' k1' k3]; exact ⟨rfl, rfl⟩
  · intro _ s
    rw [Equiv.swap_apply_of_ne_of_ne k1 k2, Equiv.swap_apply_of_ne_of_ne k1' k3,
      eStrand_other n i k1 k2]; exact ⟨rfl, rfl⟩

/-! ### The right braid `(σ_{i+1} σ_i) σ_{i+1}` -/

theorem R_P (h : (i' : ℕ) = i + 1) (z : I) :
    1 / 2 ≤ ((RB n i i').strand (embed n i) z).1 ∧
    (anchor n (embed n i)).2 ≤ ((RB n i i').strand (embed n i) z).2 ∧
    ((RB n i i').strand (embed n i) z).2 ≤ (anchor n (iSucc n i')).2 ∧
    ((z : ℝ) ≤ 1 / 4 → ((RB n i i').strand (embed n i) z).2 = (anchor n (embed n i)).2) := by
  have hqr := y_qr h
  have hpq' := y_pq (n := n) (i := i)
  have hp1 : embed n i ≠ embed n i' := by rw [hq h]; exact hpq
  have hp2 : embed n i ≠ iSucc n i' := fun hc => hrp h hc.symm
  refine e3_cases i' i i' _ z (fun v => 1 / 2 ≤ v.1 ∧ (anchor n (embed n i)).2 ≤ v.2 ∧
    v.2 ≤ (anchor n (iSucc n i')).2 ∧ ((z : ℝ) ≤ 1 / 4 → v.2 = (anchor n (embed n i)).2))
    ?_ ?_ ?_
  · intro hz s
    rw [eStrand_other n i' hp1 hp2]
    exact ⟨by simp [anchor], le_rfl, by linarith, fun _ => rfl⟩
  · intro hz hz' s
    rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2]
    obtain ⟨a, b, c⟩ := front n i s
    exact ⟨a, b, by linarith, fun hc => absurd hc (by linarith)⟩
  · intro hz s
    rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2, Equiv.swap_apply_left]
    have := front n i' s
    rw [hq h] at this
    obtain ⟨a, b, c⟩ := this
    exact ⟨a, by linarith, c, fun hc => absurd hc (by linarith)⟩

theorem R_Q (h : (i' : ℕ) = i + 1) (z : I) :
    (anchor n (iSucc n i)).2 ≤ ((RB n i i').strand (iSucc n i) z).2 ∧
    ((RB n i i').strand (iSucc n i) z).2 ≤ (anchor n (iSucc n i')).2 ∧
    ((z : ℝ) ≤ 1 / 2 → 1 / 2 ≤ ((RB n i i').strand (iSucc n i) z).1) ∧
    (1 / 4 < (z : ℝ) → ((RB n i i').strand (iSucc n i) z).1 ≤ 1 / 2) := by
  have hqr := y_qr h
  have hpq' := y_pq (n := n) (i := i)
  refine e3_cases i' i i' _ z (fun v => (anchor n (iSucc n i)).2 ≤ v.2 ∧
    v.2 ≤ (anchor n (iSucc n i')).2 ∧ ((z : ℝ) ≤ 1 / 2 → 1 / 2 ≤ v.1) ∧
    (1 / 4 < (z : ℝ) → v.1 ≤ 1 / 2)) ?_ ?_ ?_
  · intro hz s
    have := front n i' s
    rw [hq h] at this
    obtain ⟨a, b, c⟩ := this
    exact ⟨b, c, fun _ => a, fun hc => absurd hc (by linarith)⟩
  · intro hz hz' s
    rw [hq h, Equiv.swap_apply_left, eStrand_other n i (hrp h) (hrq h)]
    exact ⟨by linarith, le_rfl, fun _ => by simp [anchor], fun _ => by simp [anchor]⟩
  · intro hz s
    rw [hq h, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hrp h) (hrq h)]
    obtain ⟨a, b, c⟩ := back n i' s
    rw [hq h] at b
    exact ⟨b, c, fun hc => absurd hc (by linarith), fun _ => a⟩

theorem R_R (h : (i' : ℕ) = i + 1) (z : I) :
    ((RB n i i').strand (iSucc n i') z).1 ≤ 1 / 2 ∧
    (anchor n (embed n i)).2 ≤ ((RB n i i').strand (iSucc n i') z).2 ∧
    ((RB n i i').strand (iSucc n i') z).2 ≤ (anchor n (iSucc n i')).2 ∧
    (1 / 2 < (z : ℝ) → ((RB n i i').strand (iSucc n i') z).2 = (anchor n (embed n i)).2) := by
  have hqr := y_qr h
  have hpq' := y_pq (n := n) (i := i)
  have hp1 : embed n i ≠ embed n i' := by rw [hq h]; exact hpq
  have hp2 : embed n i ≠ iSucc n i' := fun hc => hrp h hc.symm
  refine e3_cases i' i i' _ z (fun v => v.1 ≤ 1 / 2 ∧ (anchor n (embed n i)).2 ≤ v.2 ∧
    v.2 ≤ (anchor n (iSucc n i')).2 ∧ (1 / 2 < (z : ℝ) → v.2 = (anchor n (embed n i)).2))
    ?_ ?_ ?_
  · intro hz s
    obtain ⟨a, b, c⟩ := back n i' s
    rw [hq h] at b
    exact ⟨a, by linarith, c, fun hc => absurd hc (by linarith)⟩
  · intro hz hz' s
    rw [hq h, Equiv.swap_apply_right]
    obtain ⟨a, b, c⟩ := back n i s
    exact ⟨a, b, by linarith, fun hc => absurd hc (by linarith)⟩
  · intro hz s
    rw [hq h, Equiv.swap_apply_right, Equiv.swap_apply_right,
      eStrand_other n i' hp1 hp2]
    exact ⟨by simp [anchor], le_rfl, by linarith, fun _ => rfl⟩

theorem R_o (h : (i' : ℕ) = i + 1) (z : I) {k : Fin n}
    (hk : (k : ℕ) < i ∨ (i : ℕ) + 2 < k) :
    ((RB n i i').strand k z).1 = 1 / 2 ∧ ((RB n i i').strand k z).2 = (anchor n k).2 := by
  obtain ⟨k1, k2, k3⟩ := ne_of_out h hk
  have k1' : k ≠ embed n i' := by rw [hq h]; exact k2
  refine e3_cases i' i i' _ z (fun v => v.1 = 1 / 2 ∧ v.2 = (anchor n k).2) ?_ ?_ ?_
  · intro _ s
    rw [eStrand_other n i' k1' k3]; exact ⟨rfl, rfl⟩
  · intro _ _ s
    rw [Equiv.swap_apply_of_ne_of_ne k1' k3, eStrand_other n i k1 k2]; exact ⟨rfl, rfl⟩
  · intro _ s
    rw [Equiv.swap_apply_of_ne_of_ne k1' k3, Equiv.swap_apply_of_ne_of_ne k1 k2,
      eStrand_other n i' k1' k3]; exact ⟨rfl, rfl⟩

/-! ### The middle braid: the half twist

Strand `i` moves straight to position `i+2` in front, strand `i+2` moves straight to
position `i` behind, and strand `i+1` stays vertical. -/

theorem tent_pos (z : I) (h0 : 0 < (z : ℝ)) (h1 : (z : ℝ) < 1) : 0 < ((tent z : I) : ℝ) := by
  rcases (tent_mem z).1.lt_or_eq with h | h
  · exact h
  · rcases tent_zero_case z h.symm with h' | h' <;> linarith

theorem tent0 : ((tent 0 : I) : ℝ) = 0 := by rw [tent_zero]; rfl
theorem tent1 : ((tent 1 : I) : ℝ) = 0 := by rw [tent_one]; rfl

variable (n i i') in
noncomputable def Mstr (k : Fin n) (z : I) : ℝ × ℝ :=
  if k = embed n i then
    (1 / 2 + 1 / 4 * ((tent z : I) : ℝ),
      (1 - (z : ℝ)) * (anchor n (embed n i)).2 + (z : ℝ) * (anchor n (iSucc n i')).2)
  else if k = iSucc n i' then
    (1 / 2 - 1 / 4 * ((tent z : I) : ℝ),
      (1 - (z : ℝ)) * (anchor n (iSucc n i')).2 + (z : ℝ) * (anchor n (embed n i)).2)
  else anchor n k

theorem Mstr_p (z : I) : Mstr n i i' (embed n i) z =
    (1 / 2 + 1 / 4 * ((tent z : I) : ℝ),
      (1 - (z : ℝ)) * (anchor n (embed n i)).2 + (z : ℝ) * (anchor n (iSucc n i')).2) := by
  unfold Mstr; rw [if_pos rfl]

theorem Mstr_r (h : (i' : ℕ) = i + 1) (z : I) : Mstr n i i' (iSucc n i') z =
    (1 / 2 - 1 / 4 * ((tent z : I) : ℝ),
      (1 - (z : ℝ)) * (anchor n (iSucc n i')).2 + (z : ℝ) * (anchor n (embed n i)).2) := by
  unfold Mstr; rw [if_neg (hrp h), if_pos rfl]

theorem Mstr_o {k : Fin n} (h1 : k ≠ embed n i) (h2 : k ≠ iSucc n i') (z : I) :
    Mstr n i i' k z = anchor n k := by
  simp only [Mstr, if_neg h1, if_neg h2]

theorem Mstr_zero (h : (i' : ℕ) = i + 1) (k : Fin n) : Mstr n i i' k 0 = anchor n k := by
  rcases eq_or_ne k (embed n i) with rfl | h1
  · rw [Mstr_p, tent0]; exact Prod.ext (by simp [anchor]) (by simp)
  rcases eq_or_ne k (iSucc n i') with rfl | h2
  · rw [Mstr_r h, tent0]; exact Prod.ext (by simp [anchor]) (by simp)
  exact Mstr_o h1 h2 0

theorem Mstr_one (h : (i' : ℕ) = i + 1) (k : Fin n) :
    Mstr n i i' k 1 = anchor n (Equiv.swap (embed n i) (iSucc n i') k) := by
  rcases eq_or_ne k (embed n i) with rfl | h1
  · rw [Mstr_p, tent1, Equiv.swap_apply_left]; exact Prod.ext (by simp [anchor]) (by simp)
  rcases eq_or_ne k (iSucc n i') with rfl | h2
  · rw [Mstr_r h, tent1, Equiv.swap_apply_right]; exact Prod.ext (by simp [anchor]) (by simp)
  rw [Mstr_o h1 h2 1, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem Mstr_continuous (h : (i' : ℕ) = i + 1) (k : Fin n) : Continuous (Mstr n i i' k) := by
  have hval : Continuous fun z : I => ((z : I) : ℝ) := continuous_subtype_val
  have hty : Continuous fun z : I => ((tent z : I) : ℝ) :=
    continuous_subtype_val.comp tent_continuous
  rcases eq_or_ne k (embed n i) with rfl | h1
  · exact ((continuous_const.add (continuous_const.mul hty)).prodMk
      (((continuous_const.sub hval).mul continuous_const).add (hval.mul continuous_const))).congr
      fun z => (Mstr_p z).symm
  rcases eq_or_ne k (iSucc n i') with rfl | h2
  · exact ((continuous_const.sub (continuous_const.mul hty)).prodMk
      (((continuous_const.sub hval).mul continuous_const).add (hval.mul continuous_const))).congr
      fun z => (Mstr_r h z).symm
  exact continuous_const.congr fun z => (Mstr_o h1 h2 z).symm

theorem pt_ne {a b : ℝ × ℝ} (h : b.1 < a.1 ∨ b.2 < a.2) : a ≠ b := by
  intro hc; subst hc; rcases h with h | h <;> exact lt_irrefl _ h

theorem Mstr_disjoint (h : (i' : ℕ) = i + 1) (z : I) {k l : Fin n} (hkl : k ≠ l) :
    Mstr n i i' k z ≠ Mstr n i i' l z := by
  rcases eq_or_lt_of_le z.2.1 with hz | hz0
  · have hz0 : z = 0 := Subtype.ext hz.symm
    subst hz0
    rw [Mstr_zero h, Mstr_zero h]; exact fun hc => hkl (anchor_inj n hc)
  rcases eq_or_lt_of_le z.2.2 with hz | hz1
  · have hz1 : z = 1 := Subtype.ext hz
    subst hz1
    rw [Mstr_one h, Mstr_one h]
    exact fun hc => hkl ((Equiv.swap _ _).injective (anchor_inj n hc))
  have tp := tent_pos z hz0 hz1
  have hqr := y_qr h
  have hpq' := y_pq (n := n) (i := i)
  have key : ∀ k l : Fin n, k ≠ l → k = embed n i ∨ k = iSucc n i' →
      Mstr n i i' k z ≠ Mstr n i i' l z := by
    intro k l hkl hk
    rcases hk with rfl | rfl
    · rcases eq_or_ne l (iSucc n i') with rfl | h2
      · rw [Mstr_p, Mstr_r h]; exact pt_ne (Or.inl (by simp only; linarith))
      · rw [Mstr_p, Mstr_o (Ne.symm hkl) h2]
        exact pt_ne (Or.inl (by simp only [anchor]; linarith))
    · rcases eq_or_ne l (embed n i) with rfl | h1
      · rw [Mstr_p, Mstr_r h]; exact (pt_ne (Or.inl (by simp only; linarith))).symm
      · rw [Mstr_r h, Mstr_o h1 (Ne.symm hkl)]
        exact (pt_ne (Or.inl (by simp only [anchor]; linarith))).symm
  by_cases hk : k = embed n i ∨ k = iSucc n i'
  · exact key k l hkl hk
  by_cases hl : l = embed n i ∨ l = iSucc n i'
  · exact (key l k (Ne.symm hkl) hl).symm
  push Not at hk hl
  rw [Mstr_o hk.1 hk.2, Mstr_o hl.1 hl.2]
  exact fun hc => hkl (anchor_inj n hc)

variable (n i i') in
/-- The half twist: the common normal form of both sides of the braid relation. -/
noncomputable def MB (h : (i' : ℕ) = i + 1) : GeoBraid n where
  toBraidData := ⟨Mstr n i i', Equiv.swap (embed n i) (iSucc n i')⟩
  cond := by
    refine ⟨fun k => Mstr_zero h k, fun k => Mstr_one h k, fun k => Mstr_continuous h k,
      fun k z => ?_, fun z k l hkl => Mstr_disjoint h z hkl⟩
    show (Mstr n i i' k z).1 ∈ Icc (0 : ℝ) 1
    obtain ⟨t0, t1⟩ := tent_mem z
    rcases eq_or_ne k (embed n i) with rfl | h1
    · rw [Mstr_p]; exact ⟨by simp only; linarith, by simp only; linarith⟩
    rcases eq_or_ne k (iSucc n i') with rfl | h2
    · rw [Mstr_r h]; exact ⟨by simp only; linarith, by simp only; linarith⟩
    rw [Mstr_o h1 h2]; exact ⟨by norm_num [anchor], by norm_num [anchor]⟩

theorem MB_strand (h : (i' : ℕ) = i + 1) (k : Fin n) (z : I) :
    (MB n i i' h).strand k z = Mstr n i i' k z := rfl

theorem MB_π (h : (i' : ℕ) = i + 1) :
    (MB n i i' h).π = Equiv.swap (embed n i) (iSucc n i') := rfl

theorem M_P (h : (i' : ℕ) = i + 1) (z : I) (hz0 : 0 < (z : ℝ)) (hz1 : (z : ℝ) < 1) :
    1 / 2 < ((MB n i i' h).strand (embed n i) z).1 ∧
    (anchor n (embed n i)).2 ≤ ((MB n i i' h).strand (embed n i) z).2 ∧
    ((MB n i i' h).strand (embed n i) z).2 ≤ (anchor n (iSucc n i')).2 ∧
    (1 / 2 ≤ (z : ℝ) → (anchor n (iSucc n i)).2 ≤ ((MB n i i' h).strand (embed n i) z).2) ∧
    ((z : ℝ) ≤ 1 / 2 → ((MB n i i' h).strand (embed n i) z).2 ≤ (anchor n (iSucc n i)).2) := by
  rw [MB_strand, Mstr_p]
  have tp := tent_pos z hz0 hz1
  have hm := y_mid h
  have hd : (anchor n (embed n i)).2 < (anchor n (iSucc n i')).2 := by
    linarith [y_qr h, y_pq (n := n) (i := i)]
  simp only
  refine ⟨by linarith, by nlinarith, by nlinarith, fun hz => by nlinarith, fun hz => by nlinarith⟩

theorem M_R (h : (i' : ℕ) = i + 1) (z : I) (hz0 : 0 < (z : ℝ)) (hz1 : (z : ℝ) < 1) :
    ((MB n i i' h).strand (iSucc n i') z).1 < 1 / 2 ∧
    (anchor n (embed n i)).2 ≤ ((MB n i i' h).strand (iSucc n i') z).2 ∧
    ((MB n i i' h).strand (iSucc n i') z).2 ≤ (anchor n (iSucc n i')).2 ∧
    ((z : ℝ) ≤ 1 / 2 → (anchor n (iSucc n i)).2 ≤ ((MB n i i' h).strand (iSucc n i') z).2) ∧
    (1 / 2 ≤ (z : ℝ) → ((MB n i i' h).strand (iSucc n i') z).2 ≤ (anchor n (iSucc n i)).2) := by
  rw [MB_strand, Mstr_r h]
  have tp := tent_pos z hz0 hz1
  have hm := y_mid h
  have hd : (anchor n (embed n i)).2 < (anchor n (iSucc n i')).2 := by
    linarith [y_qr h, y_pq (n := n) (i := i)]
  simp only
  refine ⟨by linarith, by nlinarith, by nlinarith, fun hz => by nlinarith, fun hz => by nlinarith⟩

theorem M_Q (h : (i' : ℕ) = i + 1) (z : I) :
    ((MB n i i' h).strand (iSucc n i) z).1 = 1 / 2 ∧
    ((MB n i i' h).strand (iSucc n i) z).2 = (anchor n (iSucc n i)).2 := by
  rw [MB_strand, Mstr_o (Ne.symm hpq) (Ne.symm (hrq h))]
  exact ⟨rfl, rfl⟩

theorem M_o (h : (i' : ℕ) = i + 1) (z : I) {k : Fin n}
    (hk : (k : ℕ) < i ∨ (i : ℕ) + 2 < k) :
    ((MB n i i' h).strand k z).1 = 1 / 2 ∧ ((MB n i i' h).strand k z).2 = (anchor n k).2 := by
  obtain ⟨k1, k2, k3⟩ := ne_of_out h hk
  rw [MB_strand, Mstr_o k1 k3]
  exact ⟨rfl, rfl⟩

/-! ### Permutations -/

theorem swap3 (h : (i' : ℕ) = i + 1) (k : Fin n) :
    Equiv.swap (embed n i) (iSucc n i) (Equiv.swap (iSucc n i) (iSucc n i')
        (Equiv.swap (embed n i) (iSucc n i) k)) = Equiv.swap (embed n i) (iSucc n i') k ∧
    Equiv.swap (iSucc n i) (iSucc n i') (Equiv.swap (embed n i) (iSucc n i)
        (Equiv.swap (iSucc n i) (iSucc n i') k)) = Equiv.swap (embed n i) (iSucc n i') k := by
  have a := hpq (n := n) (i := i)
  have b := hrp h
  have c := hrq h
  rcases classify h k with rfl | rfl | rfl | hk
  · simp [Equiv.swap_apply_def, a, b, c, a.symm, b.symm, c.symm]
  · simp [Equiv.swap_apply_def, a, b, c, a.symm, b.symm, c.symm]
  · simp [Equiv.swap_apply_def, a, b, c, a.symm, b.symm, c.symm]
  · obtain ⟨k1, k2, k3⟩ := ne_of_out h hk
    simp [Equiv.swap_apply_def, k1, k2, k3]

theorem LB_π (h : (i' : ℕ) = i + 1) : (LB n i i').π = (MB n i i' h).π := by
  ext k : 1
  simp only [LB, MB_π, concat_π, eBraid_π, Equiv.trans_apply]
  rw [hq h]
  exact (swap3 h k).1

theorem RB_π (h : (i' : ℕ) = i + 1) : (RB n i i').π = (MB n i i' h).π := by
  ext k : 1
  simp only [RB, MB_π, concat_π, eBraid_π, Equiv.trans_apply]
  rw [hq h]
  exact (swap3 h k).2

/-! ### Disjointness of the straight-line homotopies -/

set_option maxHeartbeats 4000000 in
theorem hsepL (h : (i' : ℕ) = i + 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (z : I)
    (hz0 : 0 < (z : ℝ)) (hz1 : (z : ℝ) < 1) (k l : Fin n) (hkl : k ≠ l) :
    lerp t ((LB n i i').strand k z) ((MB n i i' h).strand k z) ≠
      lerp t ((LB n i i').strand l z) ((MB n i i' h).strand l z) := by
  have hqr := y_qr h
  have hpq' := y_pq (n := n) (i := i)
  obtain ⟨LP1, LP2, LP3, LP4⟩ := L_P h z
  obtain ⟨LQ1, LQ2, LQ3, LQ4⟩ := L_Q h z
  obtain ⟨LR1, LR2, LR3, LR4⟩ := L_R h z
  obtain ⟨MP1, MP2, MP3, MP4, MP5⟩ := M_P h z hz0 hz1
  obtain ⟨MR1, MR2, MR3, MR4, MR5⟩ := M_R h z hz0 hz1
  obtain ⟨MQ1, MQ2⟩ := M_Q h z
  rcases le_or_gt (z : ℝ) (1 / 4) with hA | hA
  · replace LR4 := LR4 hA
    replace LQ3 := LQ3 (by linarith)
    replace MP5 := MP5 (by linarith)
    replace MR4 := MR4 (by linarith)
    clear LP4 LQ4 MP4 MR5
    rcases classify h k with rfl | rfl | rfl | hk <;> [skip; skip; skip;
      (obtain ⟨Lk1, Lk2⟩ := L_o h z hk; obtain ⟨Mk1, Mk2⟩ := M_o h z hk;
       rcases y_out h hk with yk | yk)]
    all_goals (rcases classify h l with rfl | rfl | rfl | hl <;> [skip; skip; skip;
      (obtain ⟨Ll1, Ll2⟩ := L_o h z hl; obtain ⟨Ml1, Ml2⟩ := M_o h z hl;
       rcases y_out h hl with yl | yl)])
    all_goals try exact absurd rfl hkl
    all_goals try rcases Nat.lt_or_gt_of_ne (fun hc => hkl (Fin.ext hc)) with kl | kl
    all_goals try have ykl := ya_lt kl
    all_goals first
      | exact lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)).symm
      | exact lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)).symm

  rcases le_or_gt (z : ℝ) (1 / 2) with hB | hB
  · replace LQ3 := LQ3 hB
    replace LQ4 := LQ4 hA
    replace MP5 := MP5 hB
    replace MR4 := MR4 hB
    clear LP4 LR4 MP4 MR5
    rcases classify h k with rfl | rfl | rfl | hk <;> [skip; skip; skip;
      (obtain ⟨Lk1, Lk2⟩ := L_o h z hk; obtain ⟨Mk1, Mk2⟩ := M_o h z hk;
       rcases y_out h hk with yk | yk)]
    all_goals (rcases classify h l with rfl | rfl | rfl | hl <;> [skip; skip; skip;
      (obtain ⟨Ll1, Ll2⟩ := L_o h z hl; obtain ⟨Ml1, Ml2⟩ := M_o h z hl;
       rcases y_out h hl with yl | yl)])
    all_goals try exact absurd rfl hkl
    all_goals try rcases Nat.lt_or_gt_of_ne (fun hc => hkl (Fin.ext hc)) with kl | kl
    all_goals try have ykl := ya_lt kl
    all_goals first
      | exact lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)).symm
      | exact lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)).symm

  · replace LP4 := LP4 hB
    replace LQ4 := LQ4 hA
    replace MP4 := MP4 hB.le
    replace MR5 := MR5 hB.le
    clear LQ3 LR4 MP5 MR4
    rcases classify h k with rfl | rfl | rfl | hk <;> [skip; skip; skip;
      (obtain ⟨Lk1, Lk2⟩ := L_o h z hk; obtain ⟨Mk1, Mk2⟩ := M_o h z hk;
       rcases y_out h hk with yk | yk)]
    all_goals (rcases classify h l with rfl | rfl | rfl | hl <;> [skip; skip; skip;
      (obtain ⟨Ll1, Ll2⟩ := L_o h z hl; obtain ⟨Ml1, Ml2⟩ := M_o h z hl;
       rcases y_out h hl with yl | yl)])
    all_goals try exact absurd rfl hkl
    all_goals try rcases Nat.lt_or_gt_of_ne (fun hc => hkl (Fin.ext hc)) with kl | kl
    all_goals try have ykl := ya_lt kl
    all_goals first
      | exact lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)).symm
      | exact lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)).symm


set_option maxHeartbeats 4000000 in
theorem hsepR (h : (i' : ℕ) = i + 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (z : I)
    (hz0 : 0 < (z : ℝ)) (hz1 : (z : ℝ) < 1) (k l : Fin n) (hkl : k ≠ l) :
    lerp t ((RB n i i').strand k z) ((MB n i i' h).strand k z) ≠
      lerp t ((RB n i i').strand l z) ((MB n i i' h).strand l z) := by
  have hqr := y_qr h
  have hpq' := y_pq (n := n) (i := i)
  obtain ⟨LP1, LP2, LP3, LP4⟩ := R_P h z
  obtain ⟨LQ1, LQ2, LQ3, LQ4⟩ := R_Q h z
  obtain ⟨LR1, LR2, LR3, LR4⟩ := R_R h z
  obtain ⟨MP1, MP2, MP3, MP4, MP5⟩ := M_P h z hz0 hz1
  obtain ⟨MR1, MR2, MR3, MR4, MR5⟩ := M_R h z hz0 hz1
  obtain ⟨MQ1, MQ2⟩ := M_Q h z
  rcases le_or_gt (z : ℝ) (1 / 4) with hA | hA
  · replace LP4 := LP4 hA
    replace LQ3 := LQ3 (by linarith)
    replace MP5 := MP5 (by linarith)
    replace MR4 := MR4 (by linarith)
    clear LR4 LQ4 MP4 MR5
    rcases classify h k with rfl | rfl | rfl | hk <;> [skip; skip; skip;
      (obtain ⟨Lk1, Lk2⟩ := R_o h z hk; obtain ⟨Mk1, Mk2⟩ := M_o h z hk;
       rcases y_out h hk with yk | yk)]
    all_goals (rcases classify h l with rfl | rfl | rfl | hl <;> [skip; skip; skip;
      (obtain ⟨Ll1, Ll2⟩ := R_o h z hl; obtain ⟨Ml1, Ml2⟩ := M_o h z hl;
       rcases y_out h hl with yl | yl)])
    all_goals try exact absurd rfl hkl
    all_goals try rcases Nat.lt_or_gt_of_ne (fun hc => hkl (Fin.ext hc)) with kl | kl
    all_goals try have ykl := ya_lt kl
    all_goals first
      | exact lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)).symm
      | exact lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)).symm

  rcases le_or_gt (z : ℝ) (1 / 2) with hB | hB
  · replace LQ3 := LQ3 hB
    replace LQ4 := LQ4 hA
    replace MP5 := MP5 hB
    replace MR4 := MR4 hB
    clear LP4 LR4 MP4 MR5
    rcases classify h k with rfl | rfl | rfl | hk <;> [skip; skip; skip;
      (obtain ⟨Lk1, Lk2⟩ := R_o h z hk; obtain ⟨Mk1, Mk2⟩ := M_o h z hk;
       rcases y_out h hk with yk | yk)]
    all_goals (rcases classify h l with rfl | rfl | rfl | hl <;> [skip; skip; skip;
      (obtain ⟨Ll1, Ll2⟩ := R_o h z hl; obtain ⟨Ml1, Ml2⟩ := M_o h z hl;
       rcases y_out h hl with yl | yl)])
    all_goals try exact absurd rfl hkl
    all_goals try rcases Nat.lt_or_gt_of_ne (fun hc => hkl (Fin.ext hc)) with kl | kl
    all_goals try have ykl := ya_lt kl
    all_goals first
      | exact lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)).symm
      | exact lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)).symm

  · replace LR4 := LR4 hB
    replace LQ4 := LQ4 hA
    replace MP4 := MP4 hB.le
    replace MR5 := MR5 hB.le
    clear LQ3 LP4 MP5 MR4
    rcases classify h k with rfl | rfl | rfl | hk <;> [skip; skip; skip;
      (obtain ⟨Lk1, Lk2⟩ := R_o h z hk; obtain ⟨Mk1, Mk2⟩ := M_o h z hk;
       rcases y_out h hk with yk | yk)]
    all_goals (rcases classify h l with rfl | rfl | rfl | hl <;> [skip; skip; skip;
      (obtain ⟨Ll1, Ll2⟩ := R_o h z hl; obtain ⟨Ml1, Ml2⟩ := M_o h z hl;
       rcases y_out h hl with yl | yl)])
    all_goals try exact absurd rfl hkl
    all_goals try rcases Nat.lt_or_gt_of_ne (fun hc => hkl (Fin.ext hc)) with kl | kl
    all_goals try have ykl := ya_lt kl
    all_goals first
      | exact lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inl ⟨by linarith, by linarith⟩)).symm
      | exact lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)
      | exact (lerp_ne ht0 ht1 (Or.inr ⟨by linarith, by linarith⟩)).symm


theorem braid_isotopic (h : (i' : ℕ) = i + 1) : Isotopic (LB n i i') (RB n i i') :=
  isotopic_trans (straight_isotopic _ _ (LB_π h) (hsepL h))
    (isotopic_symm (straight_isotopic _ _ (RB_π h) (hsepR h)))

end Triple

end Sol_BD_braid_relation

theorem solution (n : ℕ) (i : Fin (n - 1)) (hi : (i : ℕ) + 2 < n) :
    BraidDisk.braidClass (BraidDisk.eBraid n i)
        * BraidDisk.braidClass (BraidDisk.eBraid n ⟨(i : ℕ) + 1, by omega⟩)
        * BraidDisk.braidClass (BraidDisk.eBraid n i)
      = BraidDisk.braidClass (BraidDisk.eBraid n ⟨(i : ℕ) + 1, by omega⟩)
        * BraidDisk.braidClass (BraidDisk.eBraid n i)
        * BraidDisk.braidClass (BraidDisk.eBraid n ⟨(i : ℕ) + 1, by omega⟩) := by
  show BraidDisk.mulBraid (BraidDisk.mulBraid _ _) _
    = BraidDisk.mulBraid (BraidDisk.mulBraid _ _) _
  rw [BraidDisk.mulBraid_mk, BraidDisk.mulBraid_mk, BraidDisk.mulBraid_mk,
    BraidDisk.mulBraid_mk]
  exact Quotient.sound
    (Sol_BD_braid_relation.braid_isotopic (n := n) (i := i) (i' := ⟨(i : ℕ) + 1, by omega⟩) rfl)
