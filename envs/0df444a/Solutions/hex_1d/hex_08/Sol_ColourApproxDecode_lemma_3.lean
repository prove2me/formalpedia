-- Prove2me | solution 1 for ColourApproxDecode.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:06:15.462997+00:00
-- url     : https://prove2.me/submissions/9713cf41-c320-4f38-ab07-d4d0d981824c

import Mathlib
import Definitions.hex_ba.hex_12.Def_ColourApproxDecode_DynamicProgram
import Theorems.hex_b0.hex_ee.Thm_ColourApproxDecode_lemma_5
import Theorems.hex_39.hex_9f.Thm_ColourApproxDecode_lemma_6
import Theorems.hex_5a.hex_3c.Thm_ColourApproxDecode_lemma_7

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ColourApproxDecode

namespace CAD3

open Classical in
lemma pickMin_mem {C : Finset (Finset Tri)} {F : Finset Tri} (h : pickMin C = some F) : F ∈ C := by
  unfold pickMin at h
  split_ifs at h with hne
  · cases h
    exact (Classical.choose_spec (C.exists_min_image Finset.card hne)).1

open Classical in
lemma pickMin_le {C : Finset (Finset Tri)} {G : Finset Tri} (hG : G ∈ C) :
    ∃ F, pickMin C = some F ∧ F.card ≤ G.card := by
  have hne : C.Nonempty := ⟨G, hG⟩
  refine ⟨Classical.choose (C.exists_min_image Finset.card hne), ?_, ?_⟩
  · unfold pickMin
    rw [dif_pos hne]
  · exact (Classical.choose_spec (C.exists_min_image Finset.card hne)).2 G hG

lemma mem_syndrome_iff (X : Finset Tri) (p : Node) :
    p ∈ syndrome X ↔ (X.filter (fun t => p ∈ verts t)).card % 2 = 1 := by
  unfold syndrome incidence
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hpos : 0 < (X.filter (fun t => p ∈ verts t)).card := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at ht
    exact Finset.mem_biUnion.mpr ⟨t, ht.1, ht.2⟩

lemma syndrome_congr (X Y : Finset Tri) (p : Node)
    (h : ∀ t, p ∈ verts t → (t ∈ X ↔ t ∈ Y)) : (p ∈ syndrome X ↔ p ∈ syndrome Y) := by
  rw [mem_syndrome_iff, mem_syndrome_iff]
  have : X.filter (fun t => p ∈ verts t) = Y.filter (fun t => p ∈ verts t) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(h t h2).mp h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(h t h2).mpr h1, h2⟩
  rw [this]

lemma mem_starTris_of_mem_verts {p : Node} {t : Tri} (h : p ∈ verts t) : t ∈ starTris p := by
  obtain ⟨c, u, v⟩ := t
  simp only [verts, QECDecodingHardness.AllThree.triangleVertices] at h
  cases c
  · simp only [Bool.false_eq_true, if_false, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [starTris]
  · simp only [if_true, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [starTris]

lemma mem_verts_of_mem_starTris {p : Node} {t : Tri} (h : t ∈ starTris p) : p ∈ verts t := by
  simp only [starTris, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [verts, QECDecodingHardness.AllThree.triangleVertices]

lemma mem_trisMeeting {R : Finset Node} {t : Tri} :
    t ∈ trisMeeting R ↔ ∃ p ∈ R, p ∈ verts t := by
  unfold trisMeeting
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, ht⟩
    exact ⟨p, hp, mem_verts_of_mem_starTris ht⟩
  · rintro ⟨p, hp, ht⟩
    exact ⟨p, hp, mem_starTris_of_mem_verts ht⟩

lemma ediv_eq_of_bounds (x d a : ℤ) (hd : 0 < d) (h1 : a * d ≤ x) (h2 : x < (a + 1) * d) :
    x / d = a := by
  have : x = (x - a * d) + d * a := by ring
  rw [this, Int.add_mul_ediv_left _ _ hd.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith)]
  ring

lemma bounds_of_ediv (x d a : ℤ) (hd : 0 < d) (h : x / d = a) : a * d ≤ x ∧ x < (a + 1) * d := by
  subst h
  exact ⟨Int.ediv_mul_le x hd.ne', Int.lt_ediv_add_one_mul_self x hd⟩

lemma ediv_ediv' (x : ℤ) (A B : ℕ) :
    x / (2 ^ A : ℤ) / (2 ^ B : ℤ) = x / (2 ^ (A + B) : ℤ) := by
  rw [Int.ediv_ediv_of_nonneg (by positivity), pow_add]

end CAD3

namespace CAD3

variable (ℓ : ℕ) (o : ℤ × ℤ)

lemma mem_rN {n : ℕ} {a b : ℤ} {p : Node} :
    p ∈ rhombusNodes ℓ o n a b ↔
      (o.1 + a * 2 ^ (ℓ + 1 - n) ≤ p.1 ∧ p.1 < o.1 + (a + 1) * 2 ^ (ℓ + 1 - n)) ∧
      (o.2 + b * 2 ^ (ℓ + 1 - n) ≤ p.2 ∧ p.2 < o.2 + (b + 1) * 2 ^ (ℓ + 1 - n)) := by
  simp only [rhombusNodes, Finset.mem_product, Finset.mem_Ico]

lemma rN_sub_R0 {n : ℕ} (hn : n ≤ ℓ) {a b : ℤ} (ha : 0 ≤ a ∧ a < 2 ^ n)
    (hb : 0 ≤ b ∧ b < 2 ^ n) {p : Node} (hp : p ∈ rhombusNodes ℓ o n a b) : InR0 ℓ o p := by
  rw [mem_rN] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have hs : (2 : ℤ) ^ (ℓ + 1 - n) * 2 ^ n = 2 * 2 ^ ℓ := by
    rw [← pow_add, show ℓ + 1 - n + n = ℓ + 1 by omega, pow_succ]; ring
  have hspos : (0 : ℤ) < 2 ^ (ℓ + 1 - n) := by positivity
  have ha1 : (a + 1) * 2 ^ (ℓ + 1 - n) ≤ 2 ^ n * 2 ^ (ℓ + 1 - n) :=
    mul_le_mul_of_nonneg_right (by linarith [ha.2]) hspos.le
  have hb1 : (b + 1) * 2 ^ (ℓ + 1 - n) ≤ 2 ^ n * 2 ^ (ℓ + 1 - n) :=
    mul_le_mul_of_nonneg_right (by linarith [hb.2]) hspos.le
  have ha0 : 0 ≤ a * 2 ^ (ℓ + 1 - n) := mul_nonneg ha.1 hspos.le
  have hb0 : 0 ≤ b * 2 ^ (ℓ + 1 - n) := mul_nonneg hb.1 hspos.le
  refine ⟨by linarith, by nlinarith, by linarith, by nlinarith⟩

lemma idx_of_mem {n : ℕ} {a b : ℤ} {p : Node} (hp : p ∈ rhombusNodes ℓ o n a b) :
    rhombusIdx ℓ o n p = (a, b) := by
  rw [mem_rN] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  simp only [rhombusIdx, Prod.mk.injEq]
  exact ⟨ediv_eq_of_bounds _ _ _ (by positivity) (by linarith) (by linarith),
    ediv_eq_of_bounds _ _ _ (by positivity) (by linarith) (by linarith)⟩

lemma mem_of_idx {n : ℕ} {a b : ℤ} {p : Node} (hp : rhombusIdx ℓ o n p = (a, b)) :
    p ∈ rhombusNodes ℓ o n a b := by
  simp only [rhombusIdx, Prod.mk.injEq] at hp
  obtain ⟨h1, h2⟩ := bounds_of_ediv _ _ _ (by positivity) hp.1
  obtain ⟨h3, h4⟩ := bounds_of_ediv _ _ _ (by positivity) hp.2
  rw [mem_rN]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma side_succ {n : ℕ} (hn : n + 1 ≤ ℓ + 1) :
    (2 : ℤ) ^ (ℓ + 1 - n) = 2 * 2 ^ (ℓ + 1 - (n + 1)) := by
  rw [show ℓ + 1 - n = (ℓ + 1 - (n + 1)) + 1 by omega, pow_succ]; ring

lemma child_sub {n : ℕ} (hn : n + 1 ≤ ℓ + 1) {a b : ℤ} (xy : Fin 2 × Fin 2) {p : Node}
    (hp : p ∈ rhombusNodes ℓ o (n + 1) (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ))) :
    p ∈ rhombusNodes ℓ o n a b := by
  rw [mem_rN] at hp ⊢
  rw [side_succ ℓ hn]
  set s := (2 : ℤ) ^ (ℓ + 1 - (n + 1)) with hs
  have hspos : 0 < s := by positivity
  have hx0 : (0 : ℤ) ≤ ((xy.1 : ℕ) : ℤ) := by positivity
  have hx1 : ((xy.1 : ℕ) : ℤ) ≤ 1 := by have := xy.1.isLt; omega
  have hy0 : (0 : ℤ) ≤ ((xy.2 : ℕ) : ℤ) := by positivity
  have hy1 : ((xy.2 : ℕ) : ℤ) ≤ 1 := by have := xy.2.isLt; omega
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

lemma child_cover {n : ℕ} (hn : n + 1 ≤ ℓ + 1) {a b : ℤ} {p : Node}
    (hp : p ∈ rhombusNodes ℓ o n a b) :
    ∃ xy : Fin 2 × Fin 2,
      p ∈ rhombusNodes ℓ o (n + 1) (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ)) := by
  rw [mem_rN, side_succ ℓ hn] at hp
  set s := (2 : ℤ) ^ (ℓ + 1 - (n + 1)) with hs
  have hspos : 0 < s := by positivity
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  refine ⟨(if p.1 < o.1 + a * (2 * s) + s then 0 else 1,
    if p.2 < o.2 + b * (2 * s) + s then 0 else 1), ?_⟩
  rw [mem_rN, ← hs]
  split_ifs with hx hy hy
  · simp only [Fin.val_zero, Nat.cast_zero, add_zero]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · simp only [Fin.val_one, Nat.cast_one]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

lemma child_disj {n : ℕ} (hn : n + 1 ≤ ℓ + 1) {a b : ℤ} {p : Node} (xy xy' : Fin 2 × Fin 2)
    (hp : p ∈ rhombusNodes ℓ o (n + 1) (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ)))
    (hp' : p ∈ rhombusNodes ℓ o (n + 1) (2 * a + ((xy'.1 : ℕ) : ℤ)) (2 * b + ((xy'.2 : ℕ) : ℤ))) :
    xy = xy' := by
  have h1 := idx_of_mem ℓ o hp
  have h2 := idx_of_mem ℓ o hp'
  rw [h1] at h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨x, y⟩ := xy
  obtain ⟨x', y'⟩ := xy'
  simp only at h2
  have hx : (x : ℕ) = (x' : ℕ) := by omega
  have hy : (y : ℕ) = (y' : ℕ) := by omega
  rw [Prod.mk.injEq]
  exact ⟨Fin.ext hx, Fin.ext hy⟩

lemma nest {n n' : ℕ} (hn' : n' ≤ n) (hn : n ≤ ℓ + 1) {p q : Node}
    (h : rhombusIdx ℓ o n p = rhombusIdx ℓ o n q) : rhombusIdx ℓ o n' p = rhombusIdx ℓ o n' q := by
  have hnest : ∀ x : ℤ, x / (2 : ℤ) ^ (ℓ + 1 - n') =
      x / (2 : ℤ) ^ (ℓ + 1 - n) / (2 : ℤ) ^ (n - n') := by
    intro x
    rw [ediv_ediv', show ℓ + 1 - n + (n - n') = ℓ + 1 - n' by omega]
  simp only [rhombusIdx, Prod.mk.injEq] at h ⊢
  rw [hnest, hnest (p.2 - o.2), hnest (q.1 - o.1), hnest (q.2 - o.2), h.1, h.2]
  exact ⟨rfl, rfl⟩

/-- A face with all its nodes in one depth-`n` rhombus is not a boundary error at depth `≤ n`. -/
lemma not_bd_of_allIn {n n' : ℕ} (hn' : n' ≤ n) (hn : n ≤ ℓ + 1) {a b : ℤ} {t : Tri}
    (h : ∀ q ∈ verts t, q ∈ rhombusNodes ℓ o n a b) : ¬ IsBoundaryAtDepth ℓ o n' t := by
  rintro ⟨p, hp, q, hq, _, _, hne⟩
  apply hne
  apply nest ℓ o hn' hn
  rw [idx_of_mem ℓ o (h p hp), idx_of_mem ℓ o (h q hq)]

lemma bd_mono {n n' : ℕ} (hnn' : n ≤ n') (hn' : n' ≤ ℓ + 1) {t : Tri}
    (h : IsBoundaryAtDepth ℓ o n t) : IsBoundaryAtDepth ℓ o n' t := by
  obtain ⟨p, hp, q, hq, hpR, hqR, hne⟩ := h
  exact ⟨p, hp, q, hq, hpR, hqR, fun h' => hne (nest ℓ o hnn' hn' h')⟩

lemma tile_bounds (hℓ : 1 ≤ ℓ) {q : Node} (hq : InR0 ℓ o q) :
    (0 ≤ (q.1 - o.1) / 4 ∧ (q.1 - o.1) / 4 < 2 ^ (ℓ - 1)) ∧
      (0 ≤ (q.2 - o.2) / 4 ∧ (q.2 - o.2) / 4 < 2 ^ (ℓ - 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hL : (2 : ℤ) * 2 ^ ℓ = 4 * 2 ^ (ℓ - 1) := by
    rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  refine ⟨⟨Int.ediv_nonneg (by linarith) (by norm_num), ?_⟩,
    ⟨Int.ediv_nonneg (by linarith) (by norm_num), ?_⟩⟩
  · rw [Int.ediv_lt_iff_lt_mul (by norm_num)]; linarith
  · rw [Int.ediv_lt_iff_lt_mul (by norm_num)]; linarith

/-- Portal tiles are inherited by deeper rhombuses (Lemma 5). -/
lemma inPortal_mono (hℓ : 1 ≤ ℓ) (M : ℕ) (hM : IsPow2 M) {n n' : ℕ} (hnn' : n ≤ n')
    (hn' : n' + 1 ≤ ℓ) {q : Node} (h : InPortalTile ℓ o M n q) : InPortalTile ℓ o M n' q := by
  obtain ⟨hR0, hP⟩ := h
  refine ⟨hR0, ?_⟩
  have hb := tile_bounds ℓ o hℓ hR0
  exact ColourApproxDecode.lemma_5 ℓ M hM n n' hnn' hn' _ _ hb.1 hb.2 hP

end CAD3

namespace CAD3

variable (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ)

/-- Portal-respecting at every level. -/
def PR (t : Tri) : Prop := ∀ i : ℕ, i + 2 ≤ ℓ → ¬ IsForbidden ℓ o M i t

lemma allIn_of_iP {n : ℕ} (hn : n ≤ ℓ) {a b : ℤ} (ha : 0 ≤ a ∧ a < 2 ^ n)
    (hb : 0 ≤ b ∧ b < 2 ^ n) {t : Tri} (ht : t ∈ interiorPortal ℓ o M n a b) :
    ∀ q ∈ verts t, q ∈ rhombusNodes ℓ o n a b := by
  classical
  unfold interiorPortal at ht
  rw [Finset.mem_filter, mem_trisMeeting] at ht
  obtain ⟨⟨p, hpR, hpt⟩, hin, _, hnb⟩ := ht
  intro q hq
  have hpR0 := rN_sub_R0 ℓ o hn ha hb hpR
  have hqR0 := hin q hq
  have hidx : rhombusIdx ℓ o n q = (a, b) := by
    by_contra hne
    exact hnb ⟨p, hpt, q, hq, hpR0, hqR0, by rw [idx_of_mem ℓ o hpR]; exact Ne.symm hne⟩
  exact mem_of_idx ℓ o hidx

lemma insideR0_of_iP {n : ℕ} {a b : ℤ} {t : Tri} (ht : t ∈ interiorPortal ℓ o M n a b) :
    InsideR0 ℓ o t := by
  classical
  unfold interiorPortal at ht
  rw [Finset.mem_filter] at ht
  exact ht.2.1

lemma PR_of_iP (hℓ : 1 ≤ ℓ) (hM : IsPow2 M) {n : ℕ} (hn : n + 2 ≤ ℓ) {a b : ℤ}
    (ha : 0 ≤ a ∧ a < 2 ^ n) (hb : 0 ≤ b ∧ b < 2 ^ n) {t : Tri}
    (ht : t ∈ interiorPortal ℓ o M n a b) : PR ℓ o M t := by
  classical
  have hall := allIn_of_iP ℓ o M (by omega) ha hb ht
  unfold interiorPortal at ht
  rw [Finset.mem_filter] at ht
  obtain ⟨_, _, ⟨_, hport⟩, _⟩ := ht
  intro i hi ⟨hbd, hnot⟩
  rcases Nat.lt_or_ge i n with h | h
  · exact not_bd_of_allIn ℓ o (n' := i + 1) (by omega) (by omega) hall hbd
  · apply hnot
    intro q hq hqR
    exact inPortal_mono ℓ o hℓ M hM (n := n + 1) (by omega) (by omega) (hport q hq hqR)

lemma PR_of_allIn_tile {a b : ℤ} {t : Tri}
    (h : ∀ q ∈ verts t, q ∈ rhombusNodes ℓ o (ℓ - 1) a b) : PR ℓ o M t := by
  intro i hi ⟨hbd, _⟩
  exact not_bd_of_allIn ℓ o (n' := i + 1) (by omega) (by omega) h hbd

lemma pB_child_of_iP {n : ℕ} {a b : ℤ} {t : Tri} (ht : t ∈ interiorPortal ℓ o M n a b)
    {a' b' : ℤ} {p : Node} (hpt : p ∈ verts t) (hp : p ∈ rhombusNodes ℓ o (n + 1) a' b') :
    t ∈ portalBoundary ℓ o M (n + 1) a' b' := by
  classical
  unfold interiorPortal at ht
  rw [Finset.mem_filter] at ht
  obtain ⟨_, hin, hpe, _⟩ := ht
  unfold portalBoundary
  rw [if_neg (by omega), Finset.mem_filter, mem_trisMeeting]
  refine ⟨⟨p, hp, hpt⟩, hin, ?_⟩
  simpa using hpe

lemma pB_child_of_pB (hℓ : 1 ≤ ℓ) (hM : IsPow2 M) {n : ℕ} (hn : n + 2 ≤ ℓ) {a b : ℤ} {t : Tri}
    (ht : t ∈ portalBoundary ℓ o M n a b) {a' b' : ℤ} {p : Node} (hpt : p ∈ verts t)
    (hp : p ∈ rhombusNodes ℓ o (n + 1) a' b') :
    t ∈ portalBoundary ℓ o M (n + 1) a' b' := by
  classical
  unfold portalBoundary at ht
  split_ifs at ht with hn0
  · simp at ht
  · rw [Finset.mem_filter] at ht
    obtain ⟨_, hin, hbd, hport⟩ := ht
    unfold portalBoundary
    rw [if_neg (by omega), Finset.mem_filter, mem_trisMeeting]
    refine ⟨⟨p, hp, hpt⟩, hin, ?_, ?_⟩
    · have hbd' : IsBoundaryAtDepth ℓ o n t := by
        have := hbd
        unfold IsBoundaryErr at this
        rwa [Nat.sub_add_cancel (by omega)] at this
      show IsBoundaryAtDepth ℓ o (n + 1 - 1 + 1) t
      rw [show n + 1 - 1 + 1 = n + 1 by omega]
      exact bd_mono ℓ o (by omega) (by omega) hbd'
    · intro q hq hqR
      have h1 := hport q hq hqR
      rw [Nat.sub_add_cancel (by omega)] at h1
      rw [show n + 1 - 1 + 1 = n + 1 by omega]
      exact inPortal_mono ℓ o hℓ M hM (by omega) (by omega) h1

end CAD3

namespace CAD3

variable (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ)

/-- A face lying in the depth-`n` rhombus at `(a, b)`, inside `R₀`, portal respecting. -/
def Good (n : ℕ) (a b : ℤ) (f : Tri) : Prop :=
  (∀ q ∈ verts f, q ∈ rhombusNodes ℓ o n a b) ∧ InsideR0 ℓ o f ∧ PR ℓ o M f

lemma child_valid {k : ℕ} (hk : k + 1 ≤ ℓ - 1) {a : ℤ} (ha : 0 ≤ a ∧ a < 2 ^ (ℓ - 1 - (k + 1)))
    (x : Fin 2) : 0 ≤ 2 * a + ((x : ℕ) : ℤ) ∧ 2 * a + ((x : ℕ) : ℤ) < 2 ^ (ℓ - 1 - k) := by
  have h2 : (2 : ℤ) ^ (ℓ - 1 - k) = 2 * 2 ^ (ℓ - 1 - (k + 1)) := by
    rw [show ℓ - 1 - k = (ℓ - 1 - (k + 1)) + 1 by omega, pow_succ]; ring
  have hx0 : (0 : ℤ) ≤ ((x : ℕ) : ℤ) := by positivity
  have hx1 : ((x : ℕ) : ℤ) ≤ 1 := by have := x.isLt; omega
  constructor
  · linarith [ha.1]
  · rw [h2]; linarith [ha.2]

open Classical in
lemma sound (hℓ : 1 ≤ ℓ) (hM : IsPow2 M) (S : Finset Node) :
    ∀ k : ℕ, k ≤ ℓ - 1 → ∀ a b : ℤ, (0 ≤ a ∧ a < 2 ^ (ℓ - 1 - k)) →
      (0 ≤ b ∧ b < 2 ^ (ℓ - 1 - k)) → ∀ B F : Finset Tri,
      B ⊆ portalBoundary ℓ o M (ℓ - 1 - k) a b → dpSolveAux ℓ o M S k a b B = some F →
      (∀ f ∈ F, Good ℓ o M (ℓ - 1 - k) a b f) ∧
      (∀ p ∈ rhombusNodes ℓ o (ℓ - 1 - k) a b, (p ∈ syndrome (B ∪ F) ↔ p ∈ S)) := by
  intro k
  induction k with
  | zero =>
    intro _ a b ha hb B F hB hF
    rw [dpSolveAux] at hF
    have hmem := pickMin_mem hF
    rw [Finset.mem_filter, Finset.mem_powerset] at hmem
    obtain ⟨hsub, hexp⟩ := hmem
    simp only [Nat.sub_zero] at ha hb ⊢
    refine ⟨fun f hf => ?_, hexp⟩
    have hf' := hsub hf
    unfold tileInterior at hf'
    rw [Finset.mem_filter] at hf'
    have hall := hf'.2
    exact ⟨hall, fun q hq => rN_sub_R0 ℓ o (by omega) ha hb (hall q hq),
      PR_of_allIn_tile ℓ o M hall⟩
  | succ k ih =>
    intro hk a b ha hb B F hB hF
    set n := ℓ - 2 - k with hndef
    have hn1 : ℓ - 1 - (k + 1) = n := by omega
    have hn2 : ℓ - 1 - k = n + 1 := by omega
    rw [hn1] at ha hb hB ⊢
    rw [dpSolveAux] at hF
    have hmem := pickMin_mem hF
    rw [Finset.mem_image] at hmem
    obtain ⟨C, hC, hFC⟩ := hmem
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    obtain ⟨hCsub, hsome⟩ := hC
    -- the children's outputs
    have hchild : ∀ xy : Fin 2 × Fin 2, ∃ Fc,
        dpSolveAux ℓ o M S k (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ))
          ((B ∪ C) ∩ portalBoundary ℓ o M (ℓ - 1 - k) (2 * a + ((xy.1 : ℕ) : ℤ))
            (2 * b + ((xy.2 : ℕ) : ℤ))) = some Fc := by
      intro xy
      exact Option.isSome_iff_exists.mp (hsome xy)
    choose Fc hFc using hchild
    have hIH : ∀ xy : Fin 2 × Fin 2,
        (∀ f ∈ Fc xy, Good ℓ o M (n + 1) (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ)) f) ∧
        (∀ p ∈ rhombusNodes ℓ o (n + 1) (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ)),
          (p ∈ syndrome (((B ∪ C) ∩ portalBoundary ℓ o M (n + 1) (2 * a + ((xy.1 : ℕ) : ℤ))
            (2 * b + ((xy.2 : ℕ) : ℤ))) ∪ Fc xy) ↔ p ∈ S)) := by
      intro xy
      have := ih (by omega) _ _ (child_valid ℓ hk (by rw [hn1]; exact ha) xy.1)
        (child_valid ℓ hk (by rw [hn1]; exact hb) xy.2) _ (Fc xy)
        Finset.inter_subset_right (hFc xy)
      rw [hn2] at this
      exact this
    have hFeq : F = C ∪ (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion Fc := by
      rw [← hFC]
      congr 1
      refine Finset.biUnion_congr rfl (fun xy _ => ?_)
      rw [hFc xy, Option.getD_some]
    have hnℓ : n + 2 ≤ ℓ := by omega
    refine ⟨fun f hf => ?_, fun p hp => ?_⟩
    · rw [hFeq, Finset.mem_union, Finset.mem_biUnion] at hf
      rcases hf with hf | ⟨xy, _, hf⟩
      · have hfi' : f ∈ interiorPortal ℓ o M n a b := hCsub hf
        exact ⟨allIn_of_iP ℓ o M (by omega) ha hb hfi', insideR0_of_iP ℓ o M hfi',
          PR_of_iP ℓ o M hℓ hM hnℓ ha hb hfi'⟩
      · obtain ⟨h1, h2, h3⟩ := (hIH xy).1 f hf
        exact ⟨fun q hq => child_sub ℓ o (by omega) xy (h1 q hq), h2, h3⟩
    · obtain ⟨xy0, hp0⟩ := child_cover ℓ o (by omega) hp
      rw [← (hIH xy0).2 p hp0]
      apply syndrome_congr
      intro t hpt
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (htB | htF)
        · left
          exact ⟨Or.inl htB, pB_child_of_pB ℓ o M hℓ hM hnℓ (hB htB) hpt hp0⟩
        · rw [hFeq, Finset.mem_union, Finset.mem_biUnion] at htF
          rcases htF with htC | ⟨xy, _, htc⟩
          · have hfi' : t ∈ interiorPortal ℓ o M n a b := hCsub htC
            left
            exact ⟨Or.inr htC, pB_child_of_iP ℓ o M hfi' hpt hp0⟩
          · have hgood := (hIH xy).1 t htc
            have hxy : xy = xy0 := child_disj ℓ o (by omega) xy xy0 (hgood.1 p hpt) hp0
            subst hxy
            right
            exact htc
      · rintro (⟨htBC, _⟩ | htc)
        · rcases htBC with htB | htC
          · left; exact htB
          · right
            rw [hFeq, Finset.mem_union]
            left; exact htC
        · right
          rw [hFeq, Finset.mem_union, Finset.mem_biUnion]
          right
          exact ⟨xy0, Finset.mem_univ _, htc⟩

end CAD3

namespace CAD3

variable (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ)

lemma node_mem_verts (g : Tri) : ((g.2.1 + 1, g.2.2) : Node) ∈ verts g := by
  obtain ⟨c, u, v⟩ := g
  cases c <;> simp [verts, QECDecodingHardness.AllThree.triangleVertices]

open Classical in
lemma complete (hℓ : 1 ≤ ℓ) (hM : IsPow2 M) (S : Finset Node) :
    ∀ k : ℕ, k ≤ ℓ - 1 → ∀ a b : ℤ, (0 ≤ a ∧ a < 2 ^ (ℓ - 1 - k)) →
      (0 ≤ b ∧ b < 2 ^ (ℓ - 1 - k)) → ∀ B G : Finset Tri,
      B ⊆ portalBoundary ℓ o M (ℓ - 1 - k) a b →
      (∀ g ∈ G, Good ℓ o M (ℓ - 1 - k) a b g) →
      (∀ p ∈ rhombusNodes ℓ o (ℓ - 1 - k) a b, (p ∈ syndrome (B ∪ G) ↔ p ∈ S)) →
      ∃ F, dpSolveAux ℓ o M S k a b B = some F ∧ F.card ≤ G.card := by
  intro k
  induction k with
  | zero =>
    intro _ a b ha hb B G hB hG hsyn
    simp only [Nat.sub_zero] at ha hb hB hG hsyn
    rw [dpSolveAux]
    apply pickMin_le
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun g hg => ?_, hsyn⟩
    unfold tileInterior
    rw [Finset.mem_filter, mem_trisMeeting]
    exact ⟨⟨_, (hG g hg).1 _ (node_mem_verts g), node_mem_verts g⟩, (hG g hg).1⟩
  | succ k ih =>
    intro hk a b ha hb B G hB hG hsyn
    set n := ℓ - 2 - k with hndef
    have hn1 : ℓ - 1 - (k + 1) = n := by omega
    have hn2 : ℓ - 1 - k = n + 1 := by omega
    have hnℓ : n + 2 ≤ ℓ := by omega
    rw [hn1] at ha hb hB hG hsyn
    set C : Finset Tri := G.filter (fun g => IsBoundaryAtDepth ℓ o (n + 1) g) with hCdef
    set Gc : Fin 2 × Fin 2 → Finset Tri := fun xy => G.filter (fun g => ∀ q ∈ verts g,
      q ∈ rhombusNodes ℓ o (n + 1) (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ)))
      with hGcdef
    -- (i) the crossing faces are interior portal errors
    have hCiP : C ⊆ interiorPortal ℓ o M n a b := by
      intro g hg
      rw [hCdef, Finset.mem_filter] at hg
      obtain ⟨hgG, hbd⟩ := hg
      obtain ⟨hall, hin, hpr⟩ := hG g hgG
      unfold interiorPortal
      rw [Finset.mem_filter, mem_trisMeeting]
      refine ⟨⟨_, hall _ (node_mem_verts g), node_mem_verts g⟩, hin, ⟨hbd, ?_⟩,
        not_bd_of_allIn ℓ o (n' := n) le_rfl (by omega) hall⟩
      by_contra hnot
      exact hpr n hnℓ ⟨hbd, hnot⟩
    -- (ii) the other faces lie in one child
    have hdich : ∀ g ∈ G, ¬ IsBoundaryAtDepth ℓ o (n + 1) g → ∃ xy, g ∈ Gc xy := by
      intro g hgG hnb
      obtain ⟨hall, hin, _⟩ := hG g hgG
      obtain ⟨xy0, hp0⟩ := child_cover ℓ o (by omega) (hall _ (node_mem_verts g))
      refine ⟨xy0, ?_⟩
      rw [hGcdef, Finset.mem_filter]
      refine ⟨hgG, fun q hq => ?_⟩
      apply mem_of_idx ℓ o
      rw [← idx_of_mem ℓ o hp0]
      by_contra hne
      exact hnb ⟨q, hq, _, node_mem_verts g, hin q hq, hin _ (node_mem_verts g), hne⟩
    -- (iii) the children
    have hchild : ∀ xy : Fin 2 × Fin 2, ∃ Fc,
        dpSolveAux ℓ o M S k (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ))
          ((B ∪ C) ∩ portalBoundary ℓ o M (ℓ - 1 - k) (2 * a + ((xy.1 : ℕ) : ℤ))
            (2 * b + ((xy.2 : ℕ) : ℤ))) = some Fc ∧ Fc.card ≤ (Gc xy).card := by
      intro xy
      apply ih (by omega) _ _ (child_valid ℓ hk (by rw [hn1]; exact ha) xy.1)
        (child_valid ℓ hk (by rw [hn1]; exact hb) xy.2) _ _ Finset.inter_subset_right
      · intro g hg
        rw [hGcdef, Finset.mem_filter] at hg
        obtain ⟨hgG, hgall⟩ := hg
        obtain ⟨_, hin, hpr⟩ := hG g hgG
        rw [hn2]
        exact ⟨hgall, hin, hpr⟩
      · intro p hp
        rw [hn2] at hp ⊢
        rw [← hsyn p (child_sub ℓ o (by omega) xy hp)]
        apply syndrome_congr
        intro t hpt
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨htBC, _⟩ | htc)
          · rcases htBC with htB | htC
            · left; exact htB
            · right
              rw [hCdef, Finset.mem_filter] at htC
              exact htC.1
          · right
            rw [hGcdef, Finset.mem_filter] at htc
            exact htc.1
        · rintro (htB | htG)
          · left
            exact ⟨Or.inl htB, pB_child_of_pB ℓ o M hℓ hM hnℓ (hB htB) hpt hp⟩
          · by_cases hbd : IsBoundaryAtDepth ℓ o (n + 1) t
            · have htC : t ∈ C := by rw [hCdef, Finset.mem_filter]; exact ⟨htG, hbd⟩
              left
              exact ⟨Or.inr htC, pB_child_of_iP ℓ o M (hCiP htC) hpt hp⟩
            · obtain ⟨xy', hxy'⟩ := hdich t htG hbd
              have hall' := hxy'
              rw [hGcdef, Finset.mem_filter] at hall'
              have hxy : xy' = xy := child_disj ℓ o (by omega) xy' xy (hall'.2 p hpt) hp
              subst hxy
              right
              exact hxy'
    choose Fc hFc using hchild
    -- (iv)-(v) the candidate
    rw [dpSolveAux]
    have hcand : C ∪ (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion Fc ∈
        Finset.image (fun C' => C' ∪ (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion (fun xy =>
          (dpSolveAux ℓ o M S k (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ))
            ((B ∪ C') ∩ portalBoundary ℓ o M (ℓ - 1 - k) (2 * a + ((xy.1 : ℕ) : ℤ))
              (2 * b + ((xy.2 : ℕ) : ℤ)))).getD ∅))
          ((interiorPortal ℓ o M (ℓ - 2 - k) a b).powerset.filter (fun C' =>
            ∀ xy : Fin 2 × Fin 2,
              (dpSolveAux ℓ o M S k (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ))
                ((B ∪ C') ∩ portalBoundary ℓ o M (ℓ - 1 - k) (2 * a + ((xy.1 : ℕ) : ℤ))
                  (2 * b + ((xy.2 : ℕ) : ℤ)))).isSome)) := by
      rw [Finset.mem_image]
      refine ⟨C, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨hCiP, fun xy => ?_⟩
        rw [(hFc xy).1]
        rfl
      · congr 1
        refine Finset.biUnion_congr rfl (fun xy _ => ?_)
        rw [(hFc xy).1, Option.getD_some]
    obtain ⟨F, hF, hFcard⟩ := pickMin_le hcand
    refine ⟨F, hF, hFcard.trans ?_⟩
    -- (vi) cardinality
    have hdisjC : ∀ xy, Disjoint C (Gc xy) := by
      intro xy
      rw [Finset.disjoint_left]
      intro g hgC hgc
      rw [hCdef, Finset.mem_filter] at hgC
      rw [hGcdef, Finset.mem_filter] at hgc
      exact not_bd_of_allIn ℓ o (n' := n + 1) le_rfl (by omega) hgc.2 hgC.2
    have hpair : (↑(Finset.univ : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)).PairwiseDisjoint Gc := by
      intro xy _ xy' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg hg'
      rw [hGcdef, Finset.mem_filter] at hg hg'
      exact hne (child_disj ℓ o (by omega) xy xy' (hg.2 _ (node_mem_verts g))
        (hg'.2 _ (node_mem_verts g)))
    have hsubG : C ∪ (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion Gc ⊆ G := by
      intro g hg
      rw [Finset.mem_union, Finset.mem_biUnion] at hg
      rcases hg with hg | ⟨xy, _, hg⟩
      · rw [hCdef, Finset.mem_filter] at hg; exact hg.1
      · rw [hGcdef, Finset.mem_filter] at hg; exact hg.1
    calc (C ∪ (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion Fc).card
        ≤ C.card + ((Finset.univ : Finset (Fin 2 × Fin 2)).biUnion Fc).card :=
          Finset.card_union_le _ _
      _ ≤ C.card + ∑ xy, (Fc xy).card := by
          apply Nat.add_le_add_left
          exact Finset.card_biUnion_le
      _ ≤ C.card + ∑ xy, (Gc xy).card := by
          apply Nat.add_le_add_left
          exact Finset.sum_le_sum (fun xy _ => (hFc xy).2)
      _ = (C ∪ (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion Gc).card := by
          rw [Finset.card_union_of_disjoint, Finset.card_biUnion hpair]
          rw [Finset.disjoint_biUnion_right]
          exact fun xy _ => hdisjC xy
      _ ≤ G.card := Finset.card_le_card hsubG

end CAD3

namespace CAD3

variable (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ)

open Classical in
lemma tileInterior_card (hℓ : 1 ≤ ℓ) (a b : ℤ) : (tileInterior ℓ o a b).card ≤ 18 := by
  have hs : (2 : ℤ) ^ (ℓ + 1 - (ℓ - 1)) = 4 := by
    rw [show ℓ + 1 - (ℓ - 1) = 2 by omega]; norm_num
  set x0 := o.1 + a * 4 with hx0
  set y0 := o.2 + b * 4 with hy0
  have hsub : tileInterior ℓ o a b ⊆ ((Finset.univ : Finset Bool) ×ˢ
      (Finset.Ico x0 (x0 + 3) ×ˢ Finset.Ico y0 (y0 + 3))).image
        (fun cuv => ((cuv.1, (cuv.2.1, cuv.2.2)) : Tri)) := by
    intro t ht
    unfold tileInterior at ht
    rw [Finset.mem_filter] at ht
    have hall := ht.2
    obtain ⟨c, u, v⟩ := t
    rw [Finset.mem_image]
    refine ⟨(c, (u, v)), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Ico, true_and]
    cases c
    · have h1 := hall (u, v) (by simp [verts, QECDecodingHardness.AllThree.triangleVertices])
      have h2 := hall (u + 1, v) (by simp [verts, QECDecodingHardness.AllThree.triangleVertices])
      have h3 := hall (u, v + 1) (by simp [verts, QECDecodingHardness.AllThree.triangleVertices])
      rw [mem_rN, hs] at h1 h2 h3
      simp only at h1 h2 h3
      refine ⟨⟨by linarith [h1.1.1], by linarith [h2.1.2]⟩, by linarith [h1.2.1],
        by linarith [h3.2.2]⟩
    · have h1 := hall (u + 1, v) (by simp [verts, QECDecodingHardness.AllThree.triangleVertices])
      have h2 := hall (u, v + 1) (by simp [verts, QECDecodingHardness.AllThree.triangleVertices])
      have h3 := hall (u + 1, v + 1)
        (by simp [verts, QECDecodingHardness.AllThree.triangleVertices])
      rw [mem_rN, hs] at h1 h2 h3
      simp only at h1 h2 h3
      refine ⟨⟨by linarith [h2.1.1], by linarith [h3.1.2]⟩, by linarith [h1.2.1],
        by linarith [h3.2.2]⟩
  calc (tileInterior ℓ o a b).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = 18 := by
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
        Int.card_Ico, Int.card_Ico]
      simp only [add_sub_cancel_left]
      rfl

open Classical in
lemma pB_card (hℓ : 1 ≤ ℓ) (hM : IsPow2 M) {n : ℕ} (hn : n + 1 ≤ ℓ) {a b : ℤ}
    (ha : 0 ≤ a ∧ a < 2 ^ n) (hb : 0 ≤ b ∧ b < 2 ^ n) :
    (portalBoundary ℓ o M n a b).card ≤ 36 * (M + 1) := by
  unfold portalBoundary
  split_ifs with hn0
  · simp
  · obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    have h6 := ColourApproxDecode.lemma_6 ℓ hℓ o M hM i (by omega) a b ha hb
    refine le_trans (Finset.card_le_card ?_) h6
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩
    have := ht.2.2
    simpa using this

open Classical in
lemma iP_card (hM : IsPow2 M) {n : ℕ} (hn : n + 2 ≤ ℓ) {a b : ℤ}
    (ha : 0 ≤ a ∧ a < 2 ^ n) (hb : 0 ≤ b ∧ b < 2 ^ n) :
    (interiorPortal ℓ o M n a b).card ≤ 36 * (M + 1) := by
  have h7 := ColourApproxDecode.lemma_7 ℓ o M hM n hn a b ha hb
  refine le_trans (Finset.card_le_card ?_) h7
  intro t ht
  unfold interiorPortal at ht
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, ht.2.2.1, ht.2.2.2⟩

lemma count_aux (hℓ : 1 ≤ ℓ) (hM : IsPow2 M) :
    ∀ k : ℕ, k ≤ ℓ - 1 → ∀ a b : ℤ, (0 ≤ a ∧ a < 2 ^ (ℓ - 1 - k)) →
      (0 ≤ b ∧ b < 2 ^ (ℓ - 1 - k)) →
      3 * dpCountAux ℓ o M k a b + 2 ^ (72 * (M + 1)) ≤ 4 ^ (k + 1) * 2 ^ (72 * (M + 1)) := by
  have hX : 2 ^ (36 * (M + 1)) * 2 ^ (36 * (M + 1)) = 2 ^ (72 * (M + 1)) := by
    rw [← pow_add]; congr 1; ring
  intro k
  induction k with
  | zero =>
    intro _ a b ha hb
    rw [dpCountAux]
    have h1 := pB_card ℓ o M hℓ hM (n := ℓ - 1) (by omega) (by simpa using ha) (by simpa using hb)
    have h2 := tileInterior_card ℓ o hℓ a b
    have h3 : 2 ^ (portalBoundary ℓ o M (ℓ - 1) a b).card * 2 ^ (tileInterior ℓ o a b).card ≤
        2 ^ (72 * (M + 1)) := by
      rw [← hX]
      apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_right (by norm_num) h1
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  | succ k ih =>
    intro hk a b ha hb
    rw [dpCountAux]
    have hn1 : ℓ - 1 - (k + 1) = ℓ - 2 - k := by omega
    rw [hn1] at ha hb
    have h1 := pB_card ℓ o M hℓ hM (n := ℓ - 2 - k) (by omega) ha hb
    have h2 := iP_card ℓ o M hM (n := ℓ - 2 - k) (by omega) ha hb
    have h3 : 2 ^ (portalBoundary ℓ o M (ℓ - 2 - k) a b).card *
        2 ^ (interiorPortal ℓ o M (ℓ - 2 - k) a b).card ≤ 2 ^ (72 * (M + 1)) := by
      rw [← hX]
      apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_right (by norm_num) h1
      · exact Nat.pow_le_pow_right (by norm_num) h2
    have hch : ∀ xy : Fin 2 × Fin 2,
        3 * dpCountAux ℓ o M k (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ)) +
          2 ^ (72 * (M + 1)) ≤ 4 ^ (k + 1) * 2 ^ (72 * (M + 1)) := by
      intro xy
      exact ih (by omega) _ _ (child_valid ℓ hk (by rw [hn1]; exact ha) xy.1)
        (child_valid ℓ hk (by rw [hn1]; exact hb) xy.2)
    have hsum : 3 * ∑ xy : Fin 2 × Fin 2,
        dpCountAux ℓ o M k (2 * a + ((xy.1 : ℕ) : ℤ)) (2 * b + ((xy.2 : ℕ) : ℤ)) +
          4 * 2 ^ (72 * (M + 1)) ≤ 4 * (4 ^ (k + 1) * 2 ^ (72 * (M + 1))) := by
      rw [Finset.mul_sum]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2 × Fin 2))) (fun xy _ => hch xy)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ] at this
      simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at this
      linarith
    have h4 : 4 ^ (k + 1 + 1) = 4 * 4 ^ (k + 1) := by ring
    rw [h4]
    nlinarith

end CAD3

open CAD3 in
theorem solution (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) (M : ℕ) (hM : IsPow2 M) :
    (∀ S : Finset Node,
      (∀ E : Finset Tri, IsPortalFeasible ℓ o M S E →
        ∃ Estar : Finset Tri, dpSolve ℓ o M S = some Estar ∧
          IsPortalFeasible ℓ o M S Estar ∧ Estar.card ≤ E.card) ∧
      (∀ Estar : Finset Tri, dpSolve ℓ o M S = some Estar → IsPortalFeasible ℓ o M S Estar)) ∧
    dpCount ℓ o M ≤ (2 ^ ℓ) ^ 2 * 2 ^ (72 * (M + 1)) := by
  classical
  have hk0 : ℓ - 1 - (ℓ - 1) = 0 := by omega
  have hR0 : ∀ p : Node, InR0 ℓ o p ↔ p ∈ rhombusNodes ℓ o 0 0 0 := by
    intro p
    rw [mem_rN]
    simp only [zero_mul, add_zero, zero_add, one_mul, Nat.sub_zero, InR0]
    rw [show (2 : ℤ) ^ (ℓ + 1) = 2 * 2 ^ ℓ by rw [pow_succ]; ring]
    tauto
  have hpB0 : portalBoundary ℓ o M 0 0 0 = ∅ := by
    unfold portalBoundary
    simp
  have hv0 : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < 2 ^ (ℓ - 1 - (ℓ - 1)) := by
    rw [hk0]; norm_num
  -- feasibility of an output
  have hfeas : ∀ S : Finset Node, (∀ p ∈ S, InR0 ℓ o p) → ∀ F : Finset Tri,
      dpSolveAux ℓ o M S (ℓ - 1) 0 0 ∅ = some F → IsPortalFeasible ℓ o M S F := by
    intro S hS F hF
    have hsd := sound ℓ o M hℓ hM S (ℓ - 1) le_rfl 0 0 hv0 hv0 ∅ F
      (by rw [hk0, hpB0]) hF
    rw [hk0] at hsd
    obtain ⟨hgood, hsyn⟩ := hsd
    refine ⟨fun t ht => (hgood t ht).2.1, fun t ht => (hgood t ht).2.2, ?_⟩
    ext p
    by_cases hp : InR0 ℓ o p
    · have := hsyn p ((hR0 p).mp hp)
      rwa [Finset.empty_union] at this
    · constructor
      · intro h
        exfalso
        unfold syndrome at h
        rw [Finset.mem_filter, Finset.mem_biUnion] at h
        obtain ⟨⟨t, ht, hpt⟩, _⟩ := h
        exact hp ((hgood t ht).2.1 p hpt)
      · intro h
        exact absurd (hS p h) hp
  refine ⟨fun S => ⟨fun E hE => ?_, fun Estar hE => ?_⟩, ?_⟩
  · obtain ⟨hin, hpr, hsynE⟩ := hE
    have hS : ∀ p ∈ S, InR0 ℓ o p := by
      intro p hp
      rw [← hsynE] at hp
      unfold syndrome at hp
      rw [Finset.mem_filter, Finset.mem_biUnion] at hp
      obtain ⟨⟨t, ht, hpt⟩, _⟩ := hp
      exact hin t ht p hpt
    obtain ⟨F, hF, hcard⟩ := complete ℓ o M hℓ hM S (ℓ - 1) le_rfl 0 0 hv0 hv0 ∅ E
      (by rw [hk0, hpB0])
      (by
        intro g hg
        rw [hk0]
        exact ⟨fun q hq => (hR0 q).mp (hin g hg q hq), hin g hg, hpr g hg⟩)
      (by
        intro p _
        rw [Finset.empty_union, hsynE])
    refine ⟨F, ?_, hfeas S hS F hF, hcard⟩
    unfold dpSolve
    rw [if_pos hS]
    exact hF
  · unfold dpSolve at hE
    split_ifs at hE with hS
    exact hfeas S hS Estar hE
  · have := count_aux ℓ o M hℓ hM (ℓ - 1) le_rfl 0 0 hv0 hv0
    rw [show ℓ - 1 + 1 = ℓ by omega] at this
    have h4 : (4 : ℕ) ^ ℓ = (2 ^ ℓ) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4] at this
    show dpCountAux ℓ o M (ℓ - 1) 0 0 ≤ (2 ^ ℓ) ^ 2 * 2 ^ (72 * (M + 1))
    have h3 : dpCountAux ℓ o M (ℓ - 1) 0 0 ≤ 3 * dpCountAux ℓ o M (ℓ - 1) 0 0 :=
      Nat.le_mul_of_pos_left _ (by norm_num)
    exact le_trans h3 (le_trans (Nat.le_add_right _ _) this)
