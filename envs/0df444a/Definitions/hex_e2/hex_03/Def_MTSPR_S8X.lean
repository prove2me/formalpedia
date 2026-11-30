-- Prove2me | Definitions.hex_e2.hex_03.Def_MTSPR_S8X
-- name    : MTSPR_S8X
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:16:55.898125+00:00
-- url     : https://prove2.me/theorems/e2030fe9-c9e3-5298-9cf2-e025ea6f8200
-- title:
--   Section 8 claims 8.2, 8.4, 8.6, 8.7, 8.12 (discrete model)
-- statement:
--   Section 8 claims of Azarmehr–Behnezhad, *Metric TSP in Sublinear Time: Breaking Two Approximation*, in the unified discrete model of Section 8 (module `MTSPR_MATH3`). The module proves:
--
--   1. **Claim 8.2**: the deterministic loss bound $\sum_P R_P\ge w(T^*)-w(C^*)-r\cdot\#\{\text{crossing hanging edges}\}$, and the expected number of crossing hanging edges, at most $3M/\ell+n\delta$.
--   2. **Claim 8.4**: $\mathbb E\big[\sum_{P\text{ regular}}G_P\big]\le nr(36r/\ell+\delta)$.
--   3. **Claim 8.12**: $\mathbb E\big[\sum_{P\text{ contracted}}G_P\big]\le 3nr(6\lambda r/\ell+\delta)$.
--   4. **Claim 8.6**: $R_P-G_P\le m_P$ for every regular cell $P$.
--   5. **Claim 8.7**: the damaged regular cells lose in expectation at most $Q\cdot c_{\mathrm{dam}}\cdot w(B)$, where $c_{\mathrm{dam}}=(36r/\ell+\delta)\ell/(3r-\mu)$. The proof applies Markov's inequality on the guard segments.
--
--   These are the per-cell hanging-weight accounting steps in the proof of Lemma 8.1.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.1-8.2, Claims 8.2, 8.4, 8.6, 8.7, 8.12 (pp.25-31)

import Mathlib
import Definitions.hex_c4.hex_d4.Def_MTSPR_MATH4

/-!
# MTSPR_S8X

Section 8 claims of Azarmehr-Behnezhad in the unified discrete model: Claim 8.2 (deterministic part), Claims 8.4, 8.12, 8.15 (counting), Claim 8.6 and Claim 8.7.
-/

set_option linter.all false

section MTSPR_S8_A_Basic

/-!
# S8, agent A: deterministic structure and Claim 8.2

Proofs (independent of the missing (unproved) lemmas of `Skeleton.lean`) of
`height_le`, `hanging_sum`, `align_SN`, `crossing_has_port`, `claim_8_2_det`, `claim_8_2_prob`,
under the same statements, named `<name>_pf`.
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814 MTSP814.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

/-! ## Generic helpers -/

/-- Triangle inequality for the distance of a weighted tree. -/
lemma wt_dist_triangle {X : Type*} [Fintype X] (T : WeightedTree X) (a b c : X) :
    T.dist a c ≤ T.dist a b + T.dist b c := by
  rw [MTSPAL.WT.dist_eq_sum, MTSPAL.WT.dist_eq_sum, MTSPAL.WT.dist_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hw := T.w_nonneg e (mem_edgeFinset.mp he)
  have key : e ∈ (T.path a c).edges → e ∈ (T.path a b).edges ∨ e ∈ (T.path b c).edges := by
    intro h
    rw [MTSPAL.WT.mem_path_edges] at h ⊢
    rw [MTSPAL.WT.mem_path_edges]
    by_contra h'
    push Not at h'
    exact h (h'.1.trans h'.2)
  split_ifs with h1 h2 h3 h3 <;> first | linarith | (exfalso; rcases key h1 with h | h <;> contradiction)

lemma anc_root_eq : I.T.anc I.T.root = ∅ := by
  ext x
  simp only [mem_anc, Finset.notMem_empty, iff_false, not_and]
  intro hx h
  exact hx (eq_root_of_isAnc_root h)

/-- The path edges of `T` between `u` and the root are the edges `anc u`. -/
lemma mem_hull_of_anc {X : Finset (Fin n)} (hrX : I.T.root ∈ X) {a y : Fin n} (ha : a ∈ X)
    (hy : y ∈ I.T.anc a) : MTSP811.edgeOf I.T y ∈ hull I.E X := by
  have hyr : y ≠ I.T.root := (mem_anc.mp hy).1
  have hE : MTSP811.edgeOf I.T y ∈ I.E := I.hTE ▸ MTSP811.edgeOf_mem hyr
  refine Finset.mem_filter.mpr ⟨hE, a, ha, I.T.root, hrX, ?_⟩
  rw [← I.hTE, MTSP811.pathEdges_eq, anc_root_eq, ← Finset.bot_eq_empty, symmDiff_bot]
  exact Finset.mem_image_of_mem _ hy

/-- A hull edge lies above some point of the set. -/
lemma exists_of_mem_hull {X : Finset (Fin n)} {x : Fin n}
    (hx : MTSP811.edgeOf I.T x ∈ hull I.E X) : ∃ a ∈ X, I.T.IsAnc x a := by
  obtain ⟨-, u, hu, v, hv, he⟩ := Finset.mem_filter.mp hx
  rw [← I.hTE, MTSP811.pathEdges_eq] at he
  obtain ⟨x', hx', hxe⟩ := Finset.mem_image.mp he
  have := MTSP811.edgeOf_injective hxe
  subst this
  rcases Finset.mem_symmDiff.mp hx' with h | h
  · exact ⟨u, hu, (mem_anc.mp h.1).2⟩
  · exact ⟨v, hv, (mem_anc.mp h.1).2⟩

lemma treeDist_wS (Cm : Cmp I Co) (u v : Fin n) :
    treeDist I.E Cm.wS u v = ∑ x ∈ symmDiff (I.T.anc u) (I.T.anc v), Cm.ws x := by
  rw [← I.hTE, MTSP811.treeDist_eq]; rfl

lemma treeDist_wS_comm (Cm : Cmp I Co) (u v : Fin n) :
    treeDist I.E Cm.wS u v = treeDist I.E Cm.wS v u := by
  rw [treeDist_wS, treeDist_wS, symmDiff_comm]

lemma wS_nonneg_E (Cm : Cmp I Co) : ∀ e ∈ I.E, 0 ≤ Cm.wS e := fun e he => (Cm.hS.1 e he).1

/-- `w_{T*} = 0` on `T⟨S ∪ N⟩ \ T⟨S⟩`. -/
lemma wS_zero_of_mem (Cm : Cmp I Co) {e : Sym2 (Fin n)} (he : e ∈ I.E)
    (h1 : e ∈ hull I.E (Co.S ∪ Co.N)) (h2 : e ∉ hull I.E Co.S) : Cm.wS e = 0 := by
  have h := Cm.hS1 e he
  have hw1 : Cm.w1 e = 0 := by
    rw [Cm.h1def]; simp only [Finset.mem_sdiff, h1, h2, not_false_eq_true, and_self, if_true]
  linarith [h.1, h.2]

lemma hull_mono {X Y : Finset (Fin n)} (h : X ⊆ Y) : hull I.E X ⊆ hull I.E Y := by
  intro e he
  obtain ⟨hE, u, hu, v, hv, hp⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hE, u, h hu, v, h hv, hp⟩

lemma root_mem_SN : I.T.root ∈ Co.S ∪ Co.N := Finset.mem_union_left _ Co.hroot

/-! ## 1. Height bound -/

theorem height_le_pf (Cm : Cmp I Co) (v : Fin n) :
    ∑ y ∈ I.T.up (Co.att v) v, Cm.ws y ≤ Co.r := by
  obtain ⟨u, hu, hdu⟩ := Co.hnet v
  have hdom := Cm.hS.2 v u
  rw [treeDist_wS] at hdom
  refine le_trans ?_ (hdom.trans hdu)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro y hy
    have hyH : y ∉ Co.hullV := not_mem_of_mem_up_att (T := I.T) hy
    rw [mem_up] at hy
    refine Finset.mem_symmDiff.mpr (Or.inl ⟨mem_anc.mpr ⟨hy.1, hy.2.1⟩, fun hyu => hyH ?_⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ _⟩,
      mem_hull_of_anc root_mem_SN hu hyu⟩
  · intro y hy _
    exact (ws_bounds Cm y (MTSP811.mem_symmDiff_ne_root hy)).1

/-! ## 2. Hanging weight -/

lemma sum_hullV (Cm : Cmp I Co) :
    ∑ x ∈ Co.hullV, Cm.ws x = ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f := by
  rw [← Cm.hSw]
  have himg : Co.hullV.image (MTSP811.edgeOf I.T) = hull I.E (Co.S ∪ Co.N) := by
    ext e
    simp only [Finset.mem_image, Core.hullV, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact hx
    · intro he
      have heE : e ∈ MTSP811.edges I.T := I.hTE ▸ Finset.filter_subset _ _ he
      obtain ⟨x, hx, rfl⟩ := MTSP811.mem_edges.mp heE
      exact ⟨x, ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, he⟩, rfl⟩
  have h1 : ∑ x ∈ Co.hullV, Cm.ws x = ∑ e ∈ hull I.E (Co.S ∪ Co.N), Cm.wS e := by
    rw [← himg, Finset.sum_image (fun a _ b _ h => MTSP811.edgeOf_injective h)]; rfl
  rw [h1, ← Finset.sum_sdiff (hull_mono (I := I) Finset.subset_union_left)]
  rw [Finset.sum_eq_zero (s := hull I.E (Co.S ∪ Co.N) \ hull I.E Co.S), zero_add]
  intro e he
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
  exact wS_zero_of_mem Cm (Finset.filter_subset _ _ h1) h1 h2

theorem hanging_sum_pf (Cm : Cmp I Co) :
    ∑ x ∈ I.nr.filter Co.Hanging, Cm.ws x = Cm.wTot - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f := by
  rw [← sum_ws Cm, ← sum_hullV Cm, ← Finset.sum_filter_add_sum_filter_not I.nr Co.Hanging]
  have : I.nr.filter (fun x => ¬ Co.Hanging x) = Co.hullV := by
    ext x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩
      by_contra h'
      exact h ⟨Finset.ne_of_mem_erase hx, h'⟩
    · intro hx
      exact ⟨Finset.filter_subset _ _ hx, fun h => h.2 hx⟩
  rw [this]; ring

/-! ## 3. Alignment on `T⟨S ∪ N⟩` -/

/-- Edges (lower endpoints) of `T⟨S⟩`. -/
noncomputable def hullSV (Co : Core I) : Finset (Fin n) :=
  I.nr.filter (fun x => MTSP811.edgeOf I.T x ∈ hull I.E Co.S)

/-- Projection of a vertex onto `T⟨S⟩` (lowest ancestor in `T⟨S⟩`). -/
noncomputable def projS (Co : Core I) (x : Fin n) : Fin n := I.T.att (hullSV Co) x

lemma projS_core (x : Fin n) : Co.CoreVertex (projS Co x) := by
  rcases att_mem (T := I.T) (hullSV Co) x with h | h
  · exact Or.inr ⟨_, (Finset.mem_filter.mp h).2, Sym2.mem_mk_left _ _⟩
  · rw [projS, h]; exact Or.inl Co.hroot

lemma treeDist_projS (Cm : Cmp I Co) {x a : Fin n} (ha : a ∈ Co.S ∪ Co.N) (hxa : I.T.IsAnc x a) :
    treeDist I.E Cm.wS x (projS Co x) = 0 := by
  rw [treeDist_wS]
  show ∑ y ∈ symmDiff (I.T.anc x) (I.T.anc (I.T.att (hullSV Co) x)), Cm.ws y = 0
  rw [MTSP811.symmDiff_anc_eq_up (att_isAnc _ _)]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hyS : y ∉ hullSV Co := not_mem_of_mem_up_att (T := I.T) hy
  rw [mem_up] at hy
  have hya : y ∈ I.T.anc a := mem_anc.mpr ⟨hy.1, isAnc_trans hy.2.1 hxa⟩
  have h1 := mem_hull_of_anc root_mem_SN ha hya
  have h2 : MTSP811.edgeOf I.T y ∉ hull I.E Co.S := fun h =>
    hyS (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ _⟩, h⟩)
  exact wS_zero_of_mem Cm (Finset.filter_subset _ _ h1) h1 h2

lemma SN_anc (x : Fin n) (hx : Co.SNVertex x) : ∃ a ∈ Co.S ∪ Co.N, I.T.IsAnc x a := by
  rcases hx with rfl | hx
  · exact ⟨_, root_mem_SN, isAnc_refl _⟩
  · exact exists_of_mem_hull (Finset.mem_filter.mp hx).2

theorem align_SN_pf (Cm : Cmp I Co) (x y : Fin n) (hx : Co.SNVertex x) (hy : Co.SNVertex y) :
    Cm.Cs.dist (Co.q x) (Co.q y) = treeDist I.E Cm.wS x y := by
  obtain ⟨a, ha, hxa⟩ := SN_anc x hx
  obtain ⟨b, hb, hyb⟩ := SN_anc y hy
  set cx := projS Co x
  set cy := projS Co y
  have hx0 := treeDist_projS Cm ha hxa
  have hy0 := treeDist_projS Cm hb hyb
  have hx0' : treeDist I.E Cm.wS cx x = 0 := by rw [treeDist_wS_comm]; exact hx0
  have hnn := wS_nonneg_E Cm
  have t1 := MTSP813.treeDist_triangle I.E Cm.wS hnn x cx y
  have t2 := MTSP813.treeDist_triangle I.E Cm.wS hnn cx cy y
  have hyy : treeDist I.E Cm.wS cy y = 0 := by rw [treeDist_wS_comm]; exact hy0
  have heq := Cm.heqC cx cy (projS_core x) (projS_core y)
  have d1 := wt_dist_triangle Cm.Cs (Co.q cx) (Co.q x) (Co.q cy)
  have d2 := wt_dist_triangle Cm.Cs (Co.q x) (Co.q y) (Co.q cy)
  have e1 := Cm.hdomC cx x
  have e2 := Cm.hdomC y cy
  have hle := Cm.hdomC x y
  refine le_antisymm hle ?_
  linarith

/-! ## 4. Crossing hanging edges (Claim 8.2) -/

lemma sum_biUnion_le' {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ y ∈ s.biUnion t, 0 ≤ f y) : ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert] at hf ⊢
    rw [Finset.sum_insert ha]
    have hf' : ∀ y ∈ s.biUnion t, 0 ≤ f y := fun y hy => hf y (Finset.mem_union_right _ hy)
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ y ∈ t a ∩ s.biUnion t, f y :=
      Finset.sum_nonneg fun y hy => hf' y (Finset.mem_inter.mp hy).2
    linarith [ih hf']

/-- A walk from a node of cell `A` to a node of a different cell `B` meets a port. -/
lemma walk_port (Δ : CellDec Co) {a b : Fin Co.m} (w : Co.C.G.Walk a b) :
    ∀ A ∈ Δ.cells, ∀ B ∈ Δ.cells, A ≠ B → a ∈ A → b ∈ B → ∃ p ∈ Δ.ports, p ∈ w.support := by
  induction w with
  | nil =>
    intro A hA B hB hAB ha hb
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, B, hB, hAB, ha, hb⟩,
      Walk.start_mem_support _⟩
  | @cons a c b hadj w ih =>
    intro A hA B hB hAB ha hb
    obtain ⟨P, ⟨hP, haP, hcP⟩, -⟩ := Δ.hedge a c hadj
    by_cases hPA : P = A
    · subst hPA
      obtain ⟨p, hp, hpw⟩ := ih P hP B hB hAB hcP hb
      exact ⟨p, hp, by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hpw⟩
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, P, hP, Ne.symm hPA, ha, haP⟩,
        Walk.start_mem_support _⟩

theorem crossing_has_port_pf (Δ : CellDec Co) (u v : Fin n) (h : Δ.cellOf u ≠ Δ.cellOf v) :
    ∃ p ∈ Δ.ports, p ∈ (Co.C.path (Co.q u) (Co.q v)).support :=
  walk_port Δ _ _ (Δ.hcellOf u).1 _ (Δ.hcellOf v).1 h (Δ.hcellOf u).2 (Δ.hcellOf v).2

lemma sum_RP (Cm : Cmp I Co) (Δ : CellDec Co) :
    ∑ P, Δ.RP Cm P = ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc), Cm.ws x := by
  unfold CellDec.RP
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : Co.Hanging x ∧ x ∉ Δ.Zc
  · rw [if_pos hx, Finset.sum_eq_single (Δ.cell x)]
    · rw [if_pos ⟨hx.1, hx.2, rfl⟩]
    · intro P _ hP; rw [if_neg]; rintro ⟨-, -, h⟩; exact hP h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hx]
    refine Finset.sum_eq_zero fun P _ => ?_
    rw [if_neg]; rintro ⟨h1, h2, -⟩; exact hx ⟨h1, h2⟩

theorem claim_8_2_det_pf (Cm : Cmp I Co) (Δ : CellDec Co) :
    Cm.wTot - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f - Co.r * ((I.nr.filter Δ.Crossing).card : ℝ) ≤
      ∑ P, Δ.RP Cm P := by
  rw [sum_RP, ← hanging_sum_pf Cm]
  have hnn : ∀ x ∈ I.nr, 0 ≤ Cm.ws x := fun x hx => (ws_bounds Cm x (Finset.ne_of_mem_erase hx)).1
  have hsplit := Finset.sum_filter_add_sum_filter_not (I.nr.filter Co.Hanging) (fun x => x ∈ Δ.Zc) Cm.ws
  rw [Finset.filter_filter] at hsplit
  have e2 : (I.nr.filter Co.Hanging).filter (fun x => ¬ x ∈ Δ.Zc) =
      I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc) := Finset.filter_filter _ _ _
  rw [e2] at hsplit
  -- the crossing modification removes at most `r` per crossing edge
  have hZ : ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∈ Δ.Zc), Cm.ws x ≤
      Co.r * ((I.nr.filter Δ.Crossing).card : ℝ) := by
    have hsub : I.nr.filter (fun x => Co.Hanging x ∧ x ∈ Δ.Zc) ⊆
        (I.nr.filter Δ.Crossing).biUnion (fun x => I.T.up (Co.att x) x) := by
      intro y hy
      obtain ⟨-, -, hyZ⟩ := Finset.mem_filter.mp hy
      obtain ⟨-, x, hx, hyx⟩ := Finset.mem_filter.mp hyZ
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hx.1.1, Finset.mem_univ _⟩, hx⟩, hyx⟩
    calc _ ≤ ∑ x ∈ (I.nr.filter Δ.Crossing).biUnion (fun x => I.T.up (Co.att x) x), Cm.ws x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ => ?_
          obtain ⟨x, -, hyx⟩ := Finset.mem_biUnion.mp hy
          exact (ws_bounds Cm y (mem_up.mp hyx).1).1
      _ ≤ ∑ x ∈ I.nr.filter Δ.Crossing, ∑ y ∈ I.T.up (Co.att x) x, Cm.ws y :=
          sum_biUnion_le' _ _ _ fun y hy => by
            obtain ⟨x, -, hyx⟩ := Finset.mem_biUnion.mp hy
            exact (ws_bounds Cm y (mem_up.mp hyx).1).1
      _ ≤ ∑ x ∈ I.nr.filter Δ.Crossing, Co.r := Finset.sum_le_sum fun x _ => height_le_pf Cm x
      _ = Co.r * ((I.nr.filter Δ.Crossing).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

theorem claim_8_2_prob_pf {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {ℓ δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec ℓ δ βbuf κ) (hℓ : 0 < ℓ) (hδ : 0 ≤ δ) :
    avg (fun ω => ((I.nr.filter (dec ω).Crossing).card : ℝ)) ≤ 3 * I.M / ℓ + n * δ := by
  set cnt : Ω → Fin n → ℝ := fun ω x =>
    ((((dec ω).ports.filter (fun p => p ∈ (Co.C.path (Co.q x) (Co.q (I.T.par x))).support)).card : ℕ) : ℝ)
  have h1 : ∀ ω, ((I.nr.filter (dec ω).Crossing).card : ℝ) ≤ ∑ x ∈ I.nr, cnt ω x := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hc
    · obtain ⟨p, hp, hps⟩ := crossing_has_port_pf (dec ω) x (I.T.par x) hc.2
      have : 0 < ((dec ω).ports.filter
          (fun p => p ∈ (Co.C.path (Co.q x) (Co.q (I.T.par x))).support)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hps⟩⟩
      simp only [Nat.cast_one, cnt]
      exact_mod_cast this
    · simp only [Nat.cast_zero, cnt]; positivity
  have h2 := avg_mono h1
  rw [avg_sum] at h2
  have h3 : ∀ x ∈ I.nr, avg (cnt · x) ≤ 3 * I.d x (I.T.par x) / ℓ + δ := by
    intro x _
    refine (hPD.pd_path (Co.q x) (Co.q (I.T.par x))).trans ?_
    have := Co.hq x (I.T.par x)
    gcongr
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum] at h4
  have hM := sum_wT_le I
  have hcard : ((I.nr.card : ℕ) : ℝ) ≤ n := by
    have := Finset.card_le_univ I.nr
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h5 : (3 * ∑ x ∈ I.nr, I.d x (I.T.par x)) / ℓ ≤ 3 * I.M / ℓ :=
    div_le_div_of_nonneg_right (by linarith) hℓ.le
  have h6 : (I.nr.card : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right hcard hδ
  linarith

/-! ## 5. `H` is upward closed (`H_up`) -/

lemma hullV_up {x : Fin n} (hx : x ∈ Co.hullV) (hp : I.T.par x ≠ I.T.root) : I.T.par x ∈ Co.hullV := by
  obtain ⟨a, ha, hxa⟩ := exists_of_mem_hull (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩,
    mem_hull_of_anc root_mem_SN ha (mem_anc.mpr ⟨hp, isAnc_trans (isAnc_par x) hxa⟩)⟩

lemma up_att_par {v y : Fin n} (hy : y ∈ I.T.up (Co.att v) v) (hp : I.T.par y ≠ I.T.root) :
    I.T.par y ∈ Co.hullV ∨ I.T.par y ∈ I.T.up (Co.att v) v := by
  obtain ⟨h1, h2, -, h4⟩ := isAnc_of_mem_up (att_isAnc (T := I.T) Co.hullV v) hy
  have h5 : I.T.IsAnc (Co.att v) (I.T.par y) := isAnc_par_of_ne h1 h2.symm
  by_cases he : I.T.par y = Co.att v
  · left
    rcases att_mem (T := I.T) Co.hullV v with h | h
    · rw [he]; exact h
    · exact absurd (he.trans h) hp
  · right
    rw [mem_up]
    exact ⟨hp, isAnc_trans (isAnc_par y) h4, fun h => he (isAnc_antisymm h h5)⟩

lemma self_mem_up_att {v : Fin n} (hv : v ≠ I.T.root) (hvH : v ∉ Co.hullV) :
    v ∈ I.T.up (Co.att v) v := by
  rw [mem_up]
  refine ⟨hv, isAnc_refl v, fun h => ?_⟩
  have he := isAnc_antisymm h (att_isAnc (T := I.T) Co.hullV v)
  rcases att_mem (T := I.T) Co.hullV v with h' | h'
  · exact hvH (he ▸ h')
  · exact hv (he.trans h')

theorem H_up_pf (pr : Par) (Δ : CellDec Co) :
    ∀ x ∈ Δ.H pr, I.T.par x ≠ I.T.root → I.T.par x ∈ Δ.H pr := by
  intro x hx hp
  have hpn : I.T.par x ∈ I.nr := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩
  simp only [CellDec.H, Finset.mem_union] at hx ⊢
  rcases hx with ((h | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (hullV_up h hp)))
  · obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp h
    rcases up_att_par hxv hp with h' | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hpn, v, hv, h'⟩)))
  · obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp h
    have hup : ∀ w, Δ.GuardedCon pr w → x ∈ I.T.up (Co.att w) w →
        I.T.par x ∈ Co.hullV ∨ I.T.par x ∈ Δ.Zg' pr := by
      intro w hw hxw
      rcases up_att_par hxw hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Finset.mem_filter.mpr ⟨hpn, w, hw, Or.inl h'⟩)
    have res : I.T.par x ∈ Co.hullV ∨ I.T.par x ∈ Δ.Zg' pr := by
      rcases hxv with hxv | ⟨hhang, rfl | hpv⟩
      · exact hup v hv hxv
      · exact hup x hv (self_mem_up_att hhang.1 hhang.2)
      · by_cases hvH : v ∈ Co.hullV
        · exact Or.inl (hpv ▸ hvH)
        · right
          rw [hpv] at hpn hp ⊢
          exact Finset.mem_filter.mpr ⟨hpn, v, hv, Or.inl (self_mem_up_att hp hvH)⟩
    rcases res with h' | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inl (Or.inr h')
  · obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp h
    rcases up_att_par hxv hp with h' | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inr (Finset.mem_filter.mpr ⟨hpn, v, hv, h'⟩)

end MTSPS8
end MTSPR_S8_A_Basic

section MTSPR_S8_D_Claims

/-!
# S8, agent D: the probabilistic / counting claims 8.4, 8.12, 8.15

Proofs (independent of the missing (unproved) lemmas of `Skeleton.lean`; they use only `PortDensity`,
`height_le_pf` of `A_Basic`, and `MTSPPM.sum_mP_le_two_mul_MST`) of `claim_8_4`, `claim_8_12`,
`claim_8_15`, under the same statements, named `<name>_pf`.  Claim 8.7 is in `D_Claim87.lean`.
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814 MTSP814.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

/-! ## Helpers -/

/-- A port of a cell is a port of the decomposition. -/
lemma port_mem_ports (Δ : CellDec Co) {P : Δ.Idx} {p : Fin Co.m} (h : Δ.Port P p) : p ∈ Δ.ports := by
  obtain ⟨hp, R, hR, hRP, hpR⟩ := (Δ.port_iff P p).mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.1, P.2, R, hR, Ne.symm hRP, hp, hpR⟩

/-- Number of ports within distance `ρ` of `q v`. -/
noncomputable def ballCnt (Δ : CellDec Co) (ρ : ℝ) (v : Fin n) : ℝ :=
  ((Δ.ports.filter (fun p => Co.C.dist (Co.q v) p ≤ ρ)).card : ℝ)

lemma ballCnt_nonneg (Δ : CellDec Co) (ρ : ℝ) (v : Fin n) : 0 ≤ ballCnt Δ ρ v := Nat.cast_nonneg _

/-- A point within `ρ` of a port of its cell has `ballCnt ≥ 1`. -/
lemma one_le_ballCnt (Δ : CellDec Co) {ρ : ℝ} {v : Fin n} {P : Δ.Idx} {p : Fin Co.m} (hp : Δ.Port P p)
    (hd : Co.C.dist (Co.q v) p ≤ ρ) : 1 ≤ ballCnt Δ ρ v := by
  unfold ballCnt
  have : 0 < (Δ.ports.filter (fun p => Co.C.dist (Co.q v) p ≤ ρ)).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨port_mem_ports Δ hp, hd⟩⟩
  exact_mod_cast this

/-- Expected `ballCnt` (from `pd_ball`). -/
lemma avg_ballCnt {Ω : Type} [Fintype Ω] (dec : Ω → CellDec Co) {ℓ δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec ℓ δ βbuf κ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρℓ : 2 * ρ < ℓ) (v : Fin n) :
    avg (fun ω => ballCnt (dec ω) ρ v) ≤ 6 * ρ / ℓ + δ :=
  hPD.pd_ball (Co.q v) ρ hρ hρℓ

/-- Summing `ballCnt` over all points: `E ≤ n (6ρ/ℓ + δ)`. -/
lemma avg_sum_ballCnt {Ω : Type} [Fintype Ω] (dec : Ω → CellDec Co) {ℓ δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec ℓ δ βbuf κ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρℓ : 2 * ρ < ℓ) (g : Fin n → Fin n) :
    avg (fun ω => ∑ v, ballCnt (dec ω) ρ (g v)) ≤ n * (6 * ρ / ℓ + δ) := by
  rw [avg_sum]
  calc ∑ v, avg (fun ω => ballCnt (dec ω) ρ (g v)) ≤ ∑ _v : Fin n, (6 * ρ / ℓ + δ) :=
        Finset.sum_le_sum fun v _ => avg_ballCnt dec hPD hρ hρℓ (g v)
    _ = n * (6 * ρ / ℓ + δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `#{v : P v} ≤ Σ_v N v` when `P v → 1 ≤ N v` and `N ≥ 0`. -/
lemma card_filter_le_sum {X : Type*} [Fintype X] (Pd : X → Prop) (N : X → ℝ) (hN : ∀ x, 0 ≤ N x)
    (h : ∀ x, Pd x → 1 ≤ N x) : ((Finset.univ.filter Pd).card : ℝ) ≤ ∑ x, N x := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with hx
  · simpa using h x hx
  · simpa using hN x

lemma ws_nonneg_nr (Cm : Cmp I Co) {x : Fin n} (hx : x ∈ I.nr) : 0 ≤ Cm.ws x :=
  (ws_bounds Cm x (Finset.ne_of_mem_erase hx)).1

/-- A hanging edge has `T*`-weight `≤ r`. -/
lemma ws_le_r_of_hanging (Cm : Cmp I Co) {x : Fin n} (hx : Co.Hanging x) : Cm.ws x ≤ Co.r := by
  have hmem := self_mem_up_att (Co := Co) hx.1 hx.2
  refine le_trans ?_ (height_le_pf Cm x)
  exact Finset.single_le_sum (f := Cm.ws) (fun y hy => (ws_bounds Cm y (mem_up.mp hy).1).1) hmem

/-- Covering a set of edges by upward paths of guarded points: total `T*`-weight `≤ r · #guarded`. -/
lemma sum_le_of_cover (Cm : Cmp I Co) (A V : Finset (Fin n))
    (hcov : ∀ x ∈ A, ∃ v ∈ V, x ∈ I.T.up (Co.att v) v) :
    ∑ x ∈ A, Cm.ws x ≤ Co.r * (V.card : ℝ) := by
  have hsub : A ⊆ V.biUnion (fun v => I.T.up (Co.att v) v) := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := hcov x hx
    exact Finset.mem_biUnion.mpr ⟨v, hv, hxv⟩
  have hnn : ∀ y ∈ V.biUnion (fun v => I.T.up (Co.att v) v), 0 ≤ Cm.ws y := by
    intro y hy
    obtain ⟨x, -, hyx⟩ := Finset.mem_biUnion.mp hy
    exact (ws_bounds Cm y (mem_up.mp hyx).1).1
  calc ∑ x ∈ A, Cm.ws x ≤ ∑ x ∈ V.biUnion (fun v => I.T.up (Co.att v) v), Cm.ws x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ => hnn y hy
    _ ≤ ∑ v ∈ V, ∑ y ∈ I.T.up (Co.att v) v, Cm.ws y := sum_biUnion_le' _ _ _ hnn
    _ ≤ ∑ _v ∈ V, Co.r := Finset.sum_le_sum fun v _ => height_le_pf Cm v
    _ = Co.r * (V.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Summing a per-cell filtered sum over all cells. -/
lemma sum_cells_filter (Δ : CellDec Co) (c : Fin n → Prop) (g : Fin n → ℝ) :
    ∑ P : Δ.Idx, ∑ x ∈ I.nr.filter (fun x => c x ∧ Δ.cell x = P), g x = ∑ x ∈ I.nr.filter c, g x := by
  rw [← Finset.sum_fiberwise (I.nr.filter c) Δ.cell g]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.filter_filter]

/-! ## Claim 8.4 -/

section Regular
variable (Cm : Cmp I Co) (pr : Par)

lemma sum_GPreg_le (Δ : CellDec Co) :
    ∑ P ∈ Finset.univ.filter (fun P => ¬ Δ.Contracted pr P), Δ.GPreg pr Cm P ≤
      Co.r * ∑ v, ballCnt Δ (6 * Co.r) v := by
  have hnn : ∀ P, 0 ≤ Δ.GPreg pr Cm P := fun P =>
    Finset.sum_nonneg fun x hx => ws_nonneg_nr Cm (Finset.mem_filter.mp hx).1
  have h1 : ∑ P ∈ Finset.univ.filter (fun P => ¬ Δ.Contracted pr P), Δ.GPreg pr Cm P ≤
      ∑ P, Δ.GPreg pr Cm P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => hnn P
  have h2 : ∑ P, Δ.GPreg pr Cm P =
      ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg pr), Cm.ws x := by
    convert sum_cells_filter Δ (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg pr) Cm.ws using 1
    · refine Finset.sum_congr rfl fun P _ => ?_
      unfold CellDec.GPreg
      congr 1
      ext x; simp only [Finset.mem_filter, and_assoc]
    · congr 1; ext x; simp only [Finset.mem_filter]
  have h3 : ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg pr), Cm.ws x ≤
      Co.r * ((Finset.univ.filter (fun v => Δ.GuardedReg pr v)).card : ℝ) := by
    refine sum_le_of_cover Cm _ _ fun x hx => ?_
    obtain ⟨-, -, -, hZ⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp hZ
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hxv⟩
  have h4 : ((Finset.univ.filter (fun v => Δ.GuardedReg pr v)).card : ℝ) ≤
      ∑ v, ballCnt Δ (6 * Co.r) v :=
    card_filter_le_sum _ _ (ballCnt_nonneg Δ _) fun v hv => by
      obtain ⟨-, p, hp, hd⟩ := hv
      exact one_le_ballCnt Δ hp hd
  have hr := Co.hr.le
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hr

/-- **Claim 8.4**: `E[Σ_{regular} G_P] ≤ n r (36 r/ℓ + δ)`. -/
theorem claim_8_4_pf {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (hok : ParOK Co pr δ) :
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), (dec ω).GPreg pr Cm P) ≤
      n * Co.r * (36 * Co.r / pr.ℓ + δ) := by
  have hr := Co.hr
  have h1 := avg_mono (fun ω => sum_GPreg_le Cm pr (dec ω))
  rw [avg_smul] at h1
  have h2 := avg_sum_ballCnt dec hPD (ρ := 6 * Co.r) (by linarith) (by linarith [hok.h12]) id
  simp only [id] at h2
  have e : 6 * (6 * Co.r) / pr.ℓ = 36 * Co.r / pr.ℓ := by ring
  rw [e] at h2
  calc _ ≤ _ := h1
    _ ≤ Co.r * (n * (36 * Co.r / pr.ℓ + δ)) := mul_le_mul_of_nonneg_left h2 hr.le
    _ = _ := by ring

end Regular

/-! ## Claim 8.12 -/

section Contracted
variable (Cm : Cmp I Co) (pr : Par)

lemma sum_GPcon_le (Δ : CellDec Co) :
    ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.GPcon pr Cm P ≤
      Co.r * ∑ v, ballCnt Δ (pr.lam * Co.r) v + Co.r * ∑ v, ballCnt Δ (pr.lam * Co.r) v +
        Co.r * ∑ v, ballCnt Δ (pr.lam * Co.r) (I.T.par v) := by
  have hr := Co.hr.le
  set Gd := Finset.univ.filter (fun v => Δ.GuardedCon pr v) with hGd
  have hnn : ∀ P, 0 ≤ Δ.GPcon pr Cm P := fun P =>
    Finset.sum_nonneg fun x hx => ws_nonneg_nr Cm (Finset.mem_filter.mp hx).1
  have h1 : ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.GPcon pr Cm P ≤
      ∑ P, Δ.GPcon pr Cm P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => hnn P
  set A := I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg' pr) with hA
  have h2 : ∑ P, Δ.GPcon pr Cm P = ∑ x ∈ A, Cm.ws x := by
    convert sum_cells_filter Δ (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg' pr) Cm.ws using 1
    · refine Finset.sum_congr rfl fun P _ => ?_
      unfold CellDec.GPcon
      congr 1
      ext x; simp only [Finset.mem_filter, and_assoc]
    · congr 1; ext x; simp only [Finset.mem_filter, A]
  -- split `A` into the three kinds of zeroed edges
  set A1 := A.filter (fun x => ∃ v ∈ Gd, x ∈ I.T.up (Co.att v) v)
  set A2 := A.filter (fun x => ¬ ∃ v ∈ Gd, x ∈ I.T.up (Co.att v) v)
  have hsplit : ∑ x ∈ A, Cm.ws x = ∑ x ∈ A1, Cm.ws x + ∑ x ∈ A2, Cm.ws x :=
    (Finset.sum_filter_add_sum_filter_not A _ _).symm
  have hA1 : ∑ x ∈ A1, Cm.ws x ≤ Co.r * (Gd.card : ℝ) :=
    sum_le_of_cover Cm _ _ fun x hx => (Finset.mem_filter.mp hx).2
  have hA2 : ∑ x ∈ A2, Cm.ws x ≤
      ∑ x, ((if x ∈ Gd then Co.r else 0) + (if I.T.par x ∈ Gd then Co.r else 0)) := by
    have hA2nr : A2 ⊆ I.nr := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A2)
      fun x _ _ => by positivity)
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨hxA, hnot⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, hhang, -, hZ⟩ := Finset.mem_filter.mp hxA
    obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp hZ
    have hvG : v ∈ Gd := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hle := ws_le_r_of_hanging Cm hhang
    rcases hxv with hxv | ⟨-, rfl | hpv⟩
    · exact absurd ⟨v, hvG, hxv⟩ hnot
    · rw [if_pos hvG]
      have : 0 ≤ (if I.T.par x ∈ Gd then Co.r else 0) := by positivity
      linarith
    · rw [if_pos (show I.T.par x ∈ Gd from hpv ▸ hvG)]
      have : 0 ≤ (if x ∈ Gd then Co.r else 0) := by positivity
      linarith
  have hcnt : ∀ g : Fin n → Fin n,
      ∑ x, (if g x ∈ Gd then Co.r else 0) ≤ Co.r * ∑ v, ballCnt Δ (pr.lam * Co.r) (g v) := by
    intro g
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · obtain ⟨-, -, p, hp, hd⟩ := Finset.mem_filter.mp hx
      have := one_le_ballCnt Δ hp hd
      nlinarith
    · exact mul_nonneg hr (ballCnt_nonneg _ _ _)
  have hGd : (Gd.card : ℝ) ≤ ∑ v, ballCnt Δ (pr.lam * Co.r) v :=
    card_filter_le_sum _ _ (ballCnt_nonneg Δ _) fun v hv => by
      obtain ⟨-, p, hp, hd⟩ := hv
      exact one_le_ballCnt Δ hp hd
  have hc1 := hcnt id
  have hc2 := hcnt I.T.par
  simp only [id] at hc1
  rw [Finset.sum_add_distrib] at hA2
  have := mul_le_mul_of_nonneg_left hGd hr
  linarith

/-- **Claim 8.12**: `E[Σ_{contracted} G_P] ≤ 3 n r (6λr/ℓ + δ)`. -/
theorem claim_8_12_pf {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (hok : ParOK Co pr δ) :
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).GPcon pr Cm P) ≤
      3 * n * Co.r * (6 * pr.lam * Co.r / pr.ℓ + δ) := by
  have hr := Co.hr
  have hρ : 0 ≤ pr.lam * Co.r := by nlinarith [hok.hlam]
  have hρℓ : 2 * (pr.lam * Co.r) < pr.ℓ := by nlinarith [hok.h2lam]
  have h1 := avg_mono (fun ω => sum_GPcon_le Cm pr (dec ω))
  rw [avg_add, avg_add, avg_smul, avg_smul] at h1
  have h2 := avg_sum_ballCnt dec hPD hρ hρℓ id
  have h3 := avg_sum_ballCnt dec hPD hρ hρℓ I.T.par
  simp only [id] at h2
  have e : 6 * (pr.lam * Co.r) / pr.ℓ = 6 * pr.lam * Co.r / pr.ℓ := by ring
  rw [e] at h2 h3
  have h2' := mul_le_mul_of_nonneg_left h2 hr.le
  have h3' := mul_le_mul_of_nonneg_left h3 hr.le
  nlinarith

end Contracted

/-! ## Claim 8.15 -/

/-- **Claim 8.15**: `Σ_{contracted} w(P) ≤ 2M/Q + βbuf + nℓ/n^a`. -/
theorem claim_8_15_pf (pr : Par) {δ : ℝ} (hok : ParOK Co pr δ) {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (dec : Ω → CellDec Co) {βbuf κ : ℝ} (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (ω : Ω) :
    ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).wP P ≤
      2 * I.M / pr.Q + βbuf + n * pr.ℓ / pr.na := by
  set Δ := dec ω with hΔ
  have hℓ := hok.hℓ
  have hQ := hok.hQ
  have hna := hok.hna
  have hw0 : ∀ P, 0 ≤ Δ.wP P := fun P =>
    Finset.sum_nonneg fun g hg => Co.C.w_nonneg g (mem_edgeFinset.mp (Finset.mem_filter.mp hg).1)
  set B1 := Finset.univ.filter (fun P : Δ.Idx => P.1 ∈ Δ.buffer)
  set B2 := Finset.univ.filter (fun P : Δ.Idx => P.1 ∉ Δ.buffer ∧ pr.na ≤ (Δ.pop P : ℝ))
  set B3 := Finset.univ.filter (fun P : Δ.Idx => P.1 ∉ Δ.buffer ∧ ¬ pr.na ≤ (Δ.pop P : ℝ) ∧
    pr.Q * pr.ℓ < Δ.mPc P)
  have hsplit : ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.wP P ≤
      ∑ P ∈ B1, Δ.wP P + ∑ P ∈ B2, Δ.wP P + ∑ P ∈ B3, Δ.wP P := by
    simp only [B1, B2, B3, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun P _ => ?_
    have := hw0 P
    unfold CellDec.Contracted
    by_cases h1 : P.1 ∈ Δ.buffer
    · simp only [h1, true_or, if_true, not_true, false_and, if_false]; linarith
    · by_cases h2 : pr.na ≤ (Δ.pop P : ℝ)
      · simp only [h1, h2, true_or, or_true, if_true, not_false_eq_true, true_and, if_false,
          not_true, false_and]; linarith
      · simp only [h1, h2, false_or, not_false_eq_true, true_and, if_false]
        split_ifs <;> linarith
  -- buffer cells
  have hb1 : ∑ P ∈ B1, Δ.wP P ≤ βbuf := hPD.buf_len ω
  -- populated interval cells
  have hb2 : ∑ P ∈ B2, Δ.wP P ≤ n * pr.ℓ / pr.na := by
    have hle : ∑ P ∈ B2, Δ.wP P ≤ (B2.card : ℝ) * pr.ℓ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun P hP => hPD.int_len ω P (Finset.mem_filter.mp hP).2.1
    have hpop : ∑ P, (Δ.pop P : ℝ) = n := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset Δ.Idx)) (f := Δ.cell) (fun _ _ => Finset.mem_univ _)
      have h' : ∑ P, Δ.pop P = n := by
        simpa [CellDec.pop, CellDec.VP] using this.symm
      rw [← Nat.cast_sum, h']
    have hcard : (B2.card : ℝ) * pr.na ≤ n := by
      rw [← hpop, ← nsmul_eq_mul, ← Finset.sum_const]
      calc ∑ _P ∈ B2, pr.na ≤ ∑ P ∈ B2, (Δ.pop P : ℝ) :=
            Finset.sum_le_sum fun P hP => (Finset.mem_filter.mp hP).2.2
        _ ≤ ∑ P, (Δ.pop P : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun P _ _ => Nat.cast_nonneg _
    have hc : (B2.card : ℝ) ≤ n / pr.na := (le_div_iff₀ hna).mpr hcard
    calc _ ≤ (B2.card : ℝ) * pr.ℓ := hle
      _ ≤ n / pr.na * pr.ℓ := mul_le_mul_of_nonneg_right hc hℓ.le
      _ = n * pr.ℓ / pr.na := by ring
  -- MSF-heavy interval cells (`Solutions/PM`)
  have hb3 : ∑ P ∈ B3, Δ.wP P ≤ 2 * I.M / pr.Q := by
    have hS : ∀ P ∈ B3, ∃ v, Δ.cell v ≠ P := by
      intro P hP
      obtain ⟨-, hpop, -⟩ := (Finset.mem_filter.mp hP).2
      by_contra hall
      push Not at hall
      have hV : Δ.VP P = Finset.univ := by
        ext v; simp [CellDec.VP, hall v]
      have : (Δ.pop P : ℝ) = n := by
        unfold CellDec.pop; rw [hV, Finset.card_univ, Fintype.card_fin]
      exact hpop (this ▸ hok.hnan)
    have hPM := MTSPPM.sum_mP_le_two_mul_MST I.d Co.C Co.q Δ.nodes Δ.cell Δ.hconn' Δ.hedge' Δ.hcell'
      Co.hq I.hE B3 hS
    have hTW : DoublingMST.treeWeight I.d I.E ≤ I.M := I.treeWeight_le_M
    have hle : ∀ P ∈ B3, Δ.wP P ≤ Δ.mPc P / pr.Q := by
      intro P hP
      obtain ⟨hb, -, hm⟩ := (Finset.mem_filter.mp hP).2
      rw [le_div_iff₀ hQ]
      have := hPD.int_len ω P hb
      nlinarith
    calc ∑ P ∈ B3, Δ.wP P ≤ ∑ P ∈ B3, Δ.mPc P / pr.Q := Finset.sum_le_sum hle
      _ = (∑ P ∈ B3, Δ.mPc P) / pr.Q := (Finset.sum_div _ _ _).symm
      _ ≤ 2 * I.M / pr.Q := by
          apply div_le_div_of_nonneg_right _ hQ.le
          unfold CellDec.mPc
          linarith
  linarith

end MTSPS8

end MTSPR_S8_D_Claims

section MTSPR_S8_E_C86

/-!
# S8, agent E: surviving hanging parts of regular cells, Claim 8.6

* `Surv P`: the surviving hanging edges of `P` (hanging, not zeroed by the crossing or the regular-guard
  modification, lower endpoint in `P`), so that `R_P − G_P = Σ_{Surv P} w_{T*}` (`RP_sub_GP_eq`).
* `SA P v`: the surviving edges of `P` above `v`.
* `claim_8_6_pf`: `R_P − G_P ≤ m_P` for regular cells (same statement as `Skeleton.claim_8_6`).
  Proof (the paper's path-cover argument): for every port-rooted spanning forest `F` of `P`, the
  paths `SA u Δ SA v` (point–point edges) and `SA v` (point–port edges) cover `Surv P` (walk from a
  surviving vertex to its port), and each has `T*`-weight at most the cost of its forest edge
  (`T*` is dominated; unguarded points have depth `≤ r < 6r <` distance to the ports; guarded points
  have no surviving edge above them).
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814 MTSP814.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

namespace CellDec
variable (Δ : CellDec Co) (pr : Par)

/-- Surviving hanging edges of the cell `P` (after the crossing and regular-guard modifications). -/
noncomputable def Surv (P : Δ.Idx) : Finset (Fin n) :=
  I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg pr ∧ Δ.cell x = P)

/-- The surviving edges of `P` above `v`. -/
noncomputable def SA (P : Δ.Idx) (v : Fin n) : Finset (Fin n) := (I.T.anc v).filter (· ∈ Δ.Surv pr P)

end CellDec

/-! ## Generic facts on the hull and the zero sets -/

lemma ws_nonneg' (Cm : Cmp I Co) {y : Fin n} (hy : y ≠ I.T.root) : 0 ≤ Cm.ws y :=
  (ws_bounds Cm y hy).1

lemma hullV_anc {a y : Fin n} (ha : a ∈ Co.hullV ∨ a = I.T.root) (hy : y ∈ I.T.anc a) :
    y ∈ Co.hullV := by
  rw [mem_anc] at hy
  rcases ha with ha | rfl
  · exact mem_of_upClosed (fun _ hx hp => hullV_up hx hp) ha hy.2 hy.1
  · exact absurd (eq_root_of_isAnc_root hy.2) hy.1

lemma anc_att_hullV {v y : Fin n} (hy : y ∈ I.T.anc (Co.att v)) : y ∈ Co.hullV :=
  hullV_anc (att_mem (T := I.T) Co.hullV v) hy

/-- A hanging edge above `v` lies on the path from `v` to its attachment point. -/
lemma mem_up_att_of_hanging {v y : Fin n} (hy : y ∈ I.T.anc v) (hh : y ∉ Co.hullV) :
    y ∈ I.T.up (Co.att v) v := by
  rw [mem_anc] at hy
  rw [mem_up]
  refine ⟨hy.1, hy.2, fun h => hh (anc_att_hullV (mem_anc.mpr ⟨hy.1, h⟩))⟩

/-- Hanging paths to the attachment point are closed upwards among hanging edges. -/
lemma up_att_of_anc {x v y : Fin n} (hv : v ∈ I.T.up (Co.att x) x) (hyv : I.T.IsAnc y v)
    (hy : y ≠ I.T.root) (hyH : y ∉ Co.hullV) : y ∈ I.T.up (Co.att x) x := by
  rw [mem_up] at hv ⊢
  exact ⟨hy, isAnc_trans hyv hv.2.1, fun h => hyH (anc_att_hullV (mem_anc.mpr ⟨hy, h⟩))⟩

lemma hanging_of_anc {y v : Fin n} (hyv : I.T.IsAnc y v) (hy : y ≠ I.T.root) (hyH : y ∉ Co.hullV) :
    v ∉ Co.hullV := fun hv => hyH (mem_of_upClosed (fun _ hx hp => hullV_up hx hp) hv hyv hy)

lemma Zc_up (Δ : CellDec Co) {v y : Fin n} (hv : v ∈ Δ.Zc) (hyv : I.T.IsAnc y v) (hy : y ≠ I.T.root)
    (hyH : y ∉ Co.hullV) : y ∈ Δ.Zc := by
  obtain ⟨-, x, hx, hvx⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, x, hx,
    up_att_of_anc hvx hyv hy hyH⟩

lemma Zg_up (Δ : CellDec Co) (pr : Par) {v y : Fin n} (hv : v ∈ Δ.Zg pr) (hyv : I.T.IsAnc y v)
    (hy : y ≠ I.T.root) (hyH : y ∉ Co.hullV) : y ∈ Δ.Zg pr := by
  obtain ⟨-, x, hx, hvx⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, x, hx,
    up_att_of_anc hvx hyv hy hyH⟩

/-! ## Surviving edges -/

section Surv
variable (Δ : CellDec Co) (pr : Par) (P : Δ.Idx)

lemma mem_Surv {x : Fin n} : x ∈ Δ.Surv pr P ↔
    x ≠ I.T.root ∧ Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg pr ∧ Δ.cell x = P := by
  unfold CellDec.Surv
  rw [Finset.mem_filter, Inst.nr, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true]

lemma mem_SA {v y : Fin n} : y ∈ Δ.SA pr P v ↔ y ∈ I.T.anc v ∧ y ∈ Δ.Surv pr P := by
  unfold CellDec.SA; rw [Finset.mem_filter]

lemma SA_sub_up (v : Fin n) : Δ.SA pr P v ⊆ I.T.up (Co.att v) v := by
  intro y hy
  rw [mem_SA] at hy
  exact mem_up_att_of_hanging hy.1 ((mem_Surv Δ pr P).mp hy.2).2.1.2

lemma SA_sub_anc (v : Fin n) : Δ.SA pr P v ⊆ I.T.anc v := Finset.filter_subset _ _

/-- A guarded point has no surviving edge above it. -/
lemma SA_eq_empty_of_guarded {v : Fin n} (hv : Δ.GuardedReg pr v) : Δ.SA pr P v = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
  have hup := SA_sub_up Δ pr P v hy
  have hS := ((mem_SA Δ pr P).mp hy).2
  rw [mem_Surv] at hS
  exact hS.2.2.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hS.1, Finset.mem_univ _⟩, v, hv, hup⟩)

lemma sum_SA_le_r (Cm : Cmp I Co) (v : Fin n) : ∑ y ∈ Δ.SA pr P v, Cm.ws y ≤ Co.r :=
  le_trans (Finset.sum_le_sum_of_subset_of_nonneg (SA_sub_up Δ pr P v)
    (fun _ hy _ => ws_nonneg' Cm (mem_up.mp hy).1)) (height_le_pf Cm v)

/-- `R_P − G_P` is the weight of the surviving edges. -/
lemma RP_sub_GP_eq (Cm : Cmp I Co) :
    Δ.RP Cm P - Δ.GPreg pr Cm P = ∑ x ∈ Δ.Surv pr P, Cm.ws x := by
  unfold CellDec.RP CellDec.GPreg CellDec.Surv
  rw [← Finset.sum_filter_add_sum_filter_not
    (I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ Δ.cell x = P)) (fun x => x ∈ Δ.Zg pr),
    Finset.filter_filter, Finset.filter_filter]
  have e1 : I.nr.filter (fun x => (Co.Hanging x ∧ x ∉ Δ.Zc ∧ Δ.cell x = P) ∧ x ∈ Δ.Zg pr) =
      I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg pr ∧ Δ.cell x = P) :=
    Finset.filter_congr (fun x _ => by tauto)
  have e2 : I.nr.filter (fun x => (Co.Hanging x ∧ x ∉ Δ.Zc ∧ Δ.cell x = P) ∧ ¬ x ∈ Δ.Zg pr) =
      I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg pr ∧ Δ.cell x = P) :=
    Finset.filter_congr (fun x _ => by tauto)
  rw [e1, e2]; ring

/-- Surviving edges above a point of `P` that does not itself carry a surviving edge: none. -/
lemma SA_eq_empty_of_not_mem {v : Fin n} (hvP : Δ.cell v = P) (hv : v ∉ Δ.Surv pr P) :
    Δ.SA pr P v = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
  rw [mem_SA, mem_anc] at hy
  obtain ⟨⟨hyr, hyv⟩, hyS⟩ := hy
  rw [mem_Surv] at hyS
  have hyH : y ∉ Co.hullV := hyS.2.1.2
  have hvH : v ∉ Co.hullV := hanging_of_anc hyv hyr hyH
  have hvr : v ≠ I.T.root := fun h => hyr (by subst h; exact eq_root_of_isAnc_root hyv)
  apply hv
  rw [mem_Surv]
  refine ⟨hvr, ⟨hvr, hvH⟩, fun hc => hyS.2.2.1 (Zc_up Δ hc hyv hyr hyH),
    fun hg => hyS.2.2.2.1 (Zg_up Δ pr hg hyv hyr hyH), hvP⟩

/-- Cells are constant along a hanging path below a surviving edge (otherwise a crossing edge would
zero it). -/
lemma cellOf_const {y' : Fin n} (hy' : y' ∈ Δ.Surv pr P) :
    ∀ k (w z : Fin n), I.T.par^[k] w = z → I.T.IsAnc y' z → Δ.cellOf z = Δ.cellOf w := by
  rw [mem_Surv] at hy'
  obtain ⟨hr, ⟨-, hH⟩, hZc, -, -⟩ := hy'
  intro k
  induction k with
  | zero => intro w z h _; simp only [Function.iterate_zero, id_eq] at h; rw [h]
  | succ k ih =>
    intro w z h hz
    have h' := isAnc_par_of_succ h
    rw [ih (I.T.par w) z h' hz]
    by_contra hne
    have hyw : I.T.IsAnc y' w := isAnc_trans hz ⟨k + 1, h⟩
    have hwr : w ≠ I.T.root := fun e => hr (by subst e; exact eq_root_of_isAnc_root hyw)
    have hwH : w ∉ Co.hullV := hanging_of_anc hyw hr hH
    have hcross : Δ.Crossing w := ⟨⟨hwr, hwH⟩, fun e => hne e.symm⟩
    apply hZc
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩, w, hcross, ?_⟩
    exact up_att_of_anc (self_mem_up_att hwr hwH) hyw hr hH

/-- Convexity: an edge between two surviving edges (on one root path) survives. -/
lemma Surv_convex {y y' z : Fin n} (hy : y ∈ Δ.Surv pr P) (hy' : y' ∈ Δ.Surv pr P)
    (hzy : I.T.IsAnc z y) (hyz : I.T.IsAnc y' z) : z ∈ Δ.Surv pr P := by
  have hy'' := (mem_Surv Δ pr P).mp hy'
  obtain ⟨hr, ⟨-, hH⟩, hZc, hZg, -⟩ := hy''
  have hzr : z ≠ I.T.root := fun e => hr (by subst e; exact eq_root_of_isAnc_root hyz)
  have hzH : z ∉ Co.hullV := hanging_of_anc hyz hr hH
  rw [mem_Surv]
  refine ⟨hzr, ⟨hzr, hzH⟩, fun hc => hZc (Zc_up Δ hc hyz hr hH),
    fun hg => hZg (Zg_up Δ pr hg hyz hr hH), ?_⟩
  obtain ⟨k, hk⟩ := hzy
  have hc := cellOf_const Δ pr P hy' k y z hk hyz
  have hyP := ((mem_Surv Δ pr P).mp hy).2.2.2.2
  rw [← hyP]
  exact Subtype.ext hc

end Surv

/-! ## Claim 8.6 -/

section C86
variable (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx)

/-- The surviving edges above a vertex of the port-rooted forest (none above a port). -/
noncomputable def pth : Fin n ⊕ Fin Co.m → Finset (Fin n)
  | .inl v => Δ.SA pr P v
  | .inr _ => ∅

/-- The tree path of a forest edge in the contracted surviving forest. -/
noncomputable def Pth : Sym2 (Fin n ⊕ Fin Co.m) → Finset (Fin n) :=
  Sym2.lift ⟨fun α β => symmDiff (pth pr Δ P α) (pth pr Δ P β), fun _ _ => symmDiff_comm _ _⟩

lemma walk_cut {F : SimpleGraph (Fin n ⊕ Fin Co.m)} (y : Fin n) :
    ∀ {α β} (_ : F.Walk α β), y ∈ pth pr Δ P α → y ∉ pth pr Δ P β →
      ∃ α' β', F.Adj α' β' ∧ y ∈ symmDiff (pth pr Δ P α') (pth pr Δ P β') := by
  intro α β w
  induction w with
  | nil => intro h1 h2; exact absurd h1 h2
  | @cons a c b h w ih =>
    intro h1 h2
    by_cases hc : y ∈ pth pr Δ P c
    · exact ih hc h2
    · exact ⟨a, c, h, Finset.mem_symmDiff.mpr (Or.inl ⟨h1, hc⟩)⟩

lemma sum_symmDiff_SA_le (u v : Fin n) :
    ∑ y ∈ symmDiff (Δ.SA pr P u) (Δ.SA pr P v), Cm.ws y ≤ I.d u v := by
  have h1 : ∑ y ∈ symmDiff (Δ.SA pr P u) (Δ.SA pr P v), Cm.ws y ≤
      ∑ y ∈ symmDiff (I.T.anc u) (I.T.anc v), Cm.ws y := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ => ws_nonneg' Cm
      (MTSP811.mem_symmDiff_ne_root hy))
    intro y hy
    simp only [Finset.mem_symmDiff, mem_SA] at hy ⊢
    tauto
  rw [← treeDist_wS] at h1
  exact h1.trans (Cm.hS.2 u v)

theorem surv_le_pfWeight (hP : ¬ Δ.Contracted pr P) {F : SimpleGraph (Fin n ⊕ Fin Co.m)}
    (hF : MTSPPM.IsPortRootedForest Δ.nodes Δ.cell P F) :
    ∑ x ∈ Δ.Surv pr P, Cm.ws x ≤ MTSPPM.pfWeight I.d Co.C Co.q F := by
  obtain ⟨-, hFE, hFR⟩ := hF
  -- cover
  have hcover : Δ.Surv pr P ⊆ F.edgeFinset.biUnion (Pth pr Δ P) := by
    intro y hy
    have hyP : Δ.cell y = P := ((mem_Surv Δ pr P).mp hy).2.2.2.2
    obtain ⟨p, ⟨-, ⟨W⟩⟩, -⟩ := hFR (.inl y) hyP
    have h1 : y ∈ pth pr Δ P (.inl y) :=
      (mem_SA Δ pr P).mpr ⟨mem_anc.mpr ⟨((mem_Surv Δ pr P).mp hy).1, isAnc_refl y⟩, hy⟩
    have h2 : y ∉ pth pr Δ P (.inr p) := Finset.notMem_empty y
    obtain ⟨α, β, hab, hy'⟩ := walk_cut pr Δ P y W h1 h2
    exact Finset.mem_biUnion.mpr ⟨s(α, β), mem_edgeFinset.mpr hab, hy'⟩
  -- nonnegativity on the cover
  have hPth : ∀ e, ∀ y ∈ Pth pr Δ P e, y ≠ I.T.root := by
    intro e
    induction e with
    | _ α β =>
      intro y hy
      have key : ∀ γ, y ∈ pth pr Δ P γ → y ≠ I.T.root := by
        intro γ hγ
        cases γ with
        | inl v => exact (mem_anc.mp (SA_sub_anc Δ pr P v hγ)).1
        | inr p => exact absurd hγ (Finset.notMem_empty y)
      rcases Finset.mem_symmDiff.mp hy with h | h
      · exact key α h.1
      · exact key β h.1
  -- edge bounds
  have hedge : ∀ e ∈ F.edgeFinset, ∑ y ∈ Pth pr Δ P e, Cm.ws y ≤ MTSPPM.pfCost I.d Co.C Co.q e := by
    intro e he
    induction e with
    | _ α β =>
      have hab : F.Adj α β := mem_edgeFinset.mp he
      have hpre := hFE α β hab
      have port_bd : ∀ v p, Δ.cell v = P → MTSPGL.IsPort Δ.nodes P p →
          ∑ y ∈ Δ.SA pr P v, Cm.ws y ≤ Co.C.dist (Co.q v) p := by
        intro v p hv hp
        by_cases h : Co.C.dist (Co.q v) p ≤ 6 * Co.r
        · have hg : Δ.GuardedReg pr v := ⟨by rw [hv]; exact hP, p, by rw [hv]; exact hp, h⟩
          rw [SA_eq_empty_of_guarded Δ pr P hg, Finset.sum_empty]
          exact MTSPPM.dist_nonneg Co.C _ _
        · have := sum_SA_le_r Δ pr P Cm v
          have hr := Co.hr
          push Not at h
          linarith
      cases α with
      | inl u =>
        cases β with
        | inl v =>
          show ∑ y ∈ symmDiff (Δ.SA pr P u) (Δ.SA pr P v), Cm.ws y ≤
            min (I.d u v) (I.d v u)
          refine le_min (sum_symmDiff_SA_le Cm pr Δ P u v) ?_
          rw [symmDiff_comm]
          exact sum_symmDiff_SA_le Cm pr Δ P v u
        | inr p =>
          show ∑ y ∈ symmDiff (Δ.SA pr P u) ∅, Cm.ws y ≤ Co.C.dist (Co.q u) p
          rw [← Finset.bot_eq_empty, symmDiff_bot]
          exact port_bd u p hpre.1 hpre.2
      | inr p =>
        cases β with
        | inl v =>
          show ∑ y ∈ symmDiff ∅ (Δ.SA pr P v), Cm.ws y ≤ Co.C.dist (Co.q v) p
          rw [← Finset.bot_eq_empty, bot_symmDiff]
          exact port_bd v p hpre.1 hpre.2
        | inr p' => exact absurd hpre id
  calc ∑ x ∈ Δ.Surv pr P, Cm.ws x
      ≤ ∑ x ∈ F.edgeFinset.biUnion (Pth pr Δ P), Cm.ws x :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun y hy _ => by
          obtain ⟨e, -, hye⟩ := Finset.mem_biUnion.mp hy
          exact ws_nonneg' Cm (hPth e y hye))
    _ ≤ ∑ e ∈ F.edgeFinset, ∑ y ∈ Pth pr Δ P e, Cm.ws y :=
        sum_biUnion_le' _ _ _ (fun y hy => by
          obtain ⟨e, -, hye⟩ := Finset.mem_biUnion.mp hy
          exact ws_nonneg' Cm (hPth e y hye))
    _ ≤ ∑ e ∈ F.edgeFinset, MTSPPM.pfCost I.d Co.C Co.q e := Finset.sum_le_sum hedge
    _ = MTSPPM.pfWeight I.d Co.C Co.q F := rfl

/-- A cell with a port has a port-rooted spanning forest (the star at the port, made acyclic). -/
lemma exists_prf {p₁ : Fin Co.m} (hp₁ : MTSPGL.IsPort Δ.nodes P p₁) :
    ∃ F, MTSPPM.IsPortRootedForest Δ.nodes Δ.cell P F := by
  set GH : SimpleGraph (Fin n ⊕ Fin Co.m) :=
    fromEdgeSet {e | ∃ v, Δ.cell v = P ∧ e = s(Sum.inl v, Sum.inr p₁)} with hGH
  obtain ⟨F, hFle, hFac, hFr⟩ := GH.exists_isAcyclic_reachable_eq_le
  have hFr' : ∀ x y, F.Reachable x y ↔ GH.Reachable x y := fun x y => by rw [hFr]
  let φ : Fin n ⊕ Fin Co.m → Fin Co.m := fun z => match z with
    | .inl _ => p₁
    | .inr p => p
  have hφadj : ∀ x y, GH.Adj x y → φ x = φ y := by
    intro x y hxy
    rw [hGH, fromEdgeSet_adj] at hxy
    obtain ⟨⟨v, -, he⟩, -⟩ := hxy
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hφreach : ∀ x y, GH.Reachable x y → φ x = φ y := by
    intro x y ⟨W⟩
    induction W with
    | nil => rfl
    | cons h _ ih => exact (hφadj _ _ h).trans ih
  refine ⟨F, hFac, ?_, ?_⟩
  · intro x y hxy
    have hxy' := hFle hxy
    rw [hGH, fromEdgeSet_adj] at hxy'
    obtain ⟨⟨v, hv, he⟩, -⟩ := hxy'
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hv, hp₁⟩
    · exact ⟨hv, hp₁⟩
  · intro z hz
    refine ⟨φ z, ?_, fun p hp => (hφreach _ _ ((hFr' _ _).mp hp.2)).symm⟩
    cases z with
    | inr p => exact ⟨hz, Reachable.refl _⟩
    | inl v =>
      refine ⟨hp₁, (hFr' _ _).mpr (Adj.reachable ?_)⟩
      rw [hGH, fromEdgeSet_adj]
      exact ⟨⟨v, hz, rfl⟩, Sum.inl_ne_inr⟩

/-- **Claim 8.6**: for a regular cell, `R_P − G_P ≤ m_P`. -/
theorem claim_8_6_pf (hP : ¬ Δ.Contracted pr P) :
    Δ.RP Cm P - Δ.GPreg pr Cm P ≤ Δ.mPc P := by
  rw [RP_sub_GP_eq Δ pr P Cm]
  obtain ⟨p₁, -, -, -, hp₁, -⟩ := Δ.interval_of_not_buffer P (fun hb => hP (Or.inl hb))
  obtain ⟨F₀, hF₀⟩ := exists_prf Δ P hp₁
  have : Nonempty {F : SimpleGraph (Fin n ⊕ Fin Co.m) // MTSPPM.IsPortRootedForest Δ.nodes Δ.cell P F} :=
    ⟨⟨F₀, hF₀⟩⟩
  unfold CellDec.mPc MTSPPM.mP
  exact le_ciInf fun F => surv_le_pfWeight Cm pr Δ P hP F.2

end C86

end MTSPS8

end MTSPR_S8_E_C86

section MTSPR_S8_D_Claim87

/-!
# S8, agent D: Claim 8.7 (Markov on guard segments)

`claim_8_7_pf` is proved from the statement of Claim 8.6 (`R_P − G_P ≤ m_P` for regular cells), taken as
the hypothesis `h86` (exactly the statement of `claim_8_6` in `Skeleton.lean`, quantified over all
decompositions); plug in `claim_8_6_pf` once available.  Everything else uses only `PortDensity.pd_ball`.

Proof per decomposition: for a damaged cell `P` with port `p`,
* if every point of `P` is guarded, then `R_P = G_P`;
* otherwise some point `v` of `P` has `d_C(q_v, p) > 6r`; walking from `q_v` to `p` inside `P` shows
  `w_C(guardSeg P p) ≥ 6r − μ`, hence `w_B(guardSeg P p) > 3r − μ`, and `R_P − G_P ≤ m_P ≤ Qℓ`.
So `Σ_{damaged} (R_P − G_P) ≤ Qℓ/(3r − μ) · Σ_f w_B(f) · #(ports within 6r of f)`, and `pd_ball` finishes.
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814 MTSP814.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

/-! ## Guard segments of long cells are long -/

lemma wt_dist_cons {m : ℕ} (C : WeightedTree (Fin m)) {z z' p : Fin m} (h : C.G.Adj z z')
    (W' : C.G.Walk z' p) (hW : (Walk.cons h W').IsPath) :
    C.dist z p = C.w s(z, z') + C.dist z' p := by
  have e1 : C.path z p = Walk.cons h W' :=
    (C.isTree.existsUnique_path z p).unique (MTSPGL.WT.path_isPath C z p) hW
  have e2 : C.path z' p = W' :=
    (C.isTree.existsUnique_path z' p).unique (MTSPGL.WT.path_isPath C z' p) hW.of_cons
  unfold WeightedTree.dist
  rw [e1, e2]
  simp [KServer.walkWeight]

/-- Along a path ending at `p`, the edges within `R` of `p` have total weight `≥ min(d(z,p), R − μ)`. -/
lemma guard_aux {m : ℕ} (C : WeightedTree (Fin m)) (μ R : ℝ) (hmesh : ∀ f ∈ C.G.edgeSet, C.w f ≤ μ)
    (p : Fin m) : ∀ {z : Fin m} (W : C.G.Walk z p), W.IsPath →
    min (C.dist z p) (R - μ) ≤
      (W.edges.map (fun e => if ∀ y ∈ e, C.dist y p ≤ R then C.w e else 0)).sum := by
  intro z W
  induction W with
  | nil =>
    intro _
    simp only [Walk.edges_nil, List.map_nil, List.sum_nil, MTSPGL.WT.dist_self]
    exact min_le_left _ _
  | @cons z z' p h W' ih =>
    intro hW
    have ih' := ih hW.of_cons
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, wt_dist_cons C h W' hW]
    have hmem : s(z, z') ∈ C.G.edgeSet := (SimpleGraph.mem_edgeSet _).mpr h
    have ha0 := C.w_nonneg _ hmem
    have haμ := hmesh _ hmem
    set a := C.w s(z, z')
    set D' := C.dist z' p
    split_ifs with hc
    · rcases le_total D' (R - μ) with h1 | h1
      · rw [min_eq_left h1] at ih'
        linarith [min_le_left (a + D') (R - μ)]
      · rw [min_eq_right h1] at ih'
        linarith [min_le_right (a + D') (R - μ)]
    · have hgt : R < a + D' := by
        push Not at hc
        obtain ⟨y, hy, hyR⟩ := hc
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · rwa [wt_dist_cons C h W' hW] at hyR
        · linarith
      have h1 : R - μ ≤ D' := by linarith
      rw [min_eq_right h1] at ih'
      linarith [min_le_right (a + D') (R - μ)]

/-- If `z, p` are nodes of the cell `P`, the guard segment of `p` has core weight `≥ min(d(z,p), 6r − μ)`. -/
lemma guardSeg_weight_ge (Δ : CellDec Co) (P : Δ.Idx) {z p : Fin Co.m}
    (hz : z ∈ Δ.nodes P) (hp : p ∈ Δ.nodes P) :
    min (Co.C.dist z p) (6 * Co.r - Co.μ) ≤ ∑ f ∈ Δ.guardSeg P p, Co.C.w f := by
  have hW := MTSPGL.WT.path_isPath Co.C z p
  have h1 := guard_aux Co.C Co.μ (6 * Co.r) Co.hmesh p (Co.C.path z p) hW
  rw [← List.sum_toFinset _ hW.isTrail.edges_nodup, ← Finset.sum_filter] at h1
  refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
    have he1' : e ∈ (Co.C.path z p).edges := List.mem_toFinset.mp he1
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ((Co.C.path z p).edges_subset_edgeSet he1'),
      MTSPGL.path_inside Co.C Δ.nodes Δ.hconn' hz hp e he1', he2⟩
  · intro e he _
    exact Co.C.w_nonneg e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)

/-! ## The per-cell bound -/

section C87
variable (Cm : Cmp I Co) (pr : Par)

/-- `w_B(f)`. -/
noncomputable def bW (f : Sym2 (Fin Co.m)) : ℝ := Co.C.w f - Cm.Cs.w f

/-- Number of ports within `6r` of a fixed endpoint of `f`. -/
noncomputable def edgeCnt (Δ : CellDec Co) (f : Sym2 (Fin Co.m)) : ℝ :=
  ((Δ.ports.filter (fun p => Co.C.dist f.out.1 p ≤ 6 * Co.r)).card : ℝ)

lemma bW_nonneg {f : Sym2 (Fin Co.m)} (hf : f ∈ Co.C.G.edgeFinset) : 0 ≤ bW Cm f := by
  have := Cm.hCsle f (mem_edgeFinset.mp hf); unfold bW; linarith

/-- `X_P = Σ_{f ⊆ P} w_B(f) · #(ports near f)`. -/
noncomputable def XP (Δ : CellDec Co) (P : Δ.Idx) : ℝ :=
  ∑ f ∈ Co.C.G.edgeFinset.filter (MTSPGL.Inside Δ.nodes P), bW Cm f * edgeCnt Δ f

lemma XP_nonneg (Δ : CellDec Co) (P : Δ.Idx) : 0 ≤ XP Cm Δ P :=
  Finset.sum_nonneg fun _ hf =>
    mul_nonneg (bW_nonneg Cm (Finset.mem_filter.mp hf).1) (Nat.cast_nonneg _)

lemma mesh_nonneg (Δ : CellDec Co) (P : Δ.Idx) : 0 ≤ Co.μ := by
  obtain ⟨a, b, hab, -, -⟩ := Δ.hcellEdge' P
  have hmem : s(a, b) ∈ Co.C.G.edgeSet := (SimpleGraph.mem_edgeSet _).mpr hab
  exact (Co.C.w_nonneg _ hmem).trans (Co.hmesh _ hmem)

lemma damaged_bound {δ : ℝ} (hok : ParOK Co pr δ) (Δ : CellDec Co) (P : Δ.Idx)
    (h86 : ¬ Δ.Contracted pr P → Δ.RP Cm P - Δ.GPreg pr Cm P ≤ Δ.mPc P) (hD : Δ.Damaged pr Cm P) :
    Δ.RP Cm P - Δ.GPreg pr Cm P ≤ pr.Q * pr.ℓ / (3 * Co.r - Co.μ) * XP Cm Δ P := by
  obtain ⟨hreg, p, hp, hCs⟩ := hD
  have hμ3 : 0 < 3 * Co.r - Co.μ := by linarith [hok.hμ]
  have hc : 0 ≤ pr.Q * pr.ℓ / (3 * Co.r - Co.μ) := by
    have := hok.hQ; have := hok.hℓ; positivity
  by_cases hall : ∀ v, Δ.cell v = P → Δ.GuardedReg pr v
  · -- every point guarded: `R_P = G_P`
    have heq : Δ.RP Cm P = Δ.GPreg pr Cm P := by
      unfold CellDec.RP CellDec.GPreg
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hh, hz, hc⟩
        exact ⟨hx, hh, hz, Finset.mem_filter.mpr ⟨hx, x, hall x hc, self_mem_up_att hh.1 hh.2⟩, hc⟩
      · rintro ⟨hx, hh, hz, -, hc⟩
        exact ⟨hx, hh, hz, hc⟩
    rw [heq, sub_self]
    exact mul_nonneg hc (XP_nonneg Cm Δ P)
  · push Not at hall
    obtain ⟨v, hv, hng⟩ := hall
    have hfar : 6 * Co.r < Co.C.dist (Co.q v) p := by
      by_contra hle
      push Not at hle
      exact hng ⟨hv ▸ hreg, p, hv ▸ hp, hle⟩
    have hz : Co.q v ∈ Δ.nodes P := hv ▸ Δ.hcell' v
    have hpP : p ∈ Δ.nodes P := hp.1
    have hμ0 := mesh_nonneg Δ P
    have hseg := guardSeg_weight_ge Δ P hz hpP
    rw [min_eq_right (by linarith)] at hseg
    have hB : 3 * Co.r - Co.μ ≤ ∑ f ∈ Δ.guardSeg P p, bW Cm f := by
      unfold bW; rw [Finset.sum_sub_distrib]; linarith
    have hBX : ∑ f ∈ Δ.guardSeg P p, bW Cm f ≤ XP Cm Δ P := by
      unfold XP
      calc ∑ f ∈ Δ.guardSeg P p, bW Cm f ≤ ∑ f ∈ Δ.guardSeg P p, bW Cm f * edgeCnt Δ f := by
            refine Finset.sum_le_sum fun f hf => ?_
            obtain ⟨hfE, -, hfd⟩ := Finset.mem_filter.mp hf
            have h1 : 1 ≤ edgeCnt Δ f := by
              unfold edgeCnt
              have : 0 < (Δ.ports.filter (fun p => Co.C.dist f.out.1 p ≤ 6 * Co.r)).card :=
                Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
                  ⟨port_mem_ports Δ hp, hfd _ (Sym2.out_fst_mem f)⟩⟩
              exact_mod_cast this
            have := bW_nonneg Cm hfE
            nlinarith
        _ ≤ _ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun f hf _ =>
              mul_nonneg (bW_nonneg Cm (Finset.mem_filter.mp hf).1) (Nat.cast_nonneg _)
            intro f hf
            obtain ⟨hfE, hfI, -⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_filter.mpr ⟨hfE, hfI⟩
    have hm : Δ.RP Cm P - Δ.GPreg pr Cm P ≤ pr.Q * pr.ℓ := by
      refine (h86 hreg).trans ?_
      by_contra hlt
      push Not at hlt
      exact hreg (Or.inr (Or.inr hlt))
    have hQl : 0 ≤ pr.Q * pr.ℓ := by have := hok.hQ; have := hok.hℓ; positivity
    calc _ ≤ pr.Q * pr.ℓ := hm
      _ = pr.Q * pr.ℓ / (3 * Co.r - Co.μ) * (3 * Co.r - Co.μ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB.trans hBX) hc

/-- **Claim 8.7** (via Markov on guard segments), assuming Claim 8.6:
`E[Σ_{damaged} (R_P − G_P)] ≤ Q · cDam · w(B)`. -/
theorem claim_8_7_pf
    (h86 : ∀ (Δ : CellDec Co) (P : Δ.Idx), ¬ Δ.Contracted pr P → Δ.RP Cm P - Δ.GPreg pr Cm P ≤ Δ.mPc P)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (hok : ParOK Co pr δ) :
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P),
        ((dec ω).RP Cm P - (dec ω).GPreg pr Cm P)) ≤ pr.Q * cDam Co.r pr.ℓ δ Co.μ * Cm.wB := by
  set c := pr.Q * pr.ℓ / (3 * Co.r - Co.μ) with hcdef
  have hμ3 : 0 < 3 * Co.r - Co.μ := by linarith [hok.hμ]
  have hc : 0 ≤ c := by have := hok.hQ; have := hok.hℓ; positivity
  have hr := Co.hr
  -- per decomposition
  have h1 : ∀ ω, ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P),
      ((dec ω).RP Cm P - (dec ω).GPreg pr Cm P) ≤
      c * ∑ f ∈ Co.C.G.edgeFinset, bW Cm f * edgeCnt (dec ω) f := by
    intro ω
    calc _ ≤ ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P), c * XP Cm (dec ω) P :=
          Finset.sum_le_sum fun P hP =>
            damaged_bound Cm pr hok (dec ω) P (h86 (dec ω) P) (Finset.mem_filter.mp hP).2
      _ ≤ ∑ P, c * XP Cm (dec ω) P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
            mul_nonneg hc (XP_nonneg Cm (dec ω) P)
      _ = c * ∑ f ∈ Co.C.G.edgeFinset, bW Cm f * edgeCnt (dec ω) f := by
          rw [← Finset.mul_sum]; unfold XP
          rw [sum_inside (dec ω) (fun f => bW Cm f * edgeCnt (dec ω) f)]
  have h2 := avg_mono h1
  rw [avg_smul, avg_sum] at h2
  have h3 : ∀ f ∈ Co.C.G.edgeFinset, avg (fun ω => bW Cm f * edgeCnt (dec ω) f) ≤
      bW Cm f * (36 * Co.r / pr.ℓ + δ) := by
    intro f hf
    rw [avg_smul]
    refine mul_le_mul_of_nonneg_left ?_ (bW_nonneg Cm hf)
    have := hPD.pd_ball f.out.1 (6 * Co.r) (by linarith) (by linarith [hok.h12])
    have e : 6 * (6 * Co.r) / pr.ℓ = 36 * Co.r / pr.ℓ := by ring
    rw [e] at this
    exact this
  have h4 := Finset.sum_le_sum h3
  rw [← Finset.sum_mul] at h4
  have hwB : ∑ f ∈ Co.C.G.edgeFinset, bW Cm f = Cm.wB := by
    unfold bW Cmp.wB; rw [Finset.sum_sub_distrib]
  rw [hwB] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 hc
  have e : c * (Cm.wB * (36 * Co.r / pr.ℓ + δ)) = pr.Q * cDam Co.r pr.ℓ δ Co.μ * Cm.wB := by
    rw [hcdef]; unfold cDam; ring
  linarith

end C87

end MTSPS8

end MTSPR_S8_D_Claim87


