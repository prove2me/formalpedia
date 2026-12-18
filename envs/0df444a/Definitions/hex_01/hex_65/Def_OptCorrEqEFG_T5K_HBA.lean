-- Prove2me | Definitions.hex_01.hex_65.Def_OptCorrEqEFG_T5K_HBA
-- name    : OptCorrEqEFG_T5K_HBA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:24:00.616482+00:00
-- url     : https://prove2.me/theorems/01651b78-e8d0-5868-97c7-08c8b3310c2d
-- title:
--   Theorem 5 proof library: gadget owners
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains the owners of the reduction's gadgets: every gadget's value and auxiliary players are distinct across the whole construction, wire by wire.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_c2.hex_c1.Def_OptCorrEqEFG_T5K_HIF
section PK_Sol5_HB_Gen
set_option autoImplicit false
namespace OptCorrEqEFG.T5H
namespace HB
open FixpReciprocal
def owners (gs : List Gadget) : List ℕ := gs.flatMap fun g => [g.v, g.w]
theorem sum_flatMap' {α : Type} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem sum_unique {α : Type} (l : List α) (f : α → ℝ) (key : α → List ℕ)
    (hnd : (l.flatMap key).Nodup) (a : α) (ha : a ∈ l) (p : ℕ) (hp : p ∈ key a)
    (hz : ∀ b ∈ l, p ∉ key b → f b = 0) : (l.map f).sum = f a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨_, hl, hdis⟩ := hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hpb : p ∈ key b
    · have hal : ∀ c ∈ l, p ∉ key c := by
        intro c hc hpc
        exact hdis p hpb p (List.mem_flatMap.mpr ⟨c, hc, hpc⟩) rfl
      have h0 : (l.map f).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact hz c (List.mem_cons_of_mem _ hc) (hal c hc)
      have hab : a = b := by
        rcases List.mem_cons.mp ha with h | h
        · exact h
        · exact absurd hp (hal a h)
      rw [h0, hab, add_zero]
    · have hfb : f b = 0 := hz b (List.mem_cons_self) hpb
      have hal : a ∈ l := by
        rcases List.mem_cons.mp ha with h | h
        · subst h; exact absurd hp hpb
        · exact h
      rw [hfb, zero_add]
      exact ih hl hal (fun c hc hpc => hz c (List.mem_cons_of_mem _ hc) hpc)
theorem nodup_flatMap_range (n : ℕ) (f : ℕ → List ℕ) (h1 : ∀ i < n, (f i).Nodup)
    (h2 : ∀ i j, i < j → j < n → ∀ x ∈ f i, ∀ y ∈ f j, x ≠ y) :
    ((List.range n).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => h1 i (List.mem_range.mp hi), ?_⟩
  have := (@List.pairwise_lt_range n)
  have hmem : ∀ i ∈ List.range n, i < n := fun i hi => List.mem_range.mp hi
  refine List.Pairwise.imp_of_mem ?_ this
  intro a b ha hb hab
  intro x hxa hxb
  exact h2 a b hab (hmem b hb) x hxa x hxb rfl
def GOK (N : ℕ) (g : Gadget) : Prop :=
  g.v < N ∧ g.w < N ∧ g.v ≠ g.w ∧
  (∀ m ∈ g.A, (g.w :: m.2).Nodup ∧ (∀ o ∈ m.2, o < N) ∧ m.2.length ≤ 3) ∧
  (∀ m ∈ g.B, (g.w :: g.v :: m.2).Nodup ∧ (∀ o ∈ m.2, o < N) ∧ m.2.length ≤ 2)
theorem GOK.monos {N : ℕ} {g : Gadget} (h : GOK N g) :
    ∀ e ∈ g.monos, e.owner < N ∧ e.act < 2 ∧ (∀ o ∈ e.others, o < N) ∧ (movers e).Nodup ∧
      e.others.length ≤ 3 := by
  obtain ⟨hv, hw, hvw, hA, hB⟩ := h
  intro e he
  simp only [Gadget.monos, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | (rfl | rfl | rfl)
  · obtain ⟨h1, h2, h3⟩ := hA m hm
    exact ⟨hw, (by simp), h2, h1, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hB m hm
    refine ⟨hw, (by simp), ?_, h1, by simp; omega⟩
    intro o ho
    simp only [List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact hv
    · exact h2 o ho
  · exact ⟨hv, (by simp), by simp, by simp [movers], by simp⟩
  · exact ⟨hv, (by simp), by simpa using hw, by simp [movers, hvw], by simp⟩
  · exact ⟨hv, (by simp), by simpa using hw, by simp [movers, hvw], by simp⟩
noncomputable def F (q : ℕ → ℝ) (e : Mono) : ℝ :=
  (if e.act = 1 then (1 : ℝ) else -1) * (e.coef : ℝ) * (e.others.map q).prod
noncomputable def contrib (q : ℕ → ℝ) (g : Gadget) (p : ℕ) : ℝ :=
  ((g.monos.filter (fun e => e.owner = p)).map (F q)).sum
theorem contrib_ne (q : ℕ → ℝ) (g : Gadget) (p : ℕ) (hv : p ≠ g.v) (hw : p ≠ g.w) :
    contrib q g p = 0 := by
  have : g.monos.filter (fun e => e.owner = p) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp only [Gadget.monos, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with (⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | (rfl | rfl | rfl) <;> simp <;> omega
  simp [contrib, this]
theorem sumA (q : ℕ → ℝ) (w : ℕ) (A : Poly) :
    ((A.map fun m => (⟨w, 0, m.1, m.2⟩ : Mono)).map (F q)).sum = - evalPoly q A := by
  induction A with
  | nil => simp [evalPoly]
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp [F, evalPoly]
    ring
theorem sumB (q : ℕ → ℝ) (v w : ℕ) (B : Poly) :
    ((B.map fun m => (⟨w, 1, m.1, v :: m.2⟩ : Mono)).map (F q)).sum = q v * evalPoly q B := by
  induction B with
  | nil => simp [evalPoly]
  | cons a B ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [F, evalPoly, List.map_cons, List.sum_cons, List.prod_cons]
    simp
    ring
theorem contrib_w (q : ℕ → ℝ) (g : Gadget) (hvw : g.v ≠ g.w) :
    contrib q g g.w = q g.v * evalPoly q g.B - evalPoly q g.A := by
  have h1 : (g.A.map fun m => (⟨g.w, 0, m.1, m.2⟩ : Mono)).filter (fun e => e.owner = g.w) =
      g.A.map fun m => (⟨g.w, 0, m.1, m.2⟩ : Mono) := by
    rw [List.filter_eq_self]; intro e he; obtain ⟨m, _, rfl⟩ := List.mem_map.mp he; simp
  have h2 : (g.B.map fun m => (⟨g.w, 1, m.1, g.v :: m.2⟩ : Mono)).filter (fun e => e.owner = g.w) =
      g.B.map fun m => (⟨g.w, 1, m.1, g.v :: m.2⟩ : Mono) := by
    rw [List.filter_eq_self]; intro e he; obtain ⟨m, _, rfl⟩ := List.mem_map.mp he; simp
  have h3 : ([⟨g.v, 1, 1, []⟩, ⟨g.v, 1, -1, [g.w]⟩, ⟨g.v, 0, 1, [g.w]⟩] : List Mono).filter
      (fun e => e.owner = g.w) = [] := by
    simp [hvw]
  unfold contrib Gadget.monos
  rw [List.filter_append, List.filter_append, h1, h2, h3, List.append_nil, List.map_append,
    List.sum_append, sumA, sumB]
  ring
theorem contrib_v (q : ℕ → ℝ) (g : Gadget) (hvw : g.v ≠ g.w) :
    contrib q g g.v = 1 - 2 * q g.w := by
  have h1 : (g.A.map fun m => (⟨g.w, 0, m.1, m.2⟩ : Mono)).filter (fun e => e.owner = g.v) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; obtain ⟨m, _, rfl⟩ := List.mem_map.mp he
    simp; exact fun h => hvw h.symm
  have h2 : (g.B.map fun m => (⟨g.w, 1, m.1, g.v :: m.2⟩ : Mono)).filter (fun e => e.owner = g.v) =
      [] := by
    rw [List.filter_eq_nil_iff]; intro e he; obtain ⟨m, _, rfl⟩ := List.mem_map.mp he
    simp; exact fun h => hvw h.symm
  unfold contrib Gadget.monos
  rw [List.filter_append, List.filter_append, h1, h2]
  simp [F]
  ring
theorem grel_of (q : ℕ → ℝ) (g : Gadget) (gw gv : ℝ)
    (hgw : gw = q g.v * evalPoly q g.B - evalPoly q g.A) (hgv : gv = 1 - 2 * q g.w)
    (bw : (0 < gw → q g.w = 1) ∧ (gw < 0 → q g.w = 0))
    (bv : (0 < gv → q g.v = 1) ∧ (gv < 0 → q g.v = 0)) : GRel q g := by
  rcases lt_trichotomy (q g.v * evalPoly q g.B) (evalPoly q g.A) with h | h | h
  · have hw0 : q g.w = 0 := bw.2 (by rw [hgw]; linarith)
    have hv1 : q g.v = 1 := bv.1 (by rw [hgv, hw0]; norm_num)
    right; left
    refine ⟨hv1, ?_⟩
    rw [hv1, one_mul] at h; exact h
  · left; exact h
  · have hw1 : q g.w = 1 := bw.1 (by rw [hgw]; linarith)
    have hv0 : q g.v = 0 := bv.2 (by rw [hgv, hw1]; norm_num)
    right; right
    refine ⟨hv0, ?_⟩
    rw [hv0, zero_mul] at h; exact h
end HB
end OptCorrEqEFG.T5H

end PK_Sol5_HB_Gen

section PK_Sol5_HB_Wire
set_option autoImplicit false
namespace OptCorrEqEFG.T5H
namespace HB
open FixpReciprocal
section
variable (I : BasicData)
theorem tw_lt : tw I < CB I := by simp [tw, Tv, CB, OB]; omega
theorem op_reads (hI : I.circ.WellFormed) (k : ℕ) (hk : k < K I) (hkn : ¬ k < nI I) :
    (I.circ.ops.getD (k - nI I) (AlgOp.const 0)).ReadsBelow k := by
  have hlt : k - nI I < I.circ.ops.length := by
    unfold K at hk; unfold nI at hkn ⊢; omega
  have := hI.1 (k - nI I) hlt
  rw [List.getD_eq_getElem _ _ hlt]
  have e : I.circ.n + (k - nI I) = k := by unfold nI at hkn ⊢; omega
  rw [e] at this
  exact this
set_option maxHeartbeats 2000000 in
theorem wire_owners (k : ℕ) :
    (owners (wireGadgets I k)).Nodup ∧
      ∀ x ∈ owners (wireGadgets I k), blk I k ≤ x ∧ x < blk I k + 40 := by
  unfold wireGadgets
  split_ifs with hkn
  · simp [owners, aff, Np, Nn, Mp, Mn]; omega
  · generalize I.circ.ops.getD (k - nI I) (AlgOp.const 0) = op
    cases op <;> simp [owners, aff, prodG, Np, Nn, Mp, Mn] <;> omega
end
end HB
end OptCorrEqEFG.T5H

end PK_Sol5_HB_Wire

section PK_Sol5_HB_Layout
set_option autoImplicit false
namespace OptCorrEqEFG.T5H
namespace HB
open FixpReciprocal
theorem owners_append (a b : List Gadget) : owners (a ++ b) = owners a ++ owners b := by
  simp [owners]
theorem owners_flatMap (l : List ℕ) (f : ℕ → List Gadget) :
    owners (l.flatMap f) = l.flatMap (fun i => owners (f i)) := by
  induction l with
  | nil => simp [owners]
  | cons a l ih => simp only [List.flatMap_cons, owners_append, ih]
theorem owners_map (l : List ℕ) (f : ℕ → Gadget) :
    owners (l.map f) = l.flatMap (fun i => [(f i).v, (f i).w]) := by
  induction l with
  | nil => simp [owners]
  | cons a l ih => simp [owners] at ih ⊢; exact ih
theorem mem_flatMap_range {n x : ℕ} {f : ℕ → List ℕ} (h : x ∈ (List.range n).flatMap f) :
    ∃ i < n, x ∈ f i := by
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨i, hi, hx⟩ := h
  exact ⟨i, hi, hx⟩
section
variable (I : BasicData)
theorem t_owners : owners (tGadgets I) = [Tv I 0, Tv I 0 + 1] ++
    (List.range (Dexp I)).flatMap (fun i => [Cv I i, Cv I i + 1, Tv I (i + 1), Tv I (i + 1) + 1]) := by
  rw [tGadgets, show ∀ g l, (g :: l : List Gadget) = [g] ++ l from fun _ _ => rfl,
    owners_append, owners_flatMap]
  simp [owners, aff]
theorem y_owners : owners (yGadgets I) =
    (List.range (nI I)).flatMap (fun j => [Yv I j, Yv I j + 1]) := by
  rw [yGadgets, owners_map]
  simp [aff]
theorem o_owners : owners (outGadgets I) =
    (List.range (nI I)).flatMap (fun j => [numV I j, numV I j + 1, denV I j, denV I j + 1, j,
      nI I + j]) := by
  rw [outGadgets, owners_flatMap]
  simp [owners, aff, Xv]
theorem all_owners : owners (allGadgets I) = owners (tGadgets I) ++ owners (yGadgets I) ++
    (List.range (K I)).flatMap (fun k => owners (wireGadgets I k)) ++ owners (outGadgets I) := by
  rw [allGadgets, owners_append, owners_append, owners_append, owners_flatMap]
theorem t_range : ∀ x ∈ owners (tGadgets I), TB I ≤ x ∧ x < OB I := by
  intro x hx
  rw [t_owners, List.mem_append] at hx
  rcases hx with hx | hx
  · simp [Tv] at hx; simp [OB]; omega
  · obtain ⟨i, hi, hx⟩ := mem_flatMap_range hx
    simp [Tv, Cv] at hx; simp [OB]; omega
theorem y_range : ∀ x ∈ owners (yGadgets I), 2 * nI I + mR I ≤ x ∧ x < TB I := by
  intro x hx
  rw [y_owners] at hx
  obtain ⟨i, hi, hx⟩ := mem_flatMap_range hx
  simp [Yv] at hx; simp [TB]; omega
theorem w_range : ∀ x ∈ (List.range (K I)).flatMap (fun k => owners (wireGadgets I k)),
    CB I ≤ x ∧ x < npl I := by
  intro x hx
  obtain ⟨k, hk, hx⟩ := mem_flatMap_range hx
  have := (wire_owners I k).2 x hx
  simp [blk] at this; simp [npl]; omega
theorem o_range : ∀ x ∈ owners (outGadgets I), x < 2 * nI I ∨ (OB I ≤ x ∧ x < CB I) := by
  intro x hx
  rw [o_owners] at hx
  obtain ⟨i, hi, hx⟩ := mem_flatMap_range hx
  simp [numV, denV] at hx; simp [CB]; omega
theorem t_nodup : (owners (tGadgets I)).Nodup := by
  rw [t_owners, List.nodup_append]
  refine ⟨by simp, ?_, ?_⟩
  · apply nodup_flatMap_range
    · intro i _; simp [Tv, Cv]; omega
    · intro i j hij _ x hx y hy; simp [Tv, Cv] at hx hy; omega
  · intro x hx y hy
    obtain ⟨i, hi, hy⟩ := mem_flatMap_range hy
    simp [Tv, Cv] at hx hy; omega
theorem y_nodup : (owners (yGadgets I)).Nodup := by
  rw [y_owners]
  apply nodup_flatMap_range
  · intro i _; simp [Yv]
  · intro i j hij _ x hx y hy; simp [Yv] at hx hy; omega
theorem w_nodup : ((List.range (K I)).flatMap (fun k => owners (wireGadgets I k))).Nodup := by
  apply nodup_flatMap_range
  · intro i _; exact (wire_owners I i).1
  · intro i j hij _ x hx y hy
    have h1 := (wire_owners I i).2 x hx
    have h2 := (wire_owners I j).2 y hy
    simp [blk] at h1 h2; omega
theorem o_nodup : (owners (outGadgets I)).Nodup := by
  rw [o_owners]
  apply nodup_flatMap_range
  · intro i hi; simp [numV, denV]; simp [OB, TB]; omega
  · intro i j hij hj x hx y hy; simp [numV, denV, OB, TB] at hx hy; omega
theorem owners_nodup : (owners (allGadgets I)).Nodup := by
  rw [all_owners]
  have ht := t_range I
  have hy := y_range I
  have hw := w_range I
  have ho := o_range I
  have hTB : 2 * nI I + mR I ≤ TB I := by simp [TB]; omega
  have hOB : TB I ≤ OB I := by simp [OB]
  have hCB : OB I ≤ CB I := by simp [CB]
  have hmy : 2 * nI I ≤ 2 * nI I + mR I := by omega
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨t_nodup I, y_nodup I, ?_⟩, w_nodup I, ?_⟩, o_nodup I, ?_⟩
  · intro x hx y hy'
    have := ht x hx; have := hy y hy'; omega
  · intro x hx y hy'
    have := hw y hy'
    rcases List.mem_append.mp hx with hx | hx
    · have := ht x hx; omega
    · have := hy x hx; omega
  · intro x hx y hy'
    have := ho y hy'
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · have := ht x hx; omega
      · have := hy x hx; omega
    · have := hw x hx; omega
theorem owners_notP : ∀ x ∈ owners (allGadgets I), ¬ (2 * nI I ≤ x ∧ x < 2 * nI I + mR I) := by
  intro x hx
  rw [all_owners] at hx
  have hTB : 2 * nI I + mR I ≤ TB I := by simp [TB]; omega
  have hOB : TB I ≤ OB I := by simp [OB]
  have hCB : OB I ≤ CB I := by simp [CB]
  simp only [List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · have := t_range I x hx; omega
  · have := y_range I x hx; omega
  · have := w_range I x hx; omega
  · have := o_range I x hx; omega
end
end HB
end OptCorrEqEFG.T5H

end PK_Sol5_HB_Layout


