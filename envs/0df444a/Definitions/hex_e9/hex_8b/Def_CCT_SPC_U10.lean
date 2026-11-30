-- Prove2me | Definitions.hex_e9.hex_8b.Def_CCT_SPC_U10
-- name    : CCT_SPC_U10
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:59.911666+00:00
-- url     : https://prove2.me/theorems/e98b9d2c-2830-4a2b-9905-4299f6229ebc
-- title:
--   Schedule-and-packing word program, support unit 10
-- statement:
--   Support unit 10 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPL1`, `SPL2`, `SPL3`, `SPL4`, `SPL5`, `SPL6` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_cd.hex_37.Def_CCT_SPC_U2

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

def splKinds (nd : INode) : List (INode × ℕ) :=
  if nd.J.length ≤ 1 then [(nd, 0)] else [(nd, 1), (nd, 2)]

def splPairs (lvl : List INode) : List (INode × ℕ) := lvl.flatMap splKinds

def splC (p : INode × ℕ) : Comp := compOf p.1 p.2

theorem spl_splC_eq : (fun p : INode × ℕ => compOf p.1 p.2) = splC := rfl

def splSz (U : ℕ) (p : INode × ℕ) : ℕ × ℕ := qsz ((splC p).query U)

theorem spl_kinds_comps (nd : INode) : (splKinds nd).map splC = nodeComps nd := by
  unfold splKinds nodeComps
  split_ifs <;> simp [splC, compOf]

theorem spl_flat_comps (lvl : List INode) :
    lvl.flatMap nodeComps = (splPairs lvl).map splC := by
  induction lvl with
  | nil => rfl
  | cons nd l ih =>
    simp only [List.flatMap_cons, splPairs, List.map_append] at ih ⊢
    rw [ih, spl_kinds_comps]

theorem spl_packGo_map {α β : Type} (f : α → β) (sz : β → ℕ × ℕ) (nB mB : ℕ) :
    ∀ (xs cur : List α) (a b : ℕ),
      packGo sz nB mB (xs.map f) (cur.map f) a b =
        (packGo (fun x => sz (f x)) nB mB xs cur a b).map (List.map f) := by
  intro xs
  induction xs with
  | nil =>
    intro cur a b
    simp only [List.map_nil, packGo]
    by_cases h : cur = []
    · subst h; simp
    · have : cur.map f ≠ [] := by simpa using h
      simp [h, this, List.map_reverse]
  | cons x xs ih =>
    intro cur a b
    simp only [List.map_cons, packGo]
    split_ifs with h
    · have := ih [] 0 0
      simp only [List.map_nil] at this
      rw [this]; simp [List.map_reverse]
    · have := ih (x :: cur) (a + (sz (f x)).1) (b + (sz (f x)).2)
      simpa using this

def splBlocks (U nB mB : ℕ) (lvl : List INode) : List (List (INode × ℕ)) :=
  pack (splSz U) nB mB (splPairs lvl)

theorem spl_pack_comps (U nB mB : ℕ) (lvl : List INode) :
    pack (fun c => qsz (Comp.query U c)) nB mB (lvl.flatMap nodeComps) =
      (splBlocks U nB mB lvl).map (List.map splC) := by
  rw [spl_flat_comps]
  unfold pack splBlocks
  have := spl_packGo_map splC (fun c => qsz (Comp.query U c)) nB mB (splPairs lvl) [] 0 0
  simp only [List.map_nil] at this
  exact this

def splBO (O : IntegerQuery → IntegerAnswer) (U : ℕ) (b : List (INode × ℕ)) : LvlOut :=
  blockOut O U (b.map splC)

def splTr (O : IntegerQuery → IntegerAnswer) (U : ℕ) (bs : List (List (INode × ℕ))) :
    List IntegerQuery := (bs.map fun b => (splBO O U b).trace).flatten
def splCa (O : IntegerQuery → IntegerAnswer) (U : ℕ) (bs : List (List (INode × ℕ))) :
    List (ℕ × List ℕ) := (bs.map fun b => (splBO O U b).cands).flatten
def splNx (O : IntegerQuery → IntegerAnswer) (U : ℕ) (bs : List (List (INode × ℕ))) :
    List INode := (bs.map fun b => (splBO O U b).next).flatten

@[simp] theorem spl_tr_nil (O : IntegerQuery → IntegerAnswer) (U : ℕ) : splTr O U [] = [] := rfl
@[simp] theorem spl_ca_nil (O : IntegerQuery → IntegerAnswer) (U : ℕ) : splCa O U [] = [] := rfl
@[simp] theorem spl_nx_nil (O : IntegerQuery → IntegerAnswer) (U : ℕ) : splNx O U [] = [] := rfl

theorem spl_tr_append (O : IntegerQuery → IntegerAnswer) (U : ℕ) (b1 b2 : List (List (INode × ℕ))) :
    splTr O U (b1 ++ b2) = splTr O U b1 ++ splTr O U b2 := by simp [splTr]
theorem spl_ca_append (O : IntegerQuery → IntegerAnswer) (U : ℕ) (b1 b2 : List (List (INode × ℕ))) :
    splCa O U (b1 ++ b2) = splCa O U b1 ++ splCa O U b2 := by simp [splCa]
theorem spl_nx_append (O : IntegerQuery → IntegerAnswer) (U : ℕ) (b1 b2 : List (List (INode × ℕ))) :
    splNx O U (b1 ++ b2) = splNx O U b1 ++ splNx O U b2 := by simp [splNx]
theorem spl_tr_single (O : IntegerQuery → IntegerAnswer) (U : ℕ) (b : List (INode × ℕ)) :
    splTr O U [b] = (splBO O U b).trace := by simp [splTr]
theorem spl_ca_single (O : IntegerQuery → IntegerAnswer) (U : ℕ) (b : List (INode × ℕ)) :
    splCa O U [b] = (splBO O U b).cands := by simp [splCa]
theorem spl_nx_single (O : IntegerQuery → IntegerAnswer) (U : ℕ) (b : List (INode × ℕ)) :
    splNx O U [b] = (splBO O U b).next := by simp [splNx]

theorem spl_levelOut (O : IntegerQuery → IntegerAnswer) (U nB mB : ℕ) (lvl : List INode) :
    (levelOut O U nB mB lvl).trace = splTr O U (splBlocks U nB mB lvl) ∧
    (levelOut O U nB mB lvl).cands = splCa O U (splBlocks U nB mB lvl) ∧
    (levelOut O U nB mB lvl).next = splNx O U (splBlocks U nB mB lvl) := by
  unfold levelOut
  rw [spl_pack_comps]
  simp [splTr, splCa, splNx, splBO, Function.comp_def]

structure SplG where
  cur : List (INode × ℕ)
  a : ℕ
  b : ℕ
  done : List (List (INode × ℕ))

def splStep (U nB mB : ℕ) (s : SplG) (x : INode × ℕ) : SplG :=
  if nB ≤ s.a + (splSz U x).1 ∨ mB ≤ s.b + (splSz U x).2 then
    ⟨[], 0, 0, s.done ++ [(x :: s.cur).reverse]⟩
  else ⟨x :: s.cur, s.a + (splSz U x).1, s.b + (splSz U x).2, s.done⟩

theorem spl_step_pack (U nB mB : ℕ) (s : SplG) (x : INode × ℕ) (xs : List (INode × ℕ)) :
    s.done ++ packGo (splSz U) nB mB (x :: xs) s.cur s.a s.b =
      (splStep U nB mB s x).done ++
        packGo (splSz U) nB mB xs (splStep U nB mB s x).cur (splStep U nB mB s x).a
          (splStep U nB mB s x).b := by
  unfold splStep
  simp only [packGo]
  split_ifs <;> simp

theorem spl_steps_pack (U nB mB : ℕ) (xs ys : List (INode × ℕ)) (s : SplG) :
    s.done ++ packGo (splSz U) nB mB (xs ++ ys) s.cur s.a s.b =
      (xs.foldl (splStep U nB mB) s).done ++
        packGo (splSz U) nB mB ys (xs.foldl (splStep U nB mB) s).cur
          (xs.foldl (splStep U nB mB) s).a (xs.foldl (splStep U nB mB) s).b := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, spl_step_pack, ih]
    rfl

theorem spl_packGo_flatten {α : Type} (sz : α → ℕ × ℕ) (nB mB : ℕ) :
    ∀ (xs cur : List α) (a b : ℕ), (packGo sz nB mB xs cur a b).flatten = cur.reverse ++ xs := by
  intro xs
  induction xs with
  | nil => intro cur a b; simp only [packGo]; split_ifs with h <;> simp [h]
  | cons x xs ih =>
    intro cur a b
    simp only [packGo]
    split_ifs
    · simp [ih]
    · simp [ih]

theorem spl_packGo_ne {α : Type} (sz : α → ℕ × ℕ) (nB mB : ℕ) :
    ∀ (xs cur : List α) (a b : ℕ), ∀ bl ∈ packGo sz nB mB xs cur a b, bl ≠ [] := by
  intro xs
  induction xs with
  | nil =>
    intro cur a b bl hb
    simp only [packGo] at hb
    split_ifs at hb with h
    · simp at hb
    · simp at hb; subst hb; simpa using h
  | cons x xs ih =>
    intro cur a b bl hb
    simp only [packGo] at hb
    split_ifs at hb
    · rcases List.mem_cons.1 hb with h | h
      · subst h; simp
      · exact ih _ _ _ _ h
    · exact ih _ _ _ _ hb

theorem spl_bestOf_append (c : ℕ × List ℕ) (l1 l2 : List (ℕ × List ℕ)) :
    bestOf c (l1 ++ l2) = bestOf (bestOf c l1) l2 := by
  unfold bestOf; rw [List.foldl_append]

theorem spl_bestOf_le (c : ℕ × List ℕ) (l : List (ℕ × List ℕ)) : (bestOf c l).1 ≤ c.1 := by
  unfold bestOf
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons]
    refine le_trans (ih _) ?_
    split_ifs with h <;> omega

def compH : Comp → ℕ
  | .leaf _ _ => 0
  | .enc _ H => H.length

def splJs (l : List INode) : ℕ := (l.map fun nd => nd.J.length).sum

theorem spl_child_J (nd : INode) (H : List ℕ) (S : Finset ℕ) :
    (nd.child H S).J.length ≤ H.length := by
  simp only [INode.child, List.length_map]
  exact List.length_filter_le _ _

theorem spl_compRes (U : ℕ) (c : Comp) (S : Finset ℕ) :
    (∀ nd ∈ (compRes U c S).2, nd.J ≠ [] ∧ nd.J.length ≤ compH c) ∧
    splJs (compRes U c S).2 ≤ compH c := by
  cases c with
  | leaf nd t => simp [compRes, splJs]
  | enc nd H =>
    simp only [compRes, compH]
    split_ifs with h
    · simp [splJs]
    · have := spl_child_J nd H S
      simp [splJs, h, this]

theorem spl_zip_sum {α β : Type} (l : List α) (m : List β) (g : α → ℕ) :
    ((l.zip m).map fun p => g p.1).sum ≤ (l.map g).sum := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    cases m with
    | nil => simp
    | cons y m => simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]; have := ih m; omega

theorem spl_splJs_flatten (ls : List (List INode)) :
    splJs ls.flatten = (ls.map splJs).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [splJs] at ih ⊢; rw [ih]

theorem spl_blockOut_next (O : IntegerQuery → IntegerAnswer) (U : ℕ) (cs : List Comp) :
    (∀ nd ∈ (blockOut O U cs).next, nd.J ≠ [] ∧ ∃ c ∈ cs, nd.J.length ≤ compH c) ∧
    splJs (blockOut O U cs).next ≤ (cs.map compH).sum := by
  unfold blockOut
  simp only
  constructor
  · intro nd hnd
    simp only [List.mem_flatten, List.mem_map] at hnd
    obtain ⟨l, ⟨r, ⟨p, hp, rfl⟩, rfl⟩, hl⟩ := hnd
    have h := (spl_compRes U p.1 _).1 nd hl
    exact ⟨h.1, p.1, (List.of_mem_zip hp).1, h.2⟩
  · rw [spl_splJs_flatten, List.map_map, List.map_map]
    refine le_trans ?_ (spl_zip_sum cs (joinOffs (cs.map (Comp.query U)) 2) compH)
    apply List.sum_le_sum
    intro p _
    exact (spl_compRes U p.1 _).2

theorem spl_kinds_H (nd : INode) :
    ((splKinds nd).map fun p => compH (splC p)).sum ≤ nd.J.length := by
  unfold splKinds
  split_ifs with h
  · simp [splC, compOf, compH]
  · simp [splC, compOf, compH, halfL, halfR]; omega

theorem spl_pairs_H (lvl : List INode) :
    ((splPairs lvl).map fun p => compH (splC p)).sum ≤ splJs lvl := by
  induction lvl with
  | nil => simp [splPairs, splJs]
  | cons nd l ih =>
    simp only [splPairs, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
    have := spl_kinds_H nd
    simp only [splJs, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem spl_nx_props (O : IntegerQuery → IntegerAnswer) (U : ℕ) (bs : List (List (INode × ℕ))) :
    (∀ nd ∈ splNx O U bs, nd.J ≠ [] ∧ ∃ b ∈ bs, ∃ p ∈ b, nd.J.length ≤ compH (splC p)) ∧
    splJs (splNx O U bs) ≤ ((bs.flatten).map fun p => compH (splC p)).sum := by
  induction bs with
  | nil => simp [splJs]
  | cons b bs ih =>
    have hb := spl_blockOut_next O U (b.map splC)
    rw [show splNx O U (b :: bs) = splNx O U [b] ++ splNx O U bs by
      rw [← spl_nx_append]; rfl, spl_nx_single]
    constructor
    · intro nd hnd
      rcases List.mem_append.1 hnd with h | h
      · obtain ⟨h1, c, hc, h2⟩ := hb.1 nd h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
        exact ⟨h1, b, List.mem_cons_self, p, hp, h2⟩
      · obtain ⟨h1, b', hb', p, hp, h2⟩ := ih.1 nd h
        exact ⟨h1, b', List.mem_cons_of_mem _ hb', p, hp, h2⟩
    · have e : splJs (splBO O U b).next + splJs (splNx O U bs) =
          splJs ((splBO O U b).next ++ splNx O U bs) := by simp [splJs]
      rw [← e, List.flatten_cons, List.map_append, List.sum_append]
      have := hb.2
      simp only [List.map_map] at this
      have h2 := ih.2
      unfold splBO; unfold Function.comp at this
      omega

theorem spl_next_props (O : IntegerQuery → IntegerAnswer) (U nB mB : ℕ) (lvl : List INode) :
    (∀ nd ∈ (levelOut O U nB mB lvl).next, nd.J ≠ [] ∧
      ∃ nd0 ∈ lvl, 2 ≤ nd0.J.length ∧ nd.J.length + 1 ≤ nd0.J.length) ∧
    splJs (levelOut O U nB mB lvl).next ≤ splJs lvl := by
  rw [(spl_levelOut O U nB mB lvl).2.2]
  have h := spl_nx_props O U (splBlocks U nB mB lvl)
  have hf : (splBlocks U nB mB lvl).flatten = splPairs lvl := by
    unfold splBlocks pack; rw [spl_packGo_flatten]; simp
  constructor
  · intro nd hnd
    obtain ⟨h1, b, hb, p, hp, h2⟩ := h.1 nd hnd
    have hp' : p ∈ splPairs lvl := by rw [← hf]; exact List.mem_flatten.2 ⟨b, hb, hp⟩
    obtain ⟨nd0, hnd0, hk⟩ := List.mem_flatMap.1 hp'
    refine ⟨h1, nd0, hnd0, ?_⟩
    unfold splKinds at hk
    split_ifs at hk with hj
    · simp at hk; subst hk
      simp [splC, compOf, compH] at h2; exact absurd h2 h1
    · simp at hk
      rcases hk with rfl | rfl
      · simp [splC, compOf, compH, halfL] at h2; refine ⟨by omega, by omega⟩
      · simp [splC, compOf, compH, halfR] at h2; refine ⟨by omega, by omega⟩
  · rw [hf] at h; exact le_trans h.2 (spl_pairs_H lvl)

theorem spl_len_le_Js (l : List INode) (h : ∀ nd ∈ l, nd.J ≠ []) : l.length ≤ splJs l := by
  induction l with
  | nil => simp
  | cons nd l ih =>
    have h1 := h nd List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have : 1 ≤ nd.J.length := List.length_pos_iff.2 h1
    simp [splJs] at h2 ⊢; omega

theorem spl_pairs_len (lvl : List INode) : (splPairs lvl).length ≤ 2 * lvl.length := by
  induction lvl with
  | nil => simp [splPairs]
  | cons nd l ih =>
    have h2 : (splKinds nd).length ≤ 2 := by unfold splKinds; split_ifs <;> simp
    have ih' : (l.flatMap splKinds).length ≤ 2 * l.length := ih
    rw [splPairs, List.flatMap_cons, List.length_append, List.length_cons]
    omega

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

theorem spl_ft_len (l : List IntegerArc) : (firstTails l).length ≤ l.length := by
  have hsub : firstTails l ⊆ l.map IntegerArc.tail := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := (SPP.spp_mem_ft l u).1 hu
    exact List.mem_map_of_mem he
  have := (SPP.spp_ft_nodup l).subperm hsub
  simpa using this.length_le

theorem spl_prep_len (G : IntegerInput) (r : ℕ) : (prepArcs G r).length ≤ G.arcs.length := by
  have h1 : (prepArcs G r).length = ((List.range G.n).map fun v =>
      (firstTails (inArcs G r v)).length).sum := by
    unfold prepArcs; simp [List.length_flatMap]
  let l := G.arcs.filter fun e => e.head < G.n
  have hk := SPP.spp_key_sum l IntegerArc.head (List.range G.n) (fun _ => 1) (List.nodup_range)
    (fun a ha => by simpa [l] using (List.mem_filter.1 ha).2)
  have h2 : ∀ v ∈ List.range G.n, (firstTails (inArcs G r v)).length ≤
      ((l.filter fun a => a.head = v).map fun _ => 1).sum := by
    intro v hv
    refine le_trans (spl_ft_len _) ?_
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, l, List.filter_filter]
    unfold inArcs
    split_ifs
    · simp
    · apply List.Sublist.length_le
      apply List.monotone_filter_right
      intro e he
      simp only [decide_eq_true_eq, Bool.and_eq_true] at he ⊢
      have hv' := List.mem_range.1 hv
      aesop
  rw [h1]
  refine le_trans (List.sum_le_sum h2) ?_
  rw [hk]
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, l]
  exact List.length_filter_le _ _

theorem spl_joinArcs_len (qs : List IntegerQuery) :
    ∀ off, (joinArcs qs off).length = (qs.map fun Q => Q.graph.arcs.length).sum := by
  induction qs with
  | nil => intro off; rfl
  | cons Q qs ih => intro off; simp [joinArcs, ih]

theorem spl_vol_join (qs : List IntegerQuery) :
    flowVolume [joinQ qs] = 2 + (qs.map fun Q => Q.graph.n + Q.graph.arcs.length).sum := by
  simp only [flowVolume, joinQ, joinN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    spl_joinArcs_len, List.sum_map_add]
  omega

def splBw (U : ℕ) (b : List (INode × ℕ)) : ℕ :=
  flowVolume [joinQ (b.map fun p => (compOf p.1 p.2).query U)] + b.length + 1

def splQ (U : ℕ) (p : INode × ℕ) : ℕ := (splSz U p).1 + (splSz U p).2

theorem spl_bw_eq (U : ℕ) (b : List (INode × ℕ)) :
    splBw U b = 3 + (b.map fun p => splQ U p + 1).sum := by
  unfold splBw
  rw [spl_vol_join, List.map_map, List.sum_map_add]
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  have : (b.map ((fun Q : IntegerQuery => Q.graph.n + Q.graph.arcs.length) ∘
      fun p => (compOf p.1 p.2).query U)) = b.map (splQ U) := by
    apply List.map_congr_left; intro p _; rfl
  rw [this]; omega

theorem spl_bw_le (U : ℕ) (b : List (INode × ℕ)) (h : ∀ p ∈ b, 1 ≤ (splSz U p).1) :
    splBw U b ≤ 2 * flowVolume [joinQ (b.map fun p => (compOf p.1 p.2).query U)] + 1 := by
  have e := spl_bw_eq U b
  rw [spl_vol_join, List.map_map]
  have : (b.map ((fun Q : IntegerQuery => Q.graph.n + Q.graph.arcs.length) ∘
      fun p => (compOf p.1 p.2).query U)) = b.map (splQ U) := by
    apply List.map_congr_left; intro p _; rfl
  rw [this]
  have h2 : (b.map fun p => splQ U p + 1).sum ≤ 2 * (b.map (splQ U)).sum := by
    rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    have : b.length ≤ (b.map (splQ U)).sum := by
      have := List.sum_le_sum (l := b) (f := fun _ => 1) (g := splQ U)
        (fun p hp => le_trans (h p hp) (Nat.le_add_right _ _))
      simpa using this
    omega
  omega

theorem spl_sz_leaf (U : ℕ) (nd : INode) : splSz U (nd, 0) = (nd.k, nd.arcs.length) := by
  simp [splSz, splC, compOf, Comp.query, leafQI, qsz, INode.net]

theorem spl_sz_l (U : ℕ) (nd : INode) :
    splSz U (nd, 1) = (nd.k + 1, nd.arcs.length + nd.J.length / 2) := by
  simp [splSz, splC, compOf, Comp.query, encQI, qsz, halfL]
  omega

theorem spl_sz_r (U : ℕ) (nd : INode) :
    splSz U (nd, 2) = (nd.k + 1, nd.arcs.length + (nd.J.length - nd.J.length / 2)) := by
  simp [splSz, splC, compOf, Comp.query, encQI, qsz, halfR]

def splNC (cN cJ : ℕ) (nd : INode) : ℕ := cN + cJ * nd.J.length

theorem spl_nc_le (U cN cJ : ℕ) (nd : INode) :
    splNC cN cJ nd ≤ (cN + cJ) * ((splKinds nd).map fun p => splQ U p + 1).sum := by
  unfold splNC splKinds
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have : cJ * nd.J.length ≤ cJ * 1 := Nat.mul_le_mul_left _ h
    nlinarith
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, splQ, spl_sz_l, spl_sz_r]
    have : nd.J.length ≤ nd.J.length / 2 + (nd.J.length - nd.J.length / 2) := by omega
    nlinarith

theorem spl_flat_sum {α : Type} (bs : List (List α)) (g : α → ℕ) :
    (bs.flatten.map g).sum = (bs.map fun b => (b.map g).sum).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.flatten_cons, List.map_append, List.sum_append, ih]; rfl

theorem spl_blocks_flat (U nB mB : ℕ) (lvl : List INode) :
    (splBlocks U nB mB lvl).flatten = splPairs lvl := by
  unfold splBlocks pack; rw [spl_packGo_flatten]; simp

def splLW (U nB mB : ℕ) (lvl : List INode) : ℕ := ((splBlocks U nB mB lvl).map (splBw U)).sum

theorem spl_pairs_le_LW (U nB mB : ℕ) (lvl : List INode) :
    ((splPairs lvl).map fun p => splQ U p + 1).sum ≤ splLW U nB mB lvl := by
  rw [← spl_blocks_flat U nB mB lvl, spl_flat_sum]
  unfold splLW
  apply List.sum_le_sum
  intro b _
  rw [spl_bw_eq]; omega

theorem spl_nodes_le_LW (U nB mB cN cJ : ℕ) (lvl : List INode) :
    (lvl.map (splNC cN cJ)).sum ≤ (cN + cJ) * splLW U nB mB lvl := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (spl_pairs_le_LW U nB mB lvl))
  unfold splPairs
  induction lvl with
  | nil => simp
  | cons nd l ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      Nat.mul_add]
    have := spl_nc_le U cN cJ nd
    linarith

theorem spl_H_le_Q (U : ℕ) (p : INode × ℕ) : compH (splC p) ≤ splQ U p := by
  rcases p with ⟨nd, i⟩
  simp only [splQ, splSz, splC, compOf]
  split_ifs <;> simp [compH, Comp.query, encQI, qsz, halfL, halfR] <;> omega

theorem spl_next_le_LW (O : IntegerQuery → IntegerAnswer) (U nB mB : ℕ) (lvl : List INode) :
    (levelOut O U nB mB lvl).next.length ≤ splLW U nB mB lvl := by
  have h := spl_nx_props O U (splBlocks U nB mB lvl)
  rw [← (spl_levelOut O U nB mB lvl).2.2] at h
  refine le_trans (spl_len_le_Js _ (fun nd hnd => (h.1 nd hnd).1)) (le_trans h.2 ?_)
  refine le_trans ?_ (spl_pairs_le_LW U nB mB lvl)
  rw [spl_blocks_flat]
  apply List.sum_le_sum; intro p _; have := spl_H_le_Q U p; omega

theorem spl_LW_pos (U nB mB : ℕ) (lvl : List INode) (h : lvl ≠ []) : 1 ≤ splLW U nB mB lvl := by
  obtain ⟨nd, l, rfl⟩ := List.exists_cons_of_ne_nil h
  have hp : splPairs (nd :: l) ≠ [] := by
    simp only [splPairs, List.flatMap_cons]
    unfold splKinds; split_ifs <;> simp
  have hb : splBlocks U nB mB (nd :: l) ≠ [] := by
    intro hb; have := spl_blocks_flat U nB mB (nd :: l); rw [hb] at this; exact hp this.symm
  obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hb
  unfold splLW; rw [hbs]; simp [splBw]; omega

def splBud (O : IntegerQuery → IntegerAnswer) (U nB mB : ℕ) : ℕ → List INode → ℕ
  | 0, _ => 0
  | f + 1, lvl => if lvl = [] then 0 else
      splLW U nB mB lvl + splBud O U nB mB f (levelOut O U nB mB lvl).next

def splPot (O : IntegerQuery → IntegerAnswer) (U nB mB cN cJ cB cX : ℕ) : ℕ → List INode → ℕ
  | 0, _ => 0
  | f + 1, lvl => if lvl = [] then 0 else
      (lvl.map (splNC cN cJ)).sum + cB * splLW U nB mB lvl +
        cX * ((levelOut O U nB mB lvl).next.length + 1) +
        splPot O U nB mB cN cJ cB cX f (levelOut O U nB mB lvl).next

theorem spl_pot_le (O : IntegerQuery → IntegerAnswer) (U nB mB cN cJ cB cX : ℕ) :
    ∀ f lvl, splPot O U nB mB cN cJ cB cX f lvl ≤ (cN + cJ + cB + 2 * cX) * splBud O U nB mB f lvl := by
  intro f
  induction f with
  | zero => intro lvl; simp [splPot, splBud]
  | succ f ih =>
    intro lvl
    simp only [splPot, splBud]
    split_ifs with h
    · simp
    · have h1 := spl_nodes_le_LW U nB mB cN cJ lvl
      have h2 := spl_next_le_LW O U nB mB lvl
      have h3 := spl_LW_pos U nB mB lvl h
      have h4 := ih (levelOut O U nB mB lvl).next
      have h5 : cX * ((levelOut O U nB mB lvl).next.length + 1) ≤ 2 * cX * splLW U nB mB lvl := by
        have : (levelOut O U nB mB lvl).next.length + 1 ≤ 2 * splLW U nB mB lvl := by omega
        calc _ ≤ cX * (2 * splLW U nB mB lvl) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
      nlinarith

theorem spl_LW_le_trace (O : IntegerQuery → IntegerAnswer) (U nB mB : ℕ) (lvl : List INode)
    (hk : ∀ nd ∈ lvl, 1 ≤ nd.k) :
    splLW U nB mB lvl ≤ 2 * flowVolume (levelOut O U nB mB lvl).trace +
      (levelOut O U nB mB lvl).trace.length := by
  rw [(spl_levelOut O U nB mB lvl).1]
  have hp : ∀ b ∈ splBlocks U nB mB lvl, ∀ p ∈ b, 1 ≤ (splSz U p).1 := by
    intro b hb p hp
    have : p ∈ splPairs lvl := by
      rw [← spl_blocks_flat U nB mB lvl]; exact List.mem_flatten.2 ⟨b, hb, hp⟩
    obtain ⟨nd, hnd, hk'⟩ := List.mem_flatMap.1 this
    have := hk nd hnd
    unfold splKinds at hk'
    split_ifs at hk' <;> simp at hk' <;> (try rcases hk' with rfl | rfl) <;>
      (try subst hk') <;> simp [spl_sz_leaf, spl_sz_l, spl_sz_r] <;> omega
  unfold splLW splTr
  generalize splBlocks U nB mB lvl = bs at hp
  induction bs with
  | nil => simp [flowVolume]
  | cons b bs ih =>
    have h1 := spl_bw_le U b (hp b List.mem_cons_self)
    have h2 := ih (fun b' hb' => hp b' (List.mem_cons_of_mem _ hb'))
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append] at h2 ⊢
    have e : flowVolume ((splBO O U b).trace ++ (bs.map fun b => (splBO O U b).trace).flatten) =
        flowVolume (splBO O U b).trace + flowVolume (bs.map fun b => (splBO O U b).trace).flatten := by
      simp [flowVolume]
    have e2 : (splBO O U b).trace = [joinQ (b.map fun p => (compOf p.1 p.2).query U)] := by
      simp [splBO, blockOut, splC, List.map_map, Function.comp_def]
    rw [e, e2]
    simp only [List.length_cons, List.length_nil] at *
    omega

theorem spl_bud_le (O : IntegerQuery → IntegerAnswer) (U nB mB : ℕ) :
    ∀ f lvl, (∀ l ∈ levels O U nB mB f lvl, ∀ nd ∈ l, 1 ≤ nd.k) →
      splBud O U nB mB f lvl ≤ 2 * flowVolume (batchGo O U nB mB f lvl).1 +
        (batchGo O U nB mB f lvl).1.length := by
  intro f
  induction f with
  | zero => intro lvl _; simp [splBud]
  | succ f ih =>
    intro lvl hk
    simp only [splBud, batchGo]
    split_ifs with h
    · simp
    · simp only [levels, if_neg h] at hk
      have h1 := spl_LW_le_trace O U nB mB lvl (hk lvl List.mem_cons_self)
      have h2 := ih (levelOut O U nB mB lvl).next (fun l hl => hk l (List.mem_cons_of_mem _ hl))
      have e : ∀ a b : List IntegerQuery, flowVolume (a ++ b) = flowVolume a + flowVolume b := by
        intro a b; simp [flowVolume]
      simp only [e, List.length_append]
      omega

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

def vONE : Fin NV := 0
def vI : Fin NV := 1
def vLEN : Fin NV := 2
def vP : Fin NV := 3
def vK : Fin NV := 4
def vM : Fin NV := 5
def vNJ : Fin NV := 6
def vSA : Fin NV := 7
def vSB : Fin NV := 8
def vMB : Fin NV := 9
def vT1 : Fin NV := 10
def vT2 : Fin NV := 11
def vF : Fin NV := 12
def vX : Fin NV := 13
def vY : Fin NV := 14
def vH : Fin NV := 15
def vHC : Fin NV := 20
def vKD : Fin NV := 21
def vSN : Fin NV := 22
def vSM : Fin NV := 23
def vC : Fin NV := 24
def vOC : Fin NV := 25
def vZ : Fin NV := 26
def vJ : Fin NV := 27
def vJC : Fin NV := 28
def vS : Fin NV := 29

def splRL : HS := seqs [.setc ChenCapacityTerminals.Exact.SPI.vONE 1, .setc ChenCapacityTerminals.Exact.SPI.vZ 0, .aget vLEN aL0 ChenCapacityTerminals.Exact.SPI.vZ, .aget vI aL0 ChenCapacityTerminals.Exact.SPI.vONE,
  .setc ChenCapacityTerminals.Exact.SPI.vX 2, .add ChenCapacityTerminals.Exact.SPI.vX ChenCapacityTerminals.Exact.SPI.vX vI, .aget vP aL0 ChenCapacityTerminals.Exact.SPI.vX, .eget ChenCapacityTerminals.Exact.SPI.vK vP, .add vY vP ChenCapacityTerminals.Exact.SPI.vONE, .eget vM vY,
  .setc ChenCapacityTerminals.Exact.SPI.vX 3, .mul ChenCapacityTerminals.Exact.SPI.vX ChenCapacityTerminals.Exact.SPI.vX vM, .add ChenCapacityTerminals.Exact.SPI.vX ChenCapacityTerminals.Exact.SPI.vX vP, .setc vY 4, .add ChenCapacityTerminals.Exact.SPI.vX ChenCapacityTerminals.Exact.SPI.vX vY, .eget vNJ ChenCapacityTerminals.Exact.SPI.vX,
  .setc vS 1, .aget vMB aG vS]

def splHVb : HS := seqs [.add ChenCapacityTerminals.Exact.SPI.vH ChenCapacityTerminals.Exact.SPI.vH ChenCapacityTerminals.Exact.SPI.vONE, .add vHC vHC ChenCapacityTerminals.Exact.SPI.vONE, .add vHC vHC ChenCapacityTerminals.Exact.SPI.vONE]
def splHV : HS := seqs [.setc ChenCapacityTerminals.Exact.SPI.vH 0, .setc vHC 1, .sub vHC vHC vNJ, .loop vHC splHVb]

def splClose (blk : HS) : HS := seqs [blk, .setc vCC 0, .setc vSA 0, .setc vSB 0]

def splTest : HS := .ite vT1 (.ite vT2 (.setc ChenCapacityTerminals.Exact.SPI.vF 1) (.setc ChenCapacityTerminals.Exact.SPI.vF (-1))) (.setc ChenCapacityTerminals.Exact.SPI.vF (-1))

def splPre : HS := seqs [.mov ChenCapacityTerminals.Exact.SPI.vX vCC, .aset aCN ChenCapacityTerminals.Exact.SPI.vX vP, .aset aCI ChenCapacityTerminals.Exact.SPI.vX vKD,
  .add vCC vCC ChenCapacityTerminals.Exact.SPI.vONE, .add vSA vSA vSN, .add vSB vSB vSM, .sub vT1 vSA gN, .sub vT2 vSB vMB, splTest]

def splProc (blk : HS) : HS := .seq splPre (.ite ChenCapacityTerminals.Exact.SPI.vF (splClose blk) .skip)

def splLeaf (blk : HS) : HS := seqs [.setc vKD 0, .mov vSN ChenCapacityTerminals.Exact.SPI.vK, .mov vSM vM, splProc blk]

def splEnc1 : HS := seqs [splHV, .setc vKD 1, .add vSN ChenCapacityTerminals.Exact.SPI.vK ChenCapacityTerminals.Exact.SPI.vONE, .add vSM vM ChenCapacityTerminals.Exact.SPI.vH]
def splEnc2 : HS := seqs [splHV, .setc vKD 2, .add vSN ChenCapacityTerminals.Exact.SPI.vK ChenCapacityTerminals.Exact.SPI.vONE, .add vSM vM vNJ, .sub vSM vSM ChenCapacityTerminals.Exact.SPI.vH]

def splEnc (blk : HS) : HS := seqs [splEnc1, splProc blk, splRL, splEnc2, splProc blk]

def splNext : HS := seqs [.add vI vI ChenCapacityTerminals.Exact.SPI.vONE, .aset aL0 ChenCapacityTerminals.Exact.SPI.vONE vI, .sub ChenCapacityTerminals.Exact.SPI.vC vI vLEN]

def splNode (blk : HS) : HS :=
  seqs [splRL, .setc vY 2, .sub vT1 vNJ vY, .ite vT1 (splLeaf blk) (splEnc blk), splRL, splNext]

def splFin (blk : HS) : HS := seqs [.setc vY 0, .sub vY vY vCC, .ite vY blk .skip]

def splCpB : HS := seqs [.aget vY aL1 vJ, .setc ChenCapacityTerminals.Exact.SPI.vX 2, .add ChenCapacityTerminals.Exact.SPI.vX ChenCapacityTerminals.Exact.SPI.vX vJ, .aset aL0 ChenCapacityTerminals.Exact.SPI.vX vY]

def splCopy : HS := seqs [.setc ChenCapacityTerminals.Exact.SPI.vONE 1, .mov vLEN vNX, hfor vJ vJC vLEN ChenCapacityTerminals.Exact.SPI.vONE splCpB,
  .setc ChenCapacityTerminals.Exact.SPI.vZ 0, .aset aL0 ChenCapacityTerminals.Exact.SPI.vZ vLEN, .setc vNX 0, .setc vCC 0, .setc vSA 0, .setc vSB 0,
  .setc vOC 0, .sub vOC vOC vLEN]

def splLvStart : HS := seqs [.setc ChenCapacityTerminals.Exact.SPI.vONE 1, .setc ChenCapacityTerminals.Exact.SPI.vZ 0, .aget vLEN aL0 ChenCapacityTerminals.Exact.SPI.vZ, .setc vI 0,
  .aset aL0 ChenCapacityTerminals.Exact.SPI.vONE vI, .sub ChenCapacityTerminals.Exact.SPI.vC vI vLEN]

def splLevel (blk : HS) : HS := seqs [splLvStart, .loop ChenCapacityTerminals.Exact.SPI.vC (splNode blk), splFin blk, splCopy]

def splInit : HS := seqs [.setc ChenCapacityTerminals.Exact.SPI.vONE 1, .setc ChenCapacityTerminals.Exact.SPI.vZ 0, .aset aL0 ChenCapacityTerminals.Exact.SPI.vZ ChenCapacityTerminals.Exact.SPI.vONE, .setc vS 6,
  .aget vY aG vS, .setc ChenCapacityTerminals.Exact.SPI.vX 2, .aset aL0 ChenCapacityTerminals.Exact.SPI.vX vY, .setc vCC 0, .setc vSA 0, .setc vSB 0,
  .setc vNX 0, .setc vOC (-1)]

def batchProg (blk : HS) : HS := seqs [splInit, .loop vOC (splLevel blk)]

def SplSame (A B : ISt) : Prop :=
  B.e = A.e ∧ (∀ x : Fin NV, 56 ≤ x.val → B.v x = A.v x) ∧
  ∀ t : Fin NA, t ≠ aL0 → t ≠ aCN → t ≠ aCI → B.a t = A.a t

theorem spl_same_refl (A : ISt) : SplSame A A := ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem spl_same_trans {A B C : ISt} (h1 : SplSame A B) (h2 : SplSame B C) : SplSame A C :=
  ⟨h2.1.trans h1.1, fun x hx => (h2.2.1 x hx).trans (h1.2.1 x hx),
    fun t a b c => (h2.2.2 t a b c).trans (h1.2.2 t a b c)⟩

theorem spl_same_setv {A B : ISt} (x : Fin NV) (w : ℤ) (hx : x.val < 56) (h : SplSame A B) :
    SplSame A (B.setv x w) := by
  refine ⟨h.1, fun y hy => ?_, h.2.2⟩
  have : y ≠ x := by intro e; subst e; omega
  simp [this, h.2.1 y hy]

theorem spl_same_seta {A B : ISt} (t : Fin NA) (k : ℕ) (w : ℤ) (ht : t = aL0 ∨ t = aCN ∨ t = aCI)
    (h : SplSame A B) : SplSame A (B.seta t k w) := by
  refine ⟨h.1, h.2.1, fun s h1 h2 h3 => ?_⟩
  have : s ≠ t := by rintro rfl; rcases ht with rfl | rfl | rfl <;> contradiction
  funext l
  simp [this, h.2.2 s h1 h2 h3]

theorem spl_same_fp {A B : ISt} (h : SplSame A B) : fpOf B = fpOf A := by
  unfold fpOf; rw [h.2.1 gFP (by decide)]

theorem spl_same_keep {A B : ISt} (h : SplSame A B) : ChenCapacityTerminals.Exact.SPI.Keep A B := by
  refine ⟨(spl_same_fp h).ge, fun t ht => ?_, fun s _ => ?_, h.2.1 gN (by decide),
    h.2.1 gR (by decide), h.2.1 gL (by decide), h.2.1 gD (by decide),
    h.2.2 2 (by decide) (by decide) (by decide), h.2.2 10 (by decide) (by decide) (by decide)⟩
  · rcases ht with rfl | rfl | rfl | rfl <;> exact h.2.2 _ (by decide) (by decide) (by decide)
  · rw [h.2.2 aG (by decide) (by decide) (by decide)]

theorem spl_keep_trans {A B C : ISt} (h1 : ChenCapacityTerminals.Exact.SPI.Keep A B) (h2 : ChenCapacityTerminals.Exact.SPI.Keep B C) : ChenCapacityTerminals.Exact.SPI.Keep A C := by
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, h1, i1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, h2, i2⟩ := h2
  refine ⟨a1.trans a2, fun t ht => (b2 t ht).trans (b1 t ht), fun s hs => (c2 s hs).trans (c1 s hs),
    d2.trans d1, e2.trans e1, f2.trans f1, g2.trans g1, h2.trans h1, i2.trans i1⟩

theorem spl_keep_GpAt {A B : ISt} {G : IntegerInput} {r : ℕ} (h : ChenCapacityTerminals.Exact.SPI.Keep A B) (hg : GpAt A G r) :
    GpAt B G r := by
  obtain ⟨-, ha, hs, hn', hr', -, -⟩ := h
  obtain ⟨hn, hr, hm, hM, htc, hns, hd0, hL0, harc, hmass⟩ := hg
  have eT := ha aPT (by simp); have eH := ha aPH (by simp)
  have eC := ha aPC (by simp); have eM := ha aMA (by simp)
  refine ⟨by rw [hn']; exact hn, by rw [hr']; exact hr, by rw [hs _ (by decide)]; exact hm,
    by rw [hs _ (by decide)]; exact hM, by rw [hs _ (by decide)]; exact htc,
    by rw [hs _ (by decide)]; exact hns, by rw [hs _ (by decide)]; exact hd0,
    by rw [hs _ (by decide)]; exact hL0, fun j hj => ?_, fun v hv => ?_⟩
  · rw [eT, eH, eC]; exact harc j hj
  · rw [eM]; exact hmass v hv

theorem spl_same_Fresh {A B : ISt} (h : SplSame A B) (hf : Fresh A) : Fresh B := by
  refine ⟨by rw [h.2.1 gFP (by decide)]; exact hf.1, fun j hj => ?_⟩
  rw [spl_same_fp h] at hj; rw [h.1]; exact hf.2 j hj

theorem spl_same_IncAt {A B : ISt} {c : ℕ × List ℕ} (h : SplSame A B) (hi : IncAt A c) :
    IncAt B c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hi
  rw [IncAt, h.2.1 gBV (by decide), h.2.1 gBL (by decide), h.2.1 gBP (by decide), h.1,
    spl_same_fp h]
  exact ⟨h1, h2, h3, h4, h5⟩

theorem spl_nodeAt_e {A B : ISt} {p X : ℕ} {nd : INode} (he : ∀ j < X, B.e j = A.e j)
    (hp : p + nodeSz nd ≤ X) (h : NodeAtI A p nd) : NodeAtI B p nd := by
  unfold nodeSz at hp
  obtain ⟨hk, hm, hrt, hnj, harc, hJ, hph⟩ := h
  refine ⟨by rw [he _ (by omega)]; exact hk, by rw [he _ (by omega)]; exact hm,
    by rw [he _ (by omega)]; exact hrt, by rw [he _ (by omega)]; exact hnj, fun i hi => ?_,
    fun j hj => by rw [he _ (by omega)]; exact hJ j hj, fun x hx => by rw [he _ (by omega)]; exact hph x hx⟩
  obtain ⟨a1, a2, a3⟩ := harc i hi
  exact ⟨by rw [he _ (by omega)]; exact a1, by rw [he _ (by omega)]; exact a2,
    by rw [he _ (by omega)]; exact a3⟩

theorem spl_nodesAt_tr {A B : ISt} {t : Fin NA} {l : List INode} (hfp : fpOf A ≤ fpOf B)
    (he : ∀ j < fpOf A, B.e j = A.e j) (ha : ∀ i < l.length, B.a t i = A.a t i)
    (h : NodesAt A t l) : NodesAt B t l := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := h i hi
  rw [ha i hi]
  exact ⟨h1, h2.trans hfp, spl_nodeAt_e he h2 h3⟩

theorem spl_compsAt_tr {A B : ISt} {cs : List (INode × ℕ)} (hfp : fpOf A ≤ fpOf B)
    (he : ∀ j < fpOf A, B.e j = A.e j) (ha : ∀ i < cs.length, B.a aCN i = A.a aCN i)
    (hb : ∀ i < cs.length, B.a aCI i = A.a aCI i) (h : CompsAt A cs) : CompsAt B cs := by
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := h i hi
  rw [ha i hi, hb i hi]
  exact ⟨h1, h2.trans hfp, spl_nodeAt_e he h2 h3, h4⟩

def splDN : INode := ⟨0, 0, [], [], []⟩

def L0At (A : ISt) (lvl : List INode) : Prop :=
  A.a aL0 0 = lvl.length ∧ ∀ i < lvl.length, 0 ≤ A.a aL0 (2 + i) ∧
    (A.a aL0 (2 + i)).toNat + nodeSz (lvl.getD i splDN) ≤ fpOf A ∧
    NodeAtI A (A.a aL0 (2 + i)).toNat (lvl.getD i splDN)

theorem spl_L0At_tr {A B : ISt} {lvl : List INode} (hfp : fpOf A ≤ fpOf B)
    (he : ∀ j < fpOf A, B.e j = A.e j) (ha : ∀ k, k ≠ 1 → B.a aL0 k = A.a aL0 k)
    (h : L0At A lvl) : L0At B lvl := by
  refine ⟨by rw [ha 0 (by decide)]; exact h.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 i hi
  rw [ha (2 + i) (by omega)]
  exact ⟨h1, h2.trans hfp, spl_nodeAt_e he h2 h3⟩

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spl_loop_ghost {γ : Type} (hW : 1 ≤ W) (c : Fin NV) (body : HS)
    (Inv : γ → List IntegerQuery → ISt → Prop) (μ : γ → ℕ)
    (hc : ∀ g tr A, Inv g tr A → ChenCapacityTerminals.Exact.SPI.InR W (A.v c))
    (hstep : ∀ g tr A, Inv g tr A → A.v c < 0 → ∃ k,
      XR W O body A k (fun tr' A' => ∃ g', Inv g' (tr ++ tr') A' ∧ μ g' + k + 5 ≤ μ g)) :
    ∀ g tr A, Inv g tr A → XR W O (.loop c body) A (μ g + 5)
      (fun tr' A' => ∃ g', Inv g' (tr ++ tr') A' ∧ ¬ A'.v c < 0) := by
  intro g tr A
  induction hm : μ g using Nat.strong_induction_on generalizing g tr A with
  | _ n ih =>
    intro h
    by_cases hlt : A.v c < 0
    · obtain ⟨k, t1, tr1, A1, E1, ht1, g1, p1, hμ⟩ := hstep g tr A h hlt
      obtain ⟨t2, tr2, A2, E2, ht2, g2, p2, hc2⟩ := ih (μ g1) (by omega) g1 (tr ++ tr1) A1 rfl p1
      exact ⟨t1 + 5 + t2, tr1 ++ tr2, A2, spi_hloopT hW (hc g tr A h) hlt E1 E2, by omega,
        g2, by simpa using p2, hc2⟩
    · exact XR.of_exec (spi_hloopF (hc g tr A h) hlt) (by omega)
        ⟨g, by simpa using h, hlt⟩

theorem spl_valB_mono {G : IntegerInput} {F F' : ℕ} (h : ValB W G F) (hF : F' ≤ F) : ValB W G F' := by
  unfold ValB at *
  refine lt_of_le_of_lt ?_ h
  gcongr

theorem spl_valB_Q {G : IntegerInput} {F : ℕ} (h : ValB W G F) :
    2 ^ 20 * (F + G.n + G.arcs.length + 2) < 2 ^ (W - 1) := by
  unfold ValB at h
  refine lt_of_le_of_lt ?_ h
  have h1 : G.n + G.arcs.length + 2 ≤ (G.n + G.arcs.length + tcap G + 2) ^ 6 := by
    calc G.n + G.arcs.length + 2 ≤ G.n + G.arcs.length + tcap G + 2 := by omega
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h2 : F + G.n + G.arcs.length + 2 ≤ (F + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6 := by
    nlinarith
  rw [mul_assoc]; exact Nat.mul_le_mul_left _ h2

theorem spl_inR {Q : ℕ} (hQ : 2 ^ 20 * Q < 2 ^ (W - 1)) {z : ℤ} (h1 : -(8 * (Q : ℤ)) ≤ z)
    (h2 : z ≤ 8 * Q) : ChenCapacityTerminals.Exact.SPI.InR W z := by
  have : ((2 ^ 20 * Q : ℕ) : ℤ) < ((2 ^ (W - 1) : ℕ) : ℤ) := by exact_mod_cast hQ
  push_cast at this
  constructor <;> omega

theorem spl_lt {Q : ℕ} (hQ : 2 ^ 20 * Q < 2 ^ (W - 1)) {z : ℤ} (h2 : z ≤ 8 * Q) :
    z < 2 ^ (W - 1) := by
  have : ((2 ^ 20 * Q : ℕ) : ℤ) < ((2 ^ (W - 1) : ℕ) : ℤ) := by exact_mod_cast hQ
  push_cast at this
  omega

theorem spl_win {Q : ℕ} (hQ : 2 ^ 20 * Q < 2 ^ (W - 1)) {k : ℕ} (h : k ≤ 8 * Q) (hQ2 : 1 ≤ Q) :
    Win W k := by
  unfold Win; omega

def splNWF (Gp : IntegerInput) (U : ℕ) (nd : INode) : Prop :=
  nd.J ≠ [] ∧ nd.rt < nd.k ∧ nd.k ≤ Gp.n ∧ nd.arcs.length ≤ msz Gp ∧ nd.phi.length = nd.k ∧
      (∀ e ∈ nd.arcs, e.tail < nd.k ∧ e.head < nd.k ∧ e.capacity ≤ tcap Gp) ∧
      (∀ t ∈ nd.J, t < nd.k ∧ t ≠ nd.rt) ∧ nd.J.Nodup ∧ (∀ x ∈ nd.phi, x < Gp.n) ∧
      ∀ c ∈ nodeComps nd, (c.query U).Valid

def splPWF (G : IntegerInput) (U : ℕ) (p : INode × ℕ) : Prop :=
  CompWF G p ∧ (∀ e ∈ p.1.arcs, e.capacity ≤ tcap G) ∧ ((compOf p.1 p.2).query U).Valid

theorem spl_pwf {G : IntegerInput} {r U : ℕ} {nd : INode} (h : splNWF (prepG G r) U nd)
    {p : INode × ℕ} (hp : p ∈ splKinds nd) : splPWF G U p := by
  obtain ⟨hJ, hrt, hk, hm, hph, harc, hJt, hnd, hphi, hv⟩ := h
  have hmsz : msz (prepG G r) ≤ msz G := by
    unfold msz prepG; have := spl_prep_len G r; simp only; omega
  have htc := SPP.spp_tcap G r
  have hval : ((compOf p.1 p.2).query U).Valid := by
    apply hv
    rw [← spl_kinds_comps]
    exact List.mem_map.2 ⟨p, hp, rfl⟩
  have hJ1 : 1 ≤ nd.J.length := List.length_pos_iff.2 hJ
  unfold splKinds at hp
  split_ifs at hp with hl
  · simp at hp; subst hp
    have hJe : nd.J.length = 1 := by omega
    refine ⟨⟨Or.inl ⟨rfl, hJe⟩, hrt, hk, hm.trans hmsz, hph, fun e he => ⟨(harc e he).1,
      (harc e he).2.1⟩, hJt, hnd, hphi⟩, fun e he => (harc e he).2.2.trans htc, hval⟩
  · have hp' : p.1 = nd ∧ (p.2 = 1 ∨ p.2 = 2) := by
      simp at hp; rcases hp with rfl | rfl <;> simp
    obtain ⟨e1, e2⟩ := hp'
    obtain ⟨n1, n2⟩ := p
    simp only at e1 e2 hval ⊢
    subst e1
    refine ⟨⟨Or.inr ⟨e2, show 2 ≤ n1.J.length by omega⟩, hrt, hk, hm.trans hmsz, hph, fun e he => ⟨(harc e he).1,
      (harc e he).2.1⟩, hJt, hnd, hphi⟩, fun e he => (harc e he).2.2.trans htc, hval⟩

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def SplKV (A B : ISt) : Prop :=
  B.a = A.a ∧ B.e = A.e ∧ (∀ x : Fin NV, 56 ≤ x.val → B.v x = A.v x) ∧
    B.v vCC = A.v vCC ∧ B.v vSA = A.v vSA ∧ B.v vSB = A.v vSB ∧ B.v vNX = A.v vNX

theorem spl_kv_refl (A : ISt) : SplKV A A := ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem spl_kv_trans {A B C : ISt} (h1 : SplKV A B) (h2 : SplKV B C) : SplKV A C :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun x hx => (h2.2.2.1 x hx).trans (h1.2.2.1 x hx),
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

theorem spl_kv_same {A B : ISt} (h : SplKV A B) : SplSame A B :=
  ⟨h.2.1, h.2.2.1, fun t _ _ _ => by rw [h.1]⟩

theorem spl_kv_setv {A B : ISt} (x : Fin NV) (w : ℤ) (hx : x.val < 56) (h1 : x ≠ vCC)
    (h2 : x ≠ vSA) (h3 : x ≠ vSB) (h4 : x ≠ vNX) (h : SplKV A B) : SplKV A (B.setv x w) := by
  obtain ⟨a, e, v, c1, c2, c3, c4⟩ := h
  refine ⟨a, e, fun y hy => ?_, ?_, ?_, ?_, ?_⟩
  · have : y ≠ x := by intro q; subst q; omega
    simp [this, v y hy]
  · simp [h1.symm, c1]
  · simp [h2.symm, c2]
  · simp [h3.symm, c3]
  · simp [h4.symm, c4]

theorem spl_rl (hW : 1 ≤ W) {Q : ℕ} (hQ : 2 ^ 20 * Q < 2 ^ (W - 1)) (hQ1 : 1 ≤ Q)
    {G : IntegerInput} {r : ℕ} (A : ISt) (lvl : List INode) (i : ℕ)
    (hL : L0At A lvl) (hi : i < lvl.length) (hai : A.a aL0 1 = i) (hg : GpAt A G r)
    (hfp : fpOf A ≤ Q) (hlen : lvl.length ≤ Q) :
    XR W O splRL A (wcostI splRL) (fun tr B => tr = [] ∧ SplKV A B ∧ B.v ChenCapacityTerminals.Exact.SPI.vONE = 1 ∧
      B.v vLEN = lvl.length ∧ B.v vI = i ∧ B.v vP = A.a aL0 (2 + i) ∧
      B.v ChenCapacityTerminals.Exact.SPI.vK = (lvl.getD i splDN).k ∧ B.v vM = (lvl.getD i splDN).arcs.length ∧
      B.v vNJ = (lvl.getD i splDN).J.length ∧ B.v vMB = msz (prepG G r)) := by
  obtain ⟨hp0, hpsz, hnd⟩ := hL.2 i hi
  set nd := lvl.getD i splDN
  set p := A.a aL0 (2 + i) with hpdef
  have hpn : p = ((p.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hp0).symm
  have hsz : nodeSz nd = 5 + 3 * nd.arcs.length + nd.J.length + nd.k := rfl
  have hk := hnd.hk; have hm := hnd.hm; have hnj := hnd.hnj
  have hMS := hg.hM
  refine XR.mono (spi_wp_ok hW splRL _ A ?_) le_rfl (fun tr B h => h)
  simp only [splRL, seqs, wpI]
  simp only [ISt.setv_v, ISt.setv_a, ISt.setv_e, ChenCapacityTerminals.Exact.SPI.vONE, ChenCapacityTerminals.Exact.SPI.vZ, vLEN, vI, ChenCapacityTerminals.Exact.SPI.vX, vP, ChenCapacityTerminals.Exact.SPI.vK, vY, vM, vNJ, vS,
    vMB, Fin.reduceEq, if_true, if_false, Fin.isValue]
  have e2 : ((2 : ℤ) + (i : ℤ)).toNat = 2 + i := by omega
  have e3 : (p + 1).toNat = p.toNat + 1 := by omega
  have e4 : (3 * (nd.arcs.length : ℤ) + p + 4).toNat = p.toNat + 4 + 3 * nd.arcs.length := by omega
  simp only [hai, e2, ← hpdef, hm, hk, e3, e4, hnj, Int.toNat_zero, Int.toNat_one]
  have hb : p.toNat + 5 + 3 * nd.arcs.length ≤ Q := by omega
  refine ⟨le_rfl, spl_win hQ (by omega) hQ1, by norm_num, spl_win hQ (by omega) hQ1, by omega,
    spl_win hQ (by omega) hQ1, hp0, spl_lt hQ (by omega), by omega, spl_lt hQ (by omega), by omega,
    spl_lt hQ (by omega), by norm_num, spl_win hQ (by omega) hQ1, ?_, trivial, hL.1, trivial,
    trivial, trivial, trivial, trivial, by simpa [sMS] using hMS⟩
  repeat (apply spl_kv_setv _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
  exact spl_kv_refl A

def splHVc (nj : ℕ) : ℕ := cC 0 + (cC 1 + (1 + (nj * 8 + 5 + 0)))

theorem spl_hv (hW : 1 ≤ W) {Q : ℕ} (hQ : 2 ^ 20 * Q < 2 ^ (W - 1)) (A : ISt) (nj : ℕ)
    (hone : A.v ChenCapacityTerminals.Exact.SPI.vONE = 1) (hnj : A.v vNJ = nj) (hnjQ : nj ≤ Q) (hQ1 : 1 ≤ Q) :
    XR W O splHV A (splHVc nj) (fun tr B => tr = [] ∧ B.v ChenCapacityTerminals.Exact.SPI.vH = ((nj / 2 : ℕ) : ℤ) ∧ B.a = A.a ∧
      B.e = A.e ∧ ∀ x, x ≠ ChenCapacityTerminals.Exact.SPI.vH → x ≠ vHC → B.v x = A.v x) := by
  let Inv : List IntegerQuery → ISt → Prop := fun tr B => tr = [] ∧ ∃ h : ℕ, h ≤ nj / 2 ∧
    B.v ChenCapacityTerminals.Exact.SPI.vH = h ∧ B.v vHC = 1 - nj + 2 * h ∧ B.a = A.a ∧ B.e = A.e ∧
    ∀ x, x ≠ ChenCapacityTerminals.Exact.SPI.vH → x ≠ vHC → B.v x = A.v x
  have hloop := spi_loop_while (O := O) hW vHC splHVb Inv (fun B => nj / 2 - (B.v ChenCapacityTerminals.Exact.SPI.vH).toNat) 3
    (fun tr B h => by
      obtain ⟨-, h, hh, -, hc, -⟩ := h
      exact spl_inR hQ (z := B.v vHC) (by rw [hc]; omega) (by rw [hc]; omega))
    (fun tr B hB hlt => by
      obtain ⟨rfl, h, hh, hvH, hc, ha, he, hx⟩ := hB
      have hone' : B.v ChenCapacityTerminals.Exact.SPI.vONE = 1 := by rw [hx ChenCapacityTerminals.Exact.SPI.vONE (by decide) (by decide)]; exact hone
      have hw := spi_wp_ok (O := O) hW splHVb (fun B' => Inv [] B' ∧
        nj / 2 - (B'.v ChenCapacityTerminals.Exact.SPI.vH).toNat < nj / 2 - (B.v ChenCapacityTerminals.Exact.SPI.vH).toNat) B ?_
      · refine XR.mono hw (by rfl) (fun tr B' p => ?_)
        obtain ⟨rfl, p1, p2⟩ := p
        exact ⟨p1, p2⟩
      have hlt' : h + 1 ≤ nj / 2 := by rw [hc] at hlt; omega
      simp only [ChenCapacityTerminals.Exact.SPI.vH, vHC, ChenCapacityTerminals.Exact.SPI.vONE] at hvH hc hone' hx
      simp only [splHVb, seqs, wpI, ISt.setv_v, ISt.setv_e, ChenCapacityTerminals.Exact.SPI.vH, vHC, ChenCapacityTerminals.Exact.SPI.vONE,
        Fin.reduceEq, if_true, if_false, Fin.isValue, hvH, hc, hone']
      refine ⟨⟨rfl, h + 1, hlt', ?_, ?_, ha, he, fun x h1 h2 => ?_⟩, ?_⟩
      · simp [ChenCapacityTerminals.Exact.SPI.vH, vHC]
      · simp [ChenCapacityTerminals.Exact.SPI.vH, vHC]; ring
      · simp only [ChenCapacityTerminals.Exact.SPI.vH, vHC] at h1 h2
        simp only [ISt.setv_v, if_neg h1, if_neg h2]
        exact hx x h1 h2
      · have : ((h : ℤ) + 1).toNat = h + 1 := by omega
        simp [ChenCapacityTerminals.Exact.SPI.vH, vHC, hvH, this]; omega)
  refine XR.seqs_cons0 (spi_setc ChenCapacityTerminals.Exact.SPI.vH 0 A) (fun A1 hA1 => ?_)
  refine XR.seqs_cons0 (spi_setc vHC 1 A1) (fun A2 hA2 => ?_)
  refine XR.seqs_cons0 (spi_sub vHC vHC vNJ A2) (fun A3 hA3 => ?_)
  have hv3 : A3.v ChenCapacityTerminals.Exact.SPI.vH = 0 := by subst hA1 hA2 hA3; simp [ChenCapacityTerminals.Exact.SPI.vH, vHC]
  have h3 : Inv [] A3 := by
    subst hA1 hA2 hA3
    refine ⟨rfl, 0, Nat.zero_le _, by simp [ChenCapacityTerminals.Exact.SPI.vH, vHC], ?_, by simp, by simp, fun x h1 h2 => ?_⟩
    · have hnj' : A.v 6 = nj := hnj
      simp [ChenCapacityTerminals.Exact.SPI.vH, vHC, vNJ, hnj']
    · simp [h1, h2]
  have hl := hloop [] A3 h3
  rw [hv3] at hl
  refine XR.mono (XR.seqs_cons hl (fun tr1 A4 p4 => XR.skip' ?_)) ?_ (fun tr B h => h)
  · obtain ⟨⟨rfl, h, hh, hvH, hc, ha, he, hx⟩, hge⟩ := p4
    have : h = nj / 2 := by rw [hc] at hge; omega
    subst this
    exact ⟨rfl, hvH, ha, he, hx⟩
  · simp; omega

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

def splBlkPost (O : IntegerQuery → IntegerAnswer) (L : ℕ) (cs : List (INode × ℕ))
    (nxt : List INode) (c0 : ℕ × List ℕ) (cB : ℕ) (A : ISt) (tr : List IntegerQuery)
    (A' : ISt) : Prop :=
  tr = (blockOut O (2 * L) (cs.map fun p => compOf p.1 p.2)).trace ∧ ChenCapacityTerminals.Exact.SPI.Keep A A' ∧ Fresh A' ∧
      fpOf A' ≤ fpOf A + cB * splBw (2 * L) cs ∧
      (∀ j < fpOf A, A'.e j = A.e j) ∧ A'.a aA = A.a aA ∧ A'.a aL0 = A.a aL0 ∧
      A'.v gL = A.v gL ∧
      IncAt A' (bestOf c0 (blockOut O (2 * L) (cs.map fun p => compOf p.1 p.2)).cands) ∧
      A'.v vNX = (nxt ++ (blockOut O (2 * L) (cs.map fun p => compOf p.1 p.2)).next).length ∧
      NodesAt A' aL1 (nxt ++ (blockOut O (2 * L) (cs.map fun p => compOf p.1 p.2)).next)

structure SplEnv (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L : ℕ)
    (blk : HS) (cB FPM : ℕ) : Prop where
  hW : 1 ≤ W
  hG : G.Valid
  hr : r < G.n
  hO : LawfulWordOracle O
  hL : 1 ≤ L
  hL2 : L ≤ 2 * tcap G + 1
  hV : ValB W G FPM
  hblk : ∀ (cs : List (INode × ℕ)) (nxt : List INode) (c0 : ℕ × List ℕ) (A : ISt),
    GpAt A G r → Fresh A → A.v gL = L → IncAt A c0 → cs ≠ [] → (∀ p ∈ cs, CompWF G p) →
    CompsAt A cs → (∀ p ∈ cs, ∀ e ∈ p.1.arcs, e.capacity ≤ tcap G) → c0.1 ≤ tcap G →
    nxt.length ≤ fpOf A →
    A.v vCC = cs.length → A.v vNX = nxt.length → NodesAt A aL1 nxt →
    (∀ Q ∈ cs.map (fun p => (compOf p.1 p.2).query (2 * L)), Q.Valid) →
    ValB W G (fpOf A + cB * splBw (2 * L) cs) →
    XR W O blk A (cB * splBw (2 * L) cs) (splBlkPost O L cs nxt c0 cB A)

theorem spl_env_of_block {blk : HS} (hB : BlockSpec blk) : ∃ cB, ∀ W O G r L FPM, 1 ≤ W →
    G.Valid → r < G.n → LawfulWordOracle O → 1 ≤ L → L ≤ 2 * tcap G + 1 → ValB W G FPM →
    SplEnv W O G r L blk cB FPM := by
  obtain ⟨c, hc⟩ := hB
  refine ⟨c, fun W O G r L FPM hW hG hr hO hL hL2 hV => ⟨hW, hG, hr, hO, hL, hL2, hV, ?_⟩⟩
  intro cs nxt c0 A h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact hc W O G r L cs nxt c0 A hG hr hO h1 h2 h3 hL h4 h5 h6 h7 h8 hL2 h9 h10 h11 h12 h13 h14 h15

def splNb (U nB mB : ℕ) (s : SplG) (x : INode × ℕ) : List (List (INode × ℕ)) :=
  if nB ≤ s.a + (splSz U x).1 ∨ mB ≤ s.b + (splSz U x).2 then [(x :: s.cur).reverse] else []

theorem spl_step_done (U nB mB : ℕ) (s : SplG) (x : INode × ℕ) :
    (splStep U nB mB s x).done = s.done ++ splNb U nB mB s x := by
  unfold splStep splNb; split_ifs <;> simp

theorem spl_step_pg (U nB mB : ℕ) (s : SplG) (x : INode × ℕ) (xs : List (INode × ℕ)) :
    packGo (splSz U) nB mB (x :: xs) s.cur s.a s.b = splNb U nB mB s x ++
      packGo (splSz U) nB mB xs (splStep U nB mB s x).cur (splStep U nB mB s x).a
        (splStep U nB mB s x).b := by
  unfold splStep splNb; simp only [packGo]; split_ifs <;> simp

theorem spl_getD_snoc {α : Type} (l : List α) (x d : α) (i : ℕ) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_append_right (by omega)]
    have : i - l.length ≠ 0 := by omega
    simp [List.getElem?_cons, this]

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spl_sz_le (U : ℕ) (x : INode × ℕ) :
    (splSz U x).1 ≤ nodeSz x.1 + 1 ∧ (splSz U x).2 ≤ nodeSz x.1 := by
  rcases x with ⟨nd, i⟩
  simp only [splSz, splC, compOf, nodeSz]
  split_ifs <;> simp [Comp.query, leafQI, encQI, qsz, INode.net, halfL, halfR] <;> omega

def SplPreP (A : ISt) (x : INode × ℕ) (s : SplG) (U nB mB : ℕ) (B : ISt) : Prop :=
  SplSame A B ∧ B.a aL0 = A.a aL0 ∧ B.a aL1 = A.a aL1 ∧
  (∀ i, i ≠ s.cur.length → B.a aCN i = A.a aCN i ∧ B.a aCI i = A.a aCI i) ∧
  B.a aCN s.cur.length = A.v vP ∧ B.a aCI s.cur.length = x.2 ∧
  B.v vCC = s.cur.length + 1 ∧ B.v vSA = s.a + (splSz U x).1 ∧ B.v vSB = s.b + (splSz U x).2 ∧
  B.v vNX = A.v vNX ∧ ChenCapacityTerminals.Exact.SPI.InR W (B.v ChenCapacityTerminals.Exact.SPI.vF) ∧
  (B.v ChenCapacityTerminals.Exact.SPI.vF < 0 ↔ nB ≤ s.a + (splSz U x).1 ∨ mB ≤ s.b + (splSz U x).2)

theorem spl_pre (hW : 1 ≤ W) {Q : ℕ} (hQ : 2 ^ 20 * Q < 2 ^ (W - 1)) (hQ1 : 1 ≤ Q)
    (A : ISt) (x : INode × ℕ) (s : SplG) (U nB mB : ℕ)
    (hKD : A.v vKD = x.2) (hSN : A.v vSN = (splSz U x).1) (hSM : A.v vSM = (splSz U x).2)
    (hSA : A.v vSA = s.a) (hSB : A.v vSB = s.b) (hCC : A.v vCC = s.cur.length)
    (hMB : A.v vMB = mB) (hN : A.v gN = nB) (hONE : A.v ChenCapacityTerminals.Exact.SPI.vONE = 1)
    (hb : s.a + (splSz U x).1 + s.b + (splSz U x).2 + nB + mB + s.cur.length ≤ Q) :
    XR W O splPre A (wcostI splPre) (fun tr B => tr = [] ∧ SplPreP (W := W) A x s U nB mB B) := by
  refine spi_wp_ok hW splPre _ A ?_
  have hW' : Win W s.cur.length := spl_win hQ (by omega) hQ1
  have hKD' : A.v 21 = x.2 := hKD
  have hSN' : A.v 22 = (splSz U x).1 := hSN
  have hSM' : A.v 23 = (splSz U x).2 := hSM
  have hSA' : A.v 7 = s.a := hSA
  have hSB' : A.v 8 = s.b := hSB
  have hCC' : A.v 50 = s.cur.length := hCC
  have hMB' : A.v 9 = mB := hMB
  have hN' : A.v 57 = nB := hN
  have hONE' : A.v 0 = 1 := hONE
  have hcn : (s.cur.length : ℤ).toNat = s.cur.length := by simp
  simp only [splPre, splTest, seqs, wpI, ISt.setv_v, ISt.seta_v, ChenCapacityTerminals.Exact.SPI.vX, vCC, vSA, vSB, vT1,
    vT2, ChenCapacityTerminals.Exact.SPI.vF, ChenCapacityTerminals.Exact.SPI.vONE, vSN, vSM, vKD, vP, vMB, gN, Fin.reduceEq, if_true, if_false, Fin.isValue]
  simp only [hCC', hSA', hSB', hONE', hSN', hSM', hKD', hMB', hN', hcn]
  have hi1 : ChenCapacityTerminals.Exact.SPI.InR W (s.a + (splSz U x).1 - nB : ℤ) := spl_inR hQ (by omega) (by omega)
  have hi2 : ChenCapacityTerminals.Exact.SPI.InR W (s.b + (splSz U x).2 - mB : ℤ) := spl_inR hQ (by omega) (by omega)
  have hp1 : ChenCapacityTerminals.Exact.SPI.InR W (1 : ℤ) := spl_inR hQ (by omega) (by omega)
  have hm1 : ChenCapacityTerminals.Exact.SPI.InR W (-1 : ℤ) := spl_inR hQ (by omega) (by omega)
  refine ⟨by omega, hW', by omega, hW', hi1, fun h1 => ⟨hi2, fun h2 => ?_, fun h2 => ?_⟩, fun h1 => ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat (first | apply spl_same_setv _ _ (by decide) | apply spl_same_seta _ _ _ (by decide))
      exact spl_same_refl A
    · funext l; simp [aL0, aCN, aCI]
    · funext l; simp [aL1, aCN, aCI]
    · intro i hi; simp [aCN, aCI, hi]
    · simp [aCN, aCI]; rfl
    · simp [aCN, aCI]
    · simp [vCC]
    · simp [vSA]
    · simp [vSB]
    · simp [vNX]
    · simpa [ChenCapacityTerminals.Exact.SPI.vF]
    · simp only [ISt.setv_v, ChenCapacityTerminals.Exact.SPI.vF, if_true]; omega

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spl_same_GpAt {A B : ISt} {G : IntegerInput} {r : ℕ} (h : SplSame A B) (hg : GpAt A G r) :
    GpAt B G r := spl_keep_GpAt (spl_same_keep h) hg

def splQB (G : IntegerInput) (F : ℕ) : ℕ := 32 * (F + G.n + G.arcs.length + 2)

theorem spl_valB_Q32 {G : IntegerInput} {F : ℕ} (h : ValB W G F) :
    2 ^ 20 * splQB G F < 2 ^ (W - 1) := by
  unfold ValB at h
  refine lt_of_le_of_lt ?_ h
  unfold splQB
  set N := G.n + G.arcs.length + tcap G + 2
  have h1 : 32 ≤ N ^ 5 := by
    have : 2 ≤ N := by omega
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ N ^ 5 := Nat.pow_le_pow_left this 5
  have h2 : 32 * (F + G.n + G.arcs.length + 2) ≤ (F + 1) * N ^ 6 := by
    have : F + G.n + G.arcs.length + 2 ≤ (F + 1) * N := by
      have : G.n + G.arcs.length + 2 ≤ N := by omega
      nlinarith
    calc 32 * (F + G.n + G.arcs.length + 2) ≤ 32 * ((F + 1) * N) := Nat.mul_le_mul_left _ this
      _ ≤ N ^ 5 * ((F + 1) * N) := Nat.mul_le_mul_right _ h1
      _ = (F + 1) * N ^ 6 := by ring
  rw [mul_assoc]; exact Nat.mul_le_mul_left _ h2

theorem spl_msz_le (G : IntegerInput) (r : ℕ) : msz (prepG G r) ≤ G.n + G.arcs.length := by
  unfold msz prepG; have := spl_prep_len G r; simp only; omega

def SplPost (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L cB F : ℕ) (A : ISt)
    (nxt : List INode) (cb : ℕ × List ℕ) (s : SplG) (nb : List (List (INode × ℕ)))
    (xs : List (INode × ℕ)) (tr : List IntegerQuery) (B : ISt) : Prop :=
  tr = splTr O (2 * L) nb ∧ B.v vCC = s.cur.length ∧ B.v vSA = s.a ∧ B.v vSB = s.b ∧
  CompsAt B s.cur.reverse ∧ B.v vNX = (nxt ++ splNx O (2 * L) nb).length ∧
  NodesAt B aL1 (nxt ++ splNx O (2 * L) nb) ∧ IncAt B (bestOf cb (splCa O (2 * L) nb)) ∧
  GpAt B G r ∧ Fresh B ∧ B.v gL = L ∧ ChenCapacityTerminals.Exact.SPI.Keep A B ∧ (∀ j < fpOf A, B.e j = A.e j) ∧
  B.a aA = A.a aA ∧ B.a aL0 = A.a aL0 ∧
  fpOf B + cB * ((packGo (splSz (2 * L)) G.n (msz (prepG G r)) xs s.cur s.a s.b).map
    (splBw (2 * L))).sum ≤ F

theorem spl_comps_snoc {A B : ISt} {x : INode × ℕ} {s : SplG} {U nB mB : ℕ}
    (hP : SplPreP (W := W) A x s U nB mB B) (hcomps : CompsAt A s.cur.reverse)
    (hp0 : 0 ≤ A.v vP) (hpsz : (A.v vP).toNat + nodeSz x.1 ≤ fpOf A)
    (hnd : NodeAtI A (A.v vP).toNat x.1) : CompsAt B (s.cur.reverse ++ [x]) := by
  obtain ⟨hS, -, -, hoth, hcn, hci, -⟩ := hP
  have hfp := spl_same_fp hS
  have he : ∀ j < fpOf A, B.e j = A.e j := fun j _ => by rw [hS.1]
  intro i hi
  simp only [List.length_append, List.length_reverse, List.length_singleton] at hi
  rw [spl_getD_snoc]
  simp only [List.length_reverse]
  by_cases h : i < s.cur.length
  · rw [if_pos h]
    obtain ⟨a1, a2, a3, a4⟩ := hcomps i (by simpa using h)
    obtain ⟨o1, o2⟩ := hoth i (by omega)
    rw [o1, o2, hfp]
    exact ⟨a1, a2, spl_nodeAt_e he a2 a3, a4⟩
  · have : i = s.cur.length := by omega
    subst this
    rw [if_neg h, if_pos rfl, hcn, hci, hfp]
    exact ⟨hp0, hpsz, spl_nodeAt_e he hpsz hnd, rfl⟩

def splPC : ℕ := wcostI splPre + 5 + wcostI (seqs [.setc vCC 0, .setc vSA 0, .setc vSB 0])
theorem spl_proc {G : IntegerInput} {r L : ℕ} {blk : HS} {cB FPM : ℕ}
    (E : SplEnv W O G r L blk cB FPM) (A : ISt) (x : INode × ℕ) (xs : List (INode × ℕ))
    (s : SplG) (nxt : List INode) (cb : ℕ × List ℕ) (F : ℕ)
    (hgp : GpAt A G r) (hfr : Fresh A) (hgL : A.v gL = L)
    (hx : splPWF G (2 * L) x) (hcur : ∀ p ∈ s.cur, splPWF G (2 * L) p)
    (hp0 : 0 ≤ A.v vP) (hpsz : (A.v vP).toNat + nodeSz x.1 ≤ fpOf A)
    (hnd : NodeAtI A (A.v vP).toNat x.1)
    (hKD : A.v vKD = x.2) (hSN : A.v vSN = (splSz (2 * L) x).1)
    (hSM : A.v vSM = (splSz (2 * L) x).2)
    (hSA : A.v vSA = s.a) (hSB : A.v vSB = s.b) (hCC : A.v vCC = s.cur.length)
    (hMB : A.v vMB = msz (prepG G r)) (hONE : A.v ChenCapacityTerminals.Exact.SPI.vONE = 1)
    (hcomps : CompsAt A s.cur.reverse)
    (hNX : A.v vNX = nxt.length) (hnodes : NodesAt A aL1 nxt) (hnxl : nxt.length ≤ fpOf A)
    (hinc : IncAt A cb) (hcb : cb.1 ≤ tcap G)
    (hab : s.a < G.n) (hbb : s.b < msz (prepG G r)) (hcl : s.cur.length ≤ 2 * FPM)
    (hfp : fpOf A + cB * ((packGo (splSz (2 * L)) G.n (msz (prepG G r)) (x :: xs) s.cur s.a
      s.b).map (splBw (2 * L))).sum ≤ F) (hF : F ≤ FPM) :
    XR W O (splProc blk) A
      (splPC + cB * ((splNb (2 * L) G.n (msz (prepG G r)) s x).map (splBw (2 * L))).sum)
      (SplPost O G r L cB F A nxt cb (splStep (2 * L) G.n (msz (prepG G r)) s x)
        (splNb (2 * L) G.n (msz (prepG G r)) s x) xs) := by
  have hW := E.hW
  have hQ := spl_valB_Q32 E.hV
  set U := 2 * L
  set mB := msz (prepG G r)
  have hpg := spl_step_pg U G.n mB s x xs
  rw [hpg, List.map_append, List.sum_append, Nat.mul_add] at hfp
  have hfpA : fpOf A ≤ FPM := by omega
  have hsz := spl_sz_le U x
  have hmB := spl_msz_le G r
  have hbnd : s.a + (splSz U x).1 + s.b + (splSz U x).2 + G.n + mB + s.cur.length ≤ splQB G FPM := by
    unfold splQB; omega
  have hN : A.v gN = (G.n : ℤ) := hgp.hn
  have hpre := spl_pre (O := O) hW hQ (by unfold splQB; omega) A x s U G.n mB hKD hSN hSM hSA hSB hCC
    hMB hN hONE hbnd
  have hpwf : ∀ p ∈ (x :: s.cur).reverse, splPWF G U p := by
    intro p hp; rw [List.mem_reverse] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hx
    · exact hcur p hp
  by_cases hc : G.n ≤ s.a + (splSz U x).1 ∨ mB ≤ s.b + (splSz U x).2
  · have hnb : splNb U G.n mB s x = [(x :: s.cur).reverse] := by unfold splNb; rw [if_pos hc]
    have hst : splStep U G.n mB s x = ⟨[], 0, 0, s.done ++ [(x :: s.cur).reverse]⟩ := by
      unfold splStep; rw [if_pos hc]
    rw [hnb, hst]
    rw [hnb] at hfp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hfp ⊢
    set cs := (x :: s.cur).reverse with hcs
    refine XR.mono (XR.seq (c2 := max (cB * splBw U cs +
      wcostI (seqs [.setc vCC 0, .setc vSA 0, .setc vSB 0])) 0 + 5) hpre (fun tr1 B hB => ?_)) ?_
      (fun tr B h => h)
    · obtain ⟨rfl, hP⟩ := hB
      have hP' := hP
      obtain ⟨hS, hL0, hL1, hoth, hcn, hci, hcc, hsa, hsb, hnx, hinr, hiff⟩ := hP'
      refine XR.ite hW hinr (fun hlt => ?_) (fun hge => absurd (hiff.2 hc) hge)
      have hfpB := spl_same_fp hS
      have hcsB : CompsAt B cs := by
        rw [hcs, List.reverse_cons]; exact spl_comps_snoc hP hcomps hp0 hpsz hnd
      have hgpB := spl_same_GpAt hS hgp
      have hvb : fpOf B + cB * splBw U cs ≤ FPM := by
        rw [hfpB]; generalize cB * splBw U cs = X at hfp ⊢; omega
      have hblk := E.hblk cs nxt cb B hgpB (spl_same_Fresh hS hfr)
        (by rw [hS.2.1 gL (by decide)]; exact hgL) (spl_same_IncAt hS hinc)
        (by simp [hcs]) (fun p hp => (hpwf p hp).1) hcsB (fun p hp => (hpwf p hp).2.1) hcb
        (by rw [hfpB]; exact hnxl) (by rw [hcc]; simp [hcs]) (by rw [hnx, hNX])
        (spl_nodesAt_tr (by rw [hfpB]) (fun j _ => by rw [hS.1]) (fun i _ => by rw [hL1]) hnodes)
        (fun Q hQ => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hQ
          exact (hpwf p hp).2.2)
        (spl_valB_mono E.hV hvb)
      refine XR.seqs_cons hblk (fun tr2 B2 hpost => ?_)
      obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := hpost
      refine XR.mono (spi_wp_ok hW (seqs [.setc vCC 0, .setc vSA 0, .setc vSB 0])
        (fun B3 => B3 = ((B2.setv vCC 0).setv vSA 0).setv vSB 0) B2 (by simp [seqs, wpI])) le_rfl (fun tr3 B3 h3 => ?_)
      obtain ⟨rfl, rfl⟩ := h3
      have hS3 : SplSame B2 (((B2.setv vCC 0).setv vSA 0).setv vSB 0) :=
        spl_same_setv _ _ (by decide) (spl_same_setv _ _ (by decide)
          (spl_same_setv _ _ (by decide) (spl_same_refl B2)))
      have hfp3 := spl_same_fp hS3
      have hK : ChenCapacityTerminals.Exact.SPI.Keep A B := spl_same_keep hS
      refine ⟨?_, by simp [vCC, vSA, vSB], by simp [vCC, vSA, vSB], by simp [vCC, vSA, vSB],
        fun i hi => by simp at hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [q1, List.append_nil, spl_tr_single]; rfl
      · simp only [ISt.setv_v, vCC, vSA, vSB, vNX, Fin.reduceEq, if_false, Fin.isValue]
        rw [spl_nx_single]; exact q10
      · rw [spl_nx_single]
        exact spl_nodesAt_tr hfp3.ge (fun j _ => by rw [hS3.1]) (fun i _ => rfl) q11
      · rw [spl_ca_single]; exact spl_same_IncAt hS3 q9
      · exact spl_same_GpAt hS3 (spl_keep_GpAt q2 hgpB)
      · exact spl_same_Fresh hS3 q3
      · rw [hS3.2.1 gL (by decide), q8, hS.2.1 gL (by decide), hgL]
      · exact spl_keep_trans hK (spl_keep_trans q2 (spl_same_keep hS3))
      · intro j hj; rw [hS3.1, q5 j (by rw [hfpB]; exact hj), hS.1]
      · rw [hS3.2.2 aA (by decide) (by decide) (by decide), q6, hS.2.2 aA (by decide) (by decide)
          (by decide)]
      · simp only [ISt.setv_a]; rw [q7, hL0]
      · rw [hfp3]
        rw [hst] at hfp
        simp only at hfp ⊢
        rw [hfpB] at q4
        generalize cB * splBw U cs = X at hfp q4
        show fpOf B2 + cB * (List.map (splBw U) (packGo (splSz U) G.n mB xs [] 0 0)).sum ≤ F
        omega
    · unfold splPC; simp only [Nat.max_def]; split_ifs <;> omega
  · have hnb : splNb U G.n mB s x = [] := by unfold splNb; rw [if_neg hc]
    have hst : splStep U G.n mB s x = ⟨x :: s.cur, s.a + (splSz U x).1, s.b + (splSz U x).2,
        s.done⟩ := by unfold splStep; rw [if_neg hc]
    rw [hnb, hst]
    rw [hnb, hst] at hfp
    simp only [List.map_nil, List.sum_nil, mul_zero, zero_add, add_zero] at hfp ⊢
    refine XR.mono (XR.seq (c2 := max 0 0 + 5) hpre (fun tr1 B hB => ?_)) ?_ (fun tr B h => h)
    · obtain ⟨rfl, hP⟩ := hB
      have hP' := hP
      obtain ⟨hS, hL0, hL1, hoth, hcn, hci, hcc, hsa, hsb, hnx, hinr, hiff⟩ := hP'
      refine XR.ite hW hinr (fun hlt => absurd (hiff.1 hlt) hc) (fun hge => XR.skip' ?_)
      have hfpB := spl_same_fp hS
      refine ⟨by simp [splTr], by rw [hcc]; simp, hsa, hsb, ?_, ?_, ?_, ?_, spl_same_GpAt hS hgp,
        spl_same_Fresh hS hfr, by rw [hS.2.1 gL (by decide), hgL], spl_same_keep hS,
        fun j _ => by rw [hS.1], hS.2.2 aA (by decide) (by decide) (by decide), hL0, ?_⟩
      · rw [List.reverse_cons]; exact spl_comps_snoc hP hcomps hp0 hpsz hnd
      · simp [hnx, hNX]
      · simpa using spl_nodesAt_tr (by rw [hfpB]) (fun j _ => by rw [hS.1]) (fun i _ => by rw [hL1])
          hnodes
      · simpa [bestOf] using spl_same_IncAt hS hinc
      · rw [hfpB]; exact hfp
    · unfold splPC; simp only [Nat.max_def]; split_ifs <;> omega

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spl_keep_refl (A : ISt) : ChenCapacityTerminals.Exact.SPI.Keep A A := spl_same_keep (spl_same_refl A)

theorem spl_kv_post {G : IntegerInput} {r L cB F : ℕ} {A B C : ISt} {nxt : List INode}
    {cb : ℕ × List ℕ} {s : SplG} {nb : List (List (INode × ℕ))} {xs : List (INode × ℕ)}
    {tr : List IntegerQuery} (hkv : SplKV A B) (h : SplPost O G r L cB F B nxt cb s nb xs tr C) :
    SplPost O G r L cB F A nxt cb s nb xs tr C := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  have hS := spl_kv_same hkv
  have hfp := spl_same_fp hS
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, spl_keep_trans (spl_same_keep hS) h12,
    fun j hj => by rw [h13 j (by rw [hfp]; exact hj), hS.1], by rw [h14, hkv.1],
    by rw [h15, hkv.1], h16⟩

theorem spl_post_kv {G : IntegerInput} {r L cB F : ℕ} {A B C : ISt} {nxt : List INode}
    {cb : ℕ × List ℕ} {s : SplG} {nb : List (List (INode × ℕ))} {xs : List (INode × ℕ)}
    {tr : List IntegerQuery} (h : SplPost O G r L cB F A nxt cb s nb xs tr B) (hkv : SplKV B C) :
    SplPost O G r L cB F A nxt cb s nb xs tr C := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  obtain ⟨ka, ke, kv, k1, k2, k3, k4⟩ := hkv
  have hS := spl_kv_same ⟨ka, ke, kv, k1, k2, k3, k4⟩
  have hfp := spl_same_fp hS
  refine ⟨h1, by rw [k1, h2], by rw [k2, h3], by rw [k3, h4],
    spl_compsAt_tr hfp.ge (fun j _ => by rw [ke]) (fun i _ => by rw [ka]) (fun i _ => by rw [ka]) h5,
    by rw [k4, h6], spl_nodesAt_tr hfp.ge (fun j _ => by rw [ke]) (fun i _ => by rw [ka]) h7,
    spl_same_IncAt hS h8, spl_same_GpAt hS h9, spl_same_Fresh hS h10,
    by rw [kv gL (by decide), h11], spl_keep_trans h12 (spl_same_keep hS),
    fun j hj => by rw [ke, h13 j hj], by rw [ka, h14], by rw [ka, h15], by rw [hfp]; exact h16⟩

theorem spl_post_trans {G : IntegerInput} {r L cB F : ℕ} {A B C : ISt} {nxt : List INode}
    {cb : ℕ × List ℕ} {s1 s2 : SplG} {nb1 nb2 : List (List (INode × ℕ))}
    {xs1 xs2 : List (INode × ℕ)} {tr1 tr2 : List IntegerQuery}
    (h1 : SplPost O G r L cB F A nxt cb s1 nb1 xs1 tr1 B)
    (h2 : SplPost O G r L cB F B (nxt ++ splNx O (2 * L) nb1) (bestOf cb (splCa O (2 * L) nb1))
      s2 nb2 xs2 tr2 C) :
    SplPost O G r L cB F A nxt cb s2 (nb1 ++ nb2) xs2 (tr1 ++ tr2) C := by
  obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, a12, a13, a14, a15, -⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := h2
  refine ⟨by rw [a1, b1, spl_tr_append], b2, b3, b4, b5, by rw [b6, spl_nx_append, List.append_assoc],
    by rw [spl_nx_append, ← List.append_assoc]; exact b7,
    by rw [spl_ca_append, spl_bestOf_append]; exact b8, b9, b10, b11, spl_keep_trans a12 b12,
    fun j hj => by rw [b13 j (lt_of_lt_of_le hj a12.1), a13 j hj], by rw [b14, a14],
    by rw [b15, a15], b16⟩

def splNbs (U nB mB : ℕ) : SplG → List (INode × ℕ) → List (List (INode × ℕ))
  | _, [] => []
  | s, x :: xs => splNb U nB mB s x ++ splNbs U nB mB (splStep U nB mB s x) xs

theorem spl_fold_done (U nB mB : ℕ) (xs : List (INode × ℕ)) (s : SplG) :
    (xs.foldl (splStep U nB mB) s).done = s.done ++ splNbs U nB mB s xs := by
  induction xs generalizing s with
  | nil => simp [splNbs]
  | cons x xs ih => simp only [List.foldl_cons, ih, splNbs, spl_step_done, List.append_assoc]

theorem spl_fold_pg (U nB mB : ℕ) (xs ys : List (INode × ℕ)) (s : SplG) :
    packGo (splSz U) nB mB (xs ++ ys) s.cur s.a s.b = splNbs U nB mB s xs ++
      packGo (splSz U) nB mB ys (xs.foldl (splStep U nB mB) s).cur
        (xs.foldl (splStep U nB mB) s).a (xs.foldl (splStep U nB mB) s).b := by
  induction xs generalizing s with
  | nil => simp [splNbs]
  | cons x xs ih =>
    rw [List.cons_append, spl_step_pg, ih]
    simp [splNbs, List.append_assoc]

theorem spl_step_inv (U nB mB : ℕ) (h1 : 1 ≤ nB) (h2 : 1 ≤ mB) (s : SplG) (x : INode × ℕ)
    (P : INode × ℕ → Prop) (hx : P x) (hs : ∀ p ∈ s.cur, P p) (ha : s.a < nB) (hb : s.b < mB) :
    (∀ p ∈ (splStep U nB mB s x).cur, P p) ∧ (splStep U nB mB s x).a < nB ∧
      (splStep U nB mB s x).b < mB ∧ (splStep U nB mB s x).cur.length ≤ s.cur.length + 1 := by
  unfold splStep
  split_ifs with h
  · exact ⟨fun p hp => by simp at hp, by simp only; omega, by simp only; omega, by simp⟩
  · push Not at h
    refine ⟨fun p hp => ?_, h.1, h.2, by simp⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hx
    · exact hs p hp

theorem spl_drop_cons {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.drop i = l.getD i d :: l.drop (i + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.drop_eq_getElem_cons hi

theorem spl_pairs_drop (l : List INode) (i : ℕ) (hi : i < l.length) :
    splPairs (l.drop i) = splKinds (l.getD i splDN) ++ splPairs (l.drop (i + 1)) := by
  rw [spl_drop_cons l i splDN hi]; simp [splPairs]

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spl_proc_post {G : IntegerInput} {r L : ℕ} {blk : HS} {cB FPM : ℕ}
    (E : SplEnv W O G r L blk cB FPM) {A C D : ISt} {nxt : List INode} {cb : ℕ × List ℕ}
    {s : SplG} {nb : List (List (INode × ℕ))} {x : INode × ℕ} {xs : List (INode × ℕ)}
    {tr : List IntegerQuery} {F : ℕ}
    (hpost : SplPost O G r L cB F A nxt cb s nb (x :: xs) tr C) (hkv : SplKV C D)
    (hx : splPWF G (2 * L) x) (hcur : ∀ p ∈ s.cur, splPWF G (2 * L) p)
    (hp0 : 0 ≤ D.v vP) (hpsz : (D.v vP).toNat + nodeSz x.1 ≤ fpOf D)
    (hnd : NodeAtI D (D.v vP).toNat x.1)
    (hKD : D.v vKD = x.2) (hSN : D.v vSN = (splSz (2 * L) x).1)
    (hSM : D.v vSM = (splSz (2 * L) x).2)
    (hMB : D.v vMB = msz (prepG G r)) (hONE : D.v ChenCapacityTerminals.Exact.SPI.vONE = 1)
    (hnxl : (nxt ++ splNx O (2 * L) nb).length ≤ fpOf D)
    (hcb : (bestOf cb (splCa O (2 * L) nb)).1 ≤ tcap G)
    (hab : s.a < G.n) (hbb : s.b < msz (prepG G r)) (hcl : s.cur.length ≤ 2 * FPM)
    (hF : F ≤ FPM) :
    XR W O (splProc blk) D
      (splPC + cB * ((splNb (2 * L) G.n (msz (prepG G r)) s x).map (splBw (2 * L))).sum)
      (fun tr' B => SplPost O G r L cB F A nxt cb (splStep (2 * L) G.n (msz (prepG G r)) s x)
        (nb ++ splNb (2 * L) G.n (msz (prepG G r)) s x) xs (tr ++ tr') B) := by
  have hpD := spl_post_kv hpost hkv
  have hpD' := hpD
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -, -, -, h16⟩ := hpD'
  refine XR.mono (spl_proc E D x xs s (nxt ++ splNx O (2 * L) nb) (bestOf cb (splCa O (2 * L) nb))
    F h9 h10 h11 hx hcur hp0 hpsz hnd hKD hSN hSM h3 h4 h2 hMB hONE h5 h6 h7 hnxl h8 hcb hab hbb hcl
    h16 hF) le_rfl (fun tr' B hB => ?_)
  exact spl_post_trans hpD hB

def SplVals (B : ISt) (p k m nj mb : ℤ) : Prop :=
  B.v vP = p ∧ B.v ChenCapacityTerminals.Exact.SPI.vK = k ∧ B.v vM = m ∧ B.v vNJ = nj ∧ B.v vMB = mb ∧ B.v ChenCapacityTerminals.Exact.SPI.vONE = 1

def splE1C (nj : ℕ) : ℕ := splHVc nj + (cC 1 + (1 + (1 + 0)))

theorem spl_enc1 (hW : 1 ≤ W) {Q : ℕ} (hQ : 2 ^ 20 * Q < 2 ^ (W - 1)) (hQ1 : 1 ≤ Q) (B : ISt)
    {p k m mb : ℤ} (nj : ℕ) (hv : SplVals B p k m nj mb) (hnj : nj ≤ Q) :
    XR W O splEnc1 B (splE1C nj) (fun tr B' => tr = [] ∧ SplKV B B' ∧ SplVals B' p k m nj mb ∧
      B'.v vKD = 1 ∧ B'.v vSN = k + 1 ∧ B'.v vSM = m + ((nj / 2 : ℕ) : ℤ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  refine XR.seqs_cons (spl_hv hW hQ B nj h6 h4 hnj hQ1) (fun tr1 B1 hB1 => ?_)
  obtain ⟨rfl, hH, ha, he, hx⟩ := hB1
  have hkv1 : SplKV B B1 := by
    refine ⟨ha, he, fun x hx' => hx x (by intro q; subst q; revert hx'; decide)
      (by intro q; subst q; revert hx'; decide), hx _ (by decide) (by decide),
      hx _ (by decide) (by decide), hx _ (by decide) (by decide), hx _ (by decide) (by decide)⟩
  have g : ∀ y, y ≠ ChenCapacityTerminals.Exact.SPI.vH → y ≠ vHC → B.v y = B1.v y := fun y a b => (hx y a b).symm
  refine XR.mono (spi_wp_ok hW _ _ B1 ?_) le_rfl (fun tr B' h => by simpa using h)
  simp only [seqs, wpI]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · repeat (apply spl_kv_setv _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    exact hkv1
  · simp only [SplVals, ISt.setv_v, vKD, vSN, vSM, vP, ChenCapacityTerminals.Exact.SPI.vK, vM, vNJ, vMB, ChenCapacityTerminals.Exact.SPI.vONE, Fin.reduceEq,
      if_false, Fin.isValue]
    rw [← g 3 (by decide) (by decide), ← g 4 (by decide) (by decide), ← g 5 (by decide) (by decide),
      ← g 6 (by decide) (by decide), ← g 9 (by decide) (by decide), ← g 0 (by decide) (by decide)]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · simp [vKD, vSN, vSM]
  · simp only [ISt.setv_v, vKD, vSN, vSM, ChenCapacityTerminals.Exact.SPI.vK, ChenCapacityTerminals.Exact.SPI.vONE, Fin.reduceEq, if_false, if_true, Fin.isValue]
    rw [← g 4 (by decide) (by decide), ← g 0 (by decide) (by decide)]
    simp only [ChenCapacityTerminals.Exact.SPI.vK, ChenCapacityTerminals.Exact.SPI.vONE] at h2 h6; rw [h2, h6]
  · simp only [ISt.setv_v, vKD, vSN, vSM, vM, ChenCapacityTerminals.Exact.SPI.vH, Fin.reduceEq, if_false, if_true, Fin.isValue]
    rw [← g 5 (by decide) (by decide)]
    simp only [vM, ChenCapacityTerminals.Exact.SPI.vH] at h3 hH; rw [h3, hH]; omega

def splE2C (nj : ℕ) : ℕ := splHVc nj + (cC 2 + (1 + (1 + (1 + 0))))

theorem spl_enc2 (hW : 1 ≤ W) {Q : ℕ} (hQ : 2 ^ 20 * Q < 2 ^ (W - 1)) (hQ1 : 1 ≤ Q) (B : ISt)
    {p k m mb : ℤ} (nj : ℕ) (hv : SplVals B p k m nj mb) (hnj : nj ≤ Q) :
    XR W O splEnc2 B (splE2C nj) (fun tr B' => tr = [] ∧ SplKV B B' ∧ SplVals B' p k m nj mb ∧
      B'.v vKD = 2 ∧ B'.v vSN = k + 1 ∧ B'.v vSM = m + ((nj - nj / 2 : ℕ) : ℤ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  refine XR.seqs_cons (spl_hv hW hQ B nj h6 h4 hnj hQ1) (fun tr1 B1 hB1 => ?_)
  obtain ⟨rfl, hH, ha, he, hx⟩ := hB1
  have hkv1 : SplKV B B1 := by
    refine ⟨ha, he, fun x hx' => hx x (by intro q; subst q; revert hx'; decide)
      (by intro q; subst q; revert hx'; decide), hx _ (by decide) (by decide),
      hx _ (by decide) (by decide), hx _ (by decide) (by decide), hx _ (by decide) (by decide)⟩
  have g : ∀ y, y ≠ ChenCapacityTerminals.Exact.SPI.vH → y ≠ vHC → B.v y = B1.v y := fun y a b => (hx y a b).symm
  refine XR.mono (spi_wp_ok hW _ _ B1 ?_) le_rfl (fun tr B' h => by simpa using h)
  simp only [seqs, wpI]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · repeat (apply spl_kv_setv _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    exact hkv1
  · simp only [SplVals, ISt.setv_v, vKD, vSN, vSM, vP, ChenCapacityTerminals.Exact.SPI.vK, vM, vNJ, vMB, ChenCapacityTerminals.Exact.SPI.vONE, Fin.reduceEq,
      if_false, Fin.isValue]
    rw [← g 3 (by decide) (by decide), ← g 4 (by decide) (by decide), ← g 5 (by decide) (by decide),
      ← g 6 (by decide) (by decide), ← g 9 (by decide) (by decide), ← g 0 (by decide) (by decide)]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · simp [vKD, vSN, vSM]
  · simp only [ISt.setv_v, vKD, vSN, vSM, ChenCapacityTerminals.Exact.SPI.vK, ChenCapacityTerminals.Exact.SPI.vONE, Fin.reduceEq, if_false, if_true, Fin.isValue]
    rw [← g 4 (by decide) (by decide), ← g 0 (by decide) (by decide)]
    simp only [ChenCapacityTerminals.Exact.SPI.vK, ChenCapacityTerminals.Exact.SPI.vONE] at h2 h6; rw [h2, h6]
  · simp only [ISt.setv_v, vKD, vSN, vSM, vM, ChenCapacityTerminals.Exact.SPI.vH, vNJ, Fin.reduceEq, if_false, if_true, Fin.isValue]
    rw [← g 5 (by decide) (by decide), ← g 6 (by decide) (by decide)]
    simp only [vM, ChenCapacityTerminals.Exact.SPI.vH, vNJ] at h3 hH h4; rw [h3, hH, h4]; omega

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

structure SplCS (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L cB F FPM : ℕ)
    (A B : ISt) (lvl : List INode) (i : ℕ) (nd : INode) (nxt : List INode) (cb : ℕ × List ℕ)
    (s : SplG) (ys : List (INode × ℕ)) : Prop where
  hwf : splNWF (prepG G r) (2 * L) nd
  hpost : SplPost O G r L cB F A nxt cb s [] (splKinds nd ++ ys) [] B
  hvals : SplVals B (A.a aL0 (2 + i)) nd.k nd.arcs.length nd.J.length (msz (prepG G r))
  hL0 : L0At A lvl
  hai : A.a aL0 1 = i
  hi : i < lvl.length
  hndi : lvl.getD i splDN = nd
  hcur : ∀ p ∈ s.cur, splPWF G (2 * L) p
  hab : s.a < G.n
  hbb : s.b < msz (prepG G r)
  hcl : s.cur.length + 1 ≤ 2 * FPM
  hnx : (nxt ++ splNx O (2 * L) (splNbs (2 * L) G.n (msz (prepG G r)) s (splKinds nd))).length ≤
    fpOf A
  hcb : cb.1 ≤ tcap G
  hF : F ≤ FPM
  hlen : lvl.length ≤ FPM

theorem spl_cs_ptr {G : IntegerInput} {r L cB F FPM : ℕ} {A B : ISt} {lvl : List INode} {i : ℕ}
    {nd : INode} {nxt : List INode} {cb : ℕ × List ℕ} {s : SplG} {ys : List (INode × ℕ)}
    (h : SplCS O G r L cB F FPM A B lvl i nd nxt cb s ys) :
    0 ≤ A.a aL0 (2 + i) ∧ (A.a aL0 (2 + i)).toNat + nodeSz nd ≤ fpOf A ∧
      NodeAtI A (A.a aL0 (2 + i)).toNat nd := by
  have := h.hL0.2 i h.hi
  rw [h.hndi] at this
  exact this

theorem spl_ptr_tr {G : IntegerInput} {r L cB F : ℕ} {A C : ISt} {nxt : List INode}
    {cb : ℕ × List ℕ} {s : SplG} {nb : List (List (INode × ℕ))} {xs : List (INode × ℕ)}
    {tr : List IntegerQuery} (h : SplPost O G r L cB F A nxt cb s nb xs tr C) {p : ℤ} {nd : INode}
    (hp : 0 ≤ p ∧ p.toNat + nodeSz nd ≤ fpOf A ∧ NodeAtI A p.toNat nd) :
    0 ≤ p ∧ p.toNat + nodeSz nd ≤ fpOf C ∧ NodeAtI C p.toNat nd :=
  ⟨hp.1, hp.2.1.trans h.2.2.2.2.2.2.2.2.2.2.2.1.1, spl_nodeAt_e h.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.1 hp.2.2⟩

theorem spl_post_fp {G : IntegerInput} {r L cB F : ℕ} {A C : ISt} {nxt : List INode}
    {cb : ℕ × List ℕ} {s : SplG} {nb : List (List (INode × ℕ))} {xs : List (INode × ℕ)}
    {tr : List IntegerQuery} (h : SplPost O G r L cB F A nxt cb s nb xs tr C) :
    fpOf A ≤ fpOf C ∧ fpOf C ≤ F :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.1.1, le_trans (Nat.le_add_right _ _) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

def splLeafC : ℕ := cC 0 + (2 + (2 + (splPC + 0)))

theorem spl_leaf {G : IntegerInput} {r L : ℕ} {blk : HS} {cB FPM F : ℕ}
    (E : SplEnv W O G r L blk cB FPM) {A B : ISt} {lvl : List INode} {i : ℕ}
    {nd : INode} {nxt : List INode} {cb : ℕ × List ℕ} {s : SplG} {ys : List (INode × ℕ)}
    (h : SplCS O G r L cB F FPM A B lvl i nd nxt cb s ys) (hJ : nd.J.length ≤ 1) :
    XR W O (splLeaf blk) B (splLeafC + cB * ((splNbs (2 * L) G.n (msz (prepG G r)) s
      (splKinds nd)).map (splBw (2 * L))).sum)
      (fun tr C => SplPost O G r L cB F A nxt cb ((splKinds nd).foldl
        (splStep (2 * L) G.n (msz (prepG G r))) s)
        (splNbs (2 * L) G.n (msz (prepG G r)) s (splKinds nd)) ys tr C) := by
  have hk : splKinds nd = [(nd, 0)] := by unfold splKinds; rw [if_pos hJ]
  have hpost := h.hpost
  rw [hk] at hpost ⊢
  simp only [List.foldl_cons, List.foldl_nil, splNbs, List.append_nil, List.singleton_append]
    at hpost ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.hvals
  have hptr := spl_ptr_tr hpost (spl_cs_ptr h)
  have hfpB := spl_post_fp hpost
  have hx : splPWF G (2 * L) (nd, 0) := spl_pwf h.hwf (by rw [hk]; simp)
  unfold splLeaf
  refine XR.mono (c := cC 0 + (2 + (2 + (splPC + cB * ((splNb (2 * L) G.n (msz (prepG G r)) s
    (nd, 0)).map (splBw (2 * L))).sum + 0)))) ?_ (by unfold splLeafC; omega) (fun _ _ h => h)
  refine XR.seqs_cons0 (spi_setc vKD 0 B) (fun B1 hB1 => ?_)
  refine XR.seqs_cons0 (spi_mov vSN ChenCapacityTerminals.Exact.SPI.vK B1) (fun B2 hB2 => ?_)
  refine XR.seqs_cons0 (spi_mov vSM vM B2) (fun B3 hB3 => ?_)
  subst hB1 hB2 hB3
  have hkv : SplKV B (((B.setv vKD 0).setv vSN ((B.setv vKD 0).v ChenCapacityTerminals.Exact.SPI.vK)).setv vSM
      (((B.setv vKD 0).setv vSN ((B.setv vKD 0).v ChenCapacityTerminals.Exact.SPI.vK)).v vM)) := by
    repeat (apply spl_kv_setv _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    exact spl_kv_refl B
  have hS := spl_kv_same hkv
  have hfp3 := spl_same_fp hS
  have hval : ∀ y : Fin NV, y ≠ vKD → y ≠ vSN → y ≠ vSM →
      (((B.setv vKD 0).setv vSN ((B.setv vKD 0).v ChenCapacityTerminals.Exact.SPI.vK)).setv vSM
        (((B.setv vKD 0).setv vSN ((B.setv vKD 0).v ChenCapacityTerminals.Exact.SPI.vK)).v vM)).v y = B.v y := by
    intro y a b c; simp [a, b, c]
  have hnxl : (nxt ++ splNx O (2 * L) []).length ≤ fpOf (((B.setv vKD 0).setv vSN
      ((B.setv vKD 0).v ChenCapacityTerminals.Exact.SPI.vK)).setv vSM (((B.setv vKD 0).setv vSN ((B.setv vKD 0).v ChenCapacityTerminals.Exact.SPI.vK)).v vM)) := by
    have := h.hnx
    rw [hk] at this
    simp only [splNbs, List.append_nil, spl_nx_append, List.length_append] at this
    simp only [spl_nx_nil, List.append_nil]
    rw [hfp3]; omega
  refine XR.seqs_cons (spl_proc_post E hpost hkv hx h.hcur
    (by rw [hval vP (by decide) (by decide) (by decide), h1]; exact hptr.1)
    (by rw [hval vP (by decide) (by decide) (by decide), h1, hfp3]; exact hptr.2.1)
    (by rw [hval vP (by decide) (by decide) (by decide), h1]
        exact spl_nodeAt_e (fun j _ => by rw [hS.1]) hptr.2.1 hptr.2.2)
    (by simp [vKD, vSN, vSM]) (by simp [vKD, vSN, vSM, spl_sz_leaf, ChenCapacityTerminals.Exact.SPI.vK] at h2 ⊢; exact h2)
    (by simp [vKD, vSN, vSM, spl_sz_leaf, ChenCapacityTerminals.Exact.SPI.vK, vM] at h3 ⊢; exact h3)
    (by rw [hval vMB (by decide) (by decide) (by decide), h5])
    (by rw [hval ChenCapacityTerminals.Exact.SPI.vONE (by decide) (by decide) (by decide), h6]) hnxl (by simpa [bestOf] using h.hcb)
    h.hab h.hbb (by have := h.hcl; omega) h.hF) (fun tr C hC => XR.skip' ?_)
  simpa using hC

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def splEncC (nj : ℕ) : ℕ := splE1C nj + (splPC + (wcostI splRL + (splE2C nj + (splPC + 0))))

theorem spl_enc {G : IntegerInput} {r L : ℕ} {blk : HS} {cB FPM F : ℕ}
    (E : SplEnv W O G r L blk cB FPM) {A B : ISt} {lvl : List INode} {i : ℕ}
    {nd : INode} {nxt : List INode} {cb : ℕ × List ℕ} {s : SplG} {ys : List (INode × ℕ)}
    (h : SplCS O G r L cB F FPM A B lvl i nd nxt cb s ys) (hJ : ¬ nd.J.length ≤ 1) :
    XR W O (splEnc blk) B (splEncC nd.J.length + cB * ((splNbs (2 * L) G.n (msz (prepG G r)) s
      (splKinds nd)).map (splBw (2 * L))).sum)
      (fun tr C => SplPost O G r L cB F A nxt cb ((splKinds nd).foldl
        (splStep (2 * L) G.n (msz (prepG G r))) s)
        (splNbs (2 * L) G.n (msz (prepG G r)) s (splKinds nd)) ys tr C) := by
  have hW := E.hW
  have hQ := spl_valB_Q32 E.hV
  have hQ1 : 1 ≤ splQB G FPM := by unfold splQB; omega
  set U := 2 * L
  set mB := msz (prepG G r)
  have hk : splKinds nd = [(nd, 1), (nd, 2)] := by unfold splKinds; rw [if_neg hJ]
  have hpost := h.hpost
  rw [hk] at hpost ⊢
  simp only [List.foldl_cons, List.foldl_nil, splNbs, List.append_nil, List.cons_append,
    List.nil_append] at hpost ⊢
  have hv := h.hvals
  have hptr0 := spl_cs_ptr h
  have hfpB := spl_post_fp hpost
  have hx1 : splPWF G U (nd, 1) := spl_pwf h.hwf (by rw [hk]; simp)
  have hx2 : splPWF G U (nd, 2) := spl_pwf h.hwf (by rw [hk]; simp)
  have hnB : 1 ≤ G.n := by have := E.hr; omega
  have hmB : 1 ≤ mB := by unfold mB msz; simp only [prepG]; omega
  obtain ⟨i1, i2, i3, i4⟩ := spl_step_inv U G.n mB hnB hmB s (nd, 1) (splPWF G U) hx1 h.hcur
    h.hab h.hbb
  have hnx := h.hnx
  rw [hk] at hnx
  simp only [splNbs, List.append_nil, spl_nx_append, List.length_append] at hnx
  have hnjQ : nd.J.length ≤ splQB G FPM := by
    have := hptr0.2.1; have := hfpB.2; have := h.hF; unfold nodeSz at *; unfold splQB; omega
  have hcost : splE1C nd.J.length + (splPC + cB * ((splNb U G.n mB s (nd, 1)).map
      (splBw U)).sum + (wcostI splRL + (splE2C nd.J.length + (splPC + cB * ((splNb U G.n mB (splStep U G.n mB s (nd, 1))
      (nd, 2)).map (splBw U)).sum + 0)))) ≤ splEncC nd.J.length + cB * ((splNb U G.n mB s (nd, 1) ++
      splNb U G.n mB (splStep U G.n mB s (nd, 1)) (nd, 2)).map (splBw U)).sum := by
    simp only [splEncC, List.map_append, List.sum_append, Nat.mul_add]; omega
  refine XR.mono ?_ hcost (fun _ _ h => h)
  refine XR.seqs_cons (spl_enc1 hW hQ hQ1 B nd.J.length hv hnjQ) (fun tr1 B1 hB1 => ?_)
  obtain ⟨rfl, hkv1, hv1, hkd1, hsn1, hsm1⟩ := hB1
  have hS1 := spl_kv_same hkv1
  have hfp1 := spl_same_fp hS1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hv1
  refine XR.seqs_cons (spl_proc_post E hpost hkv1 hx1 h.hcur
    (by rw [g1]; exact hptr0.1) (by rw [g1, hfp1]; exact hptr0.2.1.trans hfpB.1)
    (by rw [g1]; exact spl_nodeAt_e (fun j hj => by rw [hS1.1]; exact (hpost.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj)) hptr0.2.1 hptr0.2.2)
    (by rw [hkd1]; rfl) (by rw [hsn1, spl_sz_l]; push_cast; ring)
    (by rw [hsm1, spl_sz_l]; push_cast; ring) g5 g6
    (by simp only [spl_nx_nil, List.append_nil]; rw [hfp1]; omega)
    (by simpa [bestOf] using h.hcb) h.hab h.hbb (by have := h.hcl; omega) h.hF)
    (fun tr2 C hC => ?_)
  have hC' := hC
  obtain ⟨-, -, -, -, -, -, -, -, c9, -, -, c12, c13, -, c15, -⟩ := hC'
  have hfpC := spl_post_fp hC
  have hL0C : L0At C lvl := spl_L0At_tr c12.1 c13 (fun k _ => by rw [c15]) h.hL0
  have haiC : C.a aL0 1 = i := by rw [c15]; exact h.hai
  refine XR.seqs_cons (spl_rl hW hQ hQ1 C lvl i hL0C h.hi haiC c9
    (by have := h.hF; unfold splQB; omega) (by have := h.hlen; unfold splQB; omega))
    (fun tr3 D hD => ?_)
  obtain ⟨rfl, hkvD, d1, -, -, d4, d5, d6, d7, d8⟩ := hD
  rw [c15] at d4
  rw [h.hndi] at d5 d6 d7
  have hvD : SplVals D (A.a aL0 (2 + i)) nd.k nd.arcs.length nd.J.length (msz (prepG G r)) :=
    ⟨d4, d5, d6, d7, d8, d1⟩
  refine XR.seqs_cons (spl_enc2 hW hQ hQ1 D nd.J.length hvD hnjQ) (fun tr4 D2 hD2 => ?_)
  obtain ⟨rfl, hkv2, hv2, hkd2, hsn2, hsm2⟩ := hD2
  have hkvC := spl_kv_trans hkvD hkv2
  have hS2 := spl_kv_same hkvC
  have hfp2 := spl_same_fp hS2
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hv2
  refine XR.seqs_cons (spl_proc_post E hC hkvC hx2 i1
    (by rw [f1]; exact hptr0.1) (by rw [f1, hfp2]; exact hptr0.2.1.trans hfpC.1)
    (by rw [f1]; exact spl_nodeAt_e (fun j hj => by rw [hS2.1]; exact c13 j hj) hptr0.2.1 hptr0.2.2)
    (by rw [hkd2]; rfl) (by rw [hsn2, spl_sz_r]; push_cast; ring)
    (by rw [hsm2, spl_sz_r]; push_cast; ring) f5 f6
    (by simp only [List.nil_append, spl_nx_append, List.length_append]; rw [hfp2]; have := hfpC.1; omega)
    (le_trans (spl_bestOf_le _ _) h.hcb) i2 i3 (by have := h.hcl; have := i4; omega) h.hF)
    (fun tr5 C2 hC2 => XR.skip' ?_)
  simpa using hC2

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

structure SplLv (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L : ℕ) (A0 : ISt)
    (lvl : List INode) (cb0 : ℕ × List ℕ) (F FPM : ℕ) : Prop where
  hwf : ∀ nd ∈ lvl, splNWF (prepG G r) (2 * L) nd
  hnx : (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next.length ≤ fpOf A0
  hlen : lvl.length ≤ fpOf A0
  hF : F ≤ FPM
  hcb : cb0.1 ≤ tcap G

def NInv (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L cB : ℕ) (A0 : ISt)
    (lvl : List INode) (cb0 : ℕ × List ℕ) (F : ℕ) (i : ℕ) (s : SplG) (tr : List IntegerQuery)
    (A : ISt) : Prop :=
  i ≤ lvl.length ∧
  splBlocks (2 * L) G.n (msz (prepG G r)) lvl = s.done ++
    packGo (splSz (2 * L)) G.n (msz (prepG G r)) (splPairs (lvl.drop i)) s.cur s.a s.b ∧
  tr = splTr O (2 * L) s.done ∧
  A.v vCC = s.cur.length ∧ A.v vSA = s.a ∧ A.v vSB = s.b ∧ CompsAt A s.cur.reverse ∧
  A.v vNX = (splNx O (2 * L) s.done).length ∧ NodesAt A aL1 (splNx O (2 * L) s.done) ∧
  IncAt A (bestOf cb0 (splCa O (2 * L) s.done)) ∧
  GpAt A G r ∧ Fresh A ∧ A.v gL = L ∧ ChenCapacityTerminals.Exact.SPI.Keep A0 A ∧ (∀ j < fpOf A0, A.e j = A0.e j) ∧
  A.a aA = A0.a aA ∧ L0At A lvl ∧ A.a aL0 1 = i ∧ A.v ChenCapacityTerminals.Exact.SPI.vC = (i : ℤ) - lvl.length ∧
  (∀ p ∈ s.cur, splPWF G (2 * L) p) ∧ s.a < G.n ∧ s.b < msz (prepG G r) ∧
  s.cur.length ≤ 2 * i ∧
  fpOf A + cB * ((packGo (splSz (2 * L)) G.n (msz (prepG G r)) (splPairs (lvl.drop i)) s.cur s.a
    s.b).map (splBw (2 * L))).sum ≤ F

theorem spl_fold_inv (U nB mB : ℕ) (h1 : 1 ≤ nB) (h2 : 1 ≤ mB) (P : INode × ℕ → Prop) :
    ∀ (xs : List (INode × ℕ)) (s : SplG), (∀ x ∈ xs, P x) → (∀ p ∈ s.cur, P p) → s.a < nB →
      s.b < mB → (∀ p ∈ (xs.foldl (splStep U nB mB) s).cur, P p) ∧
        (xs.foldl (splStep U nB mB) s).a < nB ∧ (xs.foldl (splStep U nB mB) s).b < mB ∧
        (xs.foldl (splStep U nB mB) s).cur.length ≤ s.cur.length + xs.length := by
  intro xs
  induction xs with
  | nil => intro s _ hs ha hb; exact ⟨hs, ha, hb, by simp⟩
  | cons x xs ih =>
    intro s hx hs ha hb
    obtain ⟨a1, a2, a3, a4⟩ := spl_step_inv U nB mB h1 h2 s x P (hx x List.mem_cons_self) hs ha hb
    obtain ⟨b1, b2, b3, b4⟩ := ih (splStep U nB mB s x) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      a1 a2 a3
    refine ⟨b1, b2, b3, ?_⟩
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem spl_kinds_len (nd : INode) : (splKinds nd).length ≤ 2 := by
  unfold splKinds; split_ifs <;> simp

theorem spl_post_init {G : IntegerInput} {r L cB : ℕ} {A0 : ISt} {lvl : List INode}
    {cb0 : ℕ × List ℕ} {F i : ℕ} {s : SplG} {tr : List IntegerQuery} {A : ISt}
    (hI : NInv O G r L cB A0 lvl cb0 F i s tr A) (hi : i < lvl.length) :
    SplPost O G r L cB F A (splNx O (2 * L) s.done) (bestOf cb0 (splCa O (2 * L) s.done)) s []
      (splKinds (lvl.getD i splDN) ++ splPairs (lvl.drop (i + 1))) [] A := by
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, -, -, -, -, -, -, -, -, -, h24⟩ := hI
  rw [spl_pairs_drop lvl i hi] at h24
  refine ⟨rfl, h4, h5, h6, h7, by simpa using h8, by simpa using h9, by simpa [bestOf] using h10,
    h11, h12, h13, spl_keep_refl A, fun j _ => rfl, rfl, rfl, h24⟩

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def splNodeC (nd : INode) : ℕ :=
  wcostI splRL + (cC 2 + (1 + (max splLeafC (splEncC nd.J.length) + 5 +
    (wcostI splRL + (wcostI splNext + 0)))))

theorem spl_getD_mem (lvl : List INode) (i : ℕ) (hi : i < lvl.length) : lvl.getD i splDN ∈ lvl := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

theorem spl_node {G : IntegerInput} {r L : ℕ} {blk : HS} {cB FPM : ℕ}
    (E : SplEnv W O G r L blk cB FPM) {A0 : ISt} {lvl : List INode} {cb0 : ℕ × List ℕ} {F : ℕ}
    (LV : SplLv O G r L A0 lvl cb0 F FPM) {i : ℕ} {s : SplG} {tr : List IntegerQuery} {A : ISt}
    (hI : NInv O G r L cB A0 lvl cb0 F i s tr A) (hi : i < lvl.length) :
    XR W O (splNode blk) A (splNodeC (lvl.getD i splDN) + cB * ((splNbs (2 * L) G.n
      (msz (prepG G r)) s (splKinds (lvl.getD i splDN))).map (splBw (2 * L))).sum)
      (fun tr' A' => NInv O G r L cB A0 lvl cb0 F (i + 1)
        ((splKinds (lvl.getD i splDN)).foldl (splStep (2 * L) G.n (msz (prepG G r))) s)
        (tr ++ tr') A') := by
  have hW := E.hW
  have hQ := spl_valB_Q32 E.hV
  have hQ1 : 1 ≤ splQB G FPM := by unfold splQB; omega
  set nd := lvl.getD i splDN with hnd
  set X := ((splNbs (2 * L) G.n (msz (prepG G r)) s (splKinds nd)).map (splBw (2 * L))).sum
  have hwf := LV.hwf nd (spl_getD_mem lvl i hi)
  have hpi := spl_post_init hI hi
  have hI' := hI
  obtain ⟨-, ipk, itr, -, -, -, -, -, -, -, igp, -, -, ikeep, ie, iaA, iL0, iai, -, icur, ia, ib,
    icl, ifp⟩ := hI'
  have hfpA : fpOf A ≤ F := le_trans (Nat.le_add_right _ _) ifp
  have hlen := LV.hlen
  have hF := LV.hF
  have hfp0 := ikeep.1
  have hcost : wcostI splRL + (cC 2 + (1 + (max (splLeafC + cB * X) (splEncC nd.J.length + cB * X)
      + 5 + (wcostI splRL + (wcostI splNext + 0))))) ≤ splNodeC nd + cB * X := by
    unfold splNodeC
    have : max (splLeafC + cB * X) (splEncC nd.J.length + cB * X) =
      max splLeafC (splEncC nd.J.length) + cB * X := by simp [Nat.max_def]; split_ifs <;> omega
    rw [this]; omega
  refine XR.mono ?_ hcost (fun _ _ h => h)
  refine XR.seqs_cons (spl_rl hW hQ hQ1 A lvl i iL0 hi iai igp (by unfold splQB; omega)
    (by unfold splQB; omega)) (fun tr1 B0 h0 => ?_)
  obtain ⟨rfl, hkv0, o1, -, -, o4, o5, o6, o7, o8⟩ := h0
  refine XR.seqs_cons0 (spi_setc vY 2 B0) (fun B1 hB1 => ?_)
  refine XR.seqs_cons0 (spi_sub vT1 vNJ vY B1) (fun B2 hB2 => ?_)
  subst hB1 hB2
  have hkv2 : SplKV A ((B0.setv vY 2).setv vT1 ((B0.setv vY 2).v vNJ - (B0.setv vY 2).v vY)) := by
    repeat (apply spl_kv_setv _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    exact hkv0
  have hval : ∀ y : Fin NV, y ≠ vY → y ≠ vT1 →
      ((B0.setv vY 2).setv vT1 ((B0.setv vY 2).v vNJ - (B0.setv vY 2).v vY)).v y = B0.v y := by
    intro y a b; simp [a, b]
  have hT : ((B0.setv vY 2).setv vT1 ((B0.setv vY 2).v vNJ - (B0.setv vY 2).v vY)).v vT1 =
      (nd.J.length : ℤ) - 2 := by
    simp only [ISt.setv_v, vT1, vNJ, vY, Fin.reduceEq, if_true, if_false, Fin.isValue]
    simp only [vNJ] at o7; rw [o7]
  have hnB : 1 ≤ G.n := by have := E.hr; omega
  have hmB : 1 ≤ msz (prepG G r) := by unfold msz; simp only [prepG]; omega
  have hbl := ipk
  rw [spl_pairs_drop lvl i hi, spl_fold_pg, ← hnd] at hbl
  have hnxall : (splNx O (2 * L) s.done ++ splNx O (2 * L) (splNbs (2 * L) G.n (msz (prepG G r)) s (splKinds nd))).length ≤
      fpOf A := by
    have h1 := LV.hnx
    rw [(spl_levelOut O (2 * L) G.n (msz (prepG G r)) lvl).2.2, hbl, spl_nx_append, spl_nx_append] at h1
    simp only [List.length_append] at h1 ⊢
    omega
  have hCS : SplCS O G r L cB F FPM A ((B0.setv vY 2).setv vT1 ((B0.setv vY 2).v vNJ -
      (B0.setv vY 2).v vY)) lvl i nd (splNx O (2 * L) s.done) (bestOf cb0 (splCa O (2 * L) s.done)) s
      (splPairs (lvl.drop (i + 1))) := by
    refine ⟨hwf, spl_post_kv hpi hkv2, ?_, iL0, iai, hi, rfl, icur, ia, ib, by omega, hnxall,
      le_trans (spl_bestOf_le _ _) LV.hcb, hF, by omega⟩
    rw [SplVals, hval vP (by decide) (by decide), hval ChenCapacityTerminals.Exact.SPI.vK (by decide) (by decide),
      hval vM (by decide) (by decide), hval vNJ (by decide) (by decide),
      hval vMB (by decide) (by decide), hval ChenCapacityTerminals.Exact.SPI.vONE (by decide) (by decide)]
    exact ⟨o4, o5, o6, o7, o8, o1⟩
  have hinr : ChenCapacityTerminals.Exact.SPI.InR W (((B0.setv vY 2).setv vT1 ((B0.setv vY 2).v vNJ - (B0.setv vY 2).v vY)).v vT1) := by
    rw [hT]
    have := (spl_cs_ptr hCS).2.1
    unfold nodeSz at this
    exact spl_inR hQ (by unfold splQB; omega) (by unfold splQB; omega)
  refine XR.seqs_cons (XR.ite hW hinr (fun hlt => spl_leaf E hCS (by rw [hT] at hlt; omega))
    (fun hge => spl_enc E hCS (by rw [hT] at hge; omega))) (fun tr4 C hC => ?_)
  have hC' := hC
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ := hC'
  have hfpC := spl_post_fp hC
  have hL0C : L0At C lvl := spl_L0At_tr c12.1 c13 (fun k _ => by rw [c15]) iL0
  have haiC : C.a aL0 1 = i := by rw [c15]; exact iai
  refine XR.seqs_cons (spl_rl hW hQ hQ1 C lvl i hL0C hi haiC c9 (by unfold splQB; omega)
    (by unfold splQB; omega)) (fun tr5 D hD => ?_)
  obtain ⟨rfl, hkvD, d1, d2, d3, -, -, -, -, -⟩ := hD
  have hwp : wpI W splNext (fun E' => SplSame D E' ∧ E'.a aL0 1 = (i : ℤ) + 1 ∧
      (∀ k, k ≠ 1 → E'.a aL0 k = D.a aL0 k) ∧ E'.a aCN = D.a aCN ∧ E'.a aCI = D.a aCI ∧
      E'.v ChenCapacityTerminals.Exact.SPI.vC = (i : ℤ) + 1 - lvl.length ∧ E'.v vCC = D.v vCC ∧ E'.v vSA = D.v vSA ∧
      E'.v vSB = D.v vSB ∧ E'.v vNX = D.v vNX) D := by
    simp only [ChenCapacityTerminals.Exact.SPI.vONE, vI, vLEN] at d1 d2 d3
    simp only [splNext, seqs, wpI, ISt.setv_v, ISt.seta_v, vI, ChenCapacityTerminals.Exact.SPI.vONE, ChenCapacityTerminals.Exact.SPI.vC, vLEN, Fin.reduceEq,
      if_true, if_false, Fin.isValue, d1, d2, d3]
    refine ⟨by norm_num, spl_win hQ (by unfold splQB; omega) hQ1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · repeat (first | apply spl_same_setv _ _ (by decide) | apply spl_same_seta _ _ _ (by decide))
      exact spl_same_refl D
    · simp
    · intro k hk; simp [hk]
    · funext l; simp [aCN, aL0]
    · funext l; simp [aCI, aL0]
    · simp
    · simp [vCC]
    · simp [vSA]
    · simp [vSB]
    · simp [vNX]
  refine XR.seqs_cons (XR.mono (spi_wp_ok hW splNext _ D hwp) le_rfl (fun tr B h => h))
    (fun tr6 E' hE => XR.skip' ?_)
  obtain ⟨rfl, hSE, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hE
  have hSC : SplSame C E' := spl_same_trans (spl_kv_same hkvD) hSE
  have hfpE := spl_same_fp hSC
  obtain ⟨f1, f2, f3, f4⟩ := spl_fold_inv (2 * L) G.n (msz (prepG G r)) hnB hmB (splPWF G (2 * L))
    (splKinds nd) s (fun x hx => spl_pwf hwf hx) icur ia ib
  have hkl := spl_kinds_len nd
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, spl_same_GpAt hSC c9, spl_same_Fresh hSC c10,
    by rw [hSC.2.1 gL (by decide), c11], spl_keep_trans ikeep (spl_keep_trans c12 (spl_same_keep hSC)),
    fun j hj => by rw [hSC.1, c13 j (by omega), ie j hj], ?_, ?_, e1, by rw [e5]; push_cast; ring,
    f1, f2, f3, by omega, by rw [hfpE]; exact c16⟩
  · rw [spl_fold_done, List.append_assoc]; exact hbl
  · simp only [List.append_nil, List.nil_append]
    rw [itr, c1, ← spl_tr_append, spl_fold_done]
  · rw [e6, hkvD.2.2.2.1, c2]
  · rw [e7, hkvD.2.2.2.2.1, c3]
  · rw [e8, hkvD.2.2.2.2.2.1, c4]
  · exact spl_compsAt_tr hfpE.ge (fun j _ => by rw [hSC.1]) (fun i _ => by rw [e3, hkvD.1])
      (fun i _ => by rw [e4, hkvD.1]) c5
  · rw [e9, hkvD.2.2.2.2.2.2, c6, spl_fold_done, spl_nx_append]
  · rw [spl_fold_done, spl_nx_append]
    exact spl_nodesAt_tr hfpE.ge (fun j _ => by rw [hSC.1])
      (fun i _ => by rw [hSC.2.2 aL1 (by decide) (by decide) (by decide)]) c7
  · rw [spl_fold_done, spl_ca_append, spl_bestOf_append]; exact spl_same_IncAt hSC c8
  · rw [hSC.2.2 aA (by decide) (by decide) (by decide), c14, iaA]
  · exact spl_L0At_tr (le_trans c12.1 hfpE.ge) (fun j hj => by rw [hSC.1, c13 j hj])
      (fun k hk => by rw [e2 k hk, hkvD.1, c15]) iL0

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def splCN : ℕ := wcostI splRL + cC 2 + 1 + splLeafC + splEncC 0 + 5 + wcostI splRL +
  wcostI splNext + 5

theorem spl_nodeC_le (nd : INode) : splNodeC nd + 5 ≤ splNC splCN 16 nd := by
  unfold splNodeC splNC splCN splEncC splE1C splE2C splHVc
  have : ∀ a b : ℕ, max a b ≤ a + b := fun a b => by omega
  have := this splLeafC (splE1C nd.J.length + (splPC + (wcostI splRL + (splE2C nd.J.length +
    (splPC + 0)))))
  unfold splE1C splE2C splHVc at this
  omega

def splMu (G : IntegerInput) (r L cB : ℕ) (lvl : List INode) (i : ℕ) (s : SplG) : ℕ :=
  ((lvl.drop i).map (splNC splCN 16)).sum + cB * ((packGo (splSz (2 * L)) G.n (msz (prepG G r))
    (splPairs (lvl.drop i)) s.cur s.a s.b).map (splBw (2 * L))).sum

theorem spl_nodes {G : IntegerInput} {r L : ℕ} {blk : HS} {cB FPM : ℕ}
    (E : SplEnv W O G r L blk cB FPM) {A0 : ISt} {lvl : List INode} {cb0 : ℕ × List ℕ} {F : ℕ}
    (LV : SplLv O G r L A0 lvl cb0 F FPM) (i : ℕ) (s : SplG) (A : ISt) (tr : List IntegerQuery)
    (hI : NInv O G r L cB A0 lvl cb0 F i s tr A) :
    XR W O (.loop ChenCapacityTerminals.Exact.SPI.vC (splNode blk)) A (splMu G r L cB lvl i s + 5)
      (fun tr' B => ∃ s', NInv O G r L cB A0 lvl cb0 F lvl.length s' (tr ++ tr') B) := by
  have hW := E.hW
  have hQ := spl_valB_Q32 E.hV
  have h := spl_loop_ghost (O := O) hW ChenCapacityTerminals.Exact.SPI.vC (splNode blk)
    (fun (g : ℕ × SplG) tr B => NInv O G r L cB A0 lvl cb0 F g.1 g.2 tr B)
    (fun (g : ℕ × SplG) => splMu G r L cB lvl g.1 g.2)
    (fun g tr B hB => by
      have h1 := hB.1; have h2 := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h3 := LV.hlen; have h4 := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      have h5 := LV.hF
      have h6 : fpOf B ≤ F := le_trans (Nat.le_add_right _ _) hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [h2]; exact spl_inR hQ (by unfold splQB; omega) (by unfold splQB; omega))
    (fun g tr B hB hlt => by
      obtain ⟨i, s⟩ := g
      have hi : i < lvl.length := by
        have h2 := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only at h2 hlt; rw [h2] at hlt; omega
      refine ⟨_, XR.mono (spl_node E LV hB hi) le_rfl (fun tr' B' hB' => ⟨(i + 1, _), hB', ?_⟩)⟩
      have hn := spl_nodeC_le (lvl.getD i splDN)
      simp only [splMu]
      rw [spl_drop_cons lvl i splDN hi]
      have e : splPairs (lvl.getD i splDN :: List.drop (i + 1) lvl) =
          splKinds (lvl.getD i splDN) ++ splPairs (List.drop (i + 1) lvl) := by simp [splPairs]
      rw [e, spl_fold_pg]
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, Nat.mul_add]
      omega)
  refine XR.mono (h (i, s) tr A hI) le_rfl (fun tr' B hB => ?_)
  obtain ⟨⟨j, s'⟩, h1, h2⟩ := hB
  refine ⟨s', ?_⟩
  have hj : j = lvl.length := by
    have := h1.1; have h3 := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only at this h3 h2; rw [h3] at h2; omega
  subst hj
  exact h1

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def SplLvDone (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L : ℕ) (A0 : ISt)
    (lvl : List INode) (cb0 : ℕ × List ℕ) (F : ℕ) (tr : List IntegerQuery) (C : ISt) : Prop :=
  tr = splTr O (2 * L) (splBlocks (2 * L) G.n (msz (prepG G r)) lvl) ∧
  C.v vNX = (splNx O (2 * L) (splBlocks (2 * L) G.n (msz (prepG G r)) lvl)).length ∧
  NodesAt C aL1 (splNx O (2 * L) (splBlocks (2 * L) G.n (msz (prepG G r)) lvl)) ∧
  IncAt C (bestOf cb0 (splCa O (2 * L) (splBlocks (2 * L) G.n (msz (prepG G r)) lvl))) ∧
  GpAt C G r ∧ Fresh C ∧ C.v gL = L ∧ ChenCapacityTerminals.Exact.SPI.Keep A0 C ∧ (∀ j < fpOf A0, C.e j = A0.e j) ∧
  C.a aA = A0.a aA ∧ fpOf C ≤ F

def splFinMu (G : IntegerInput) (r L cB : ℕ) (s : SplG) : ℕ :=
  cB * ((packGo (splSz (2 * L)) G.n (msz (prepG G r)) [] s.cur s.a s.b).map (splBw (2 * L))).sum

theorem spl_fin {G : IntegerInput} {r L : ℕ} {blk : HS} {cB FPM : ℕ}
    (E : SplEnv W O G r L blk cB FPM) {A0 : ISt} {lvl : List INode} {cb0 : ℕ × List ℕ} {F : ℕ}
    (LV : SplLv O G r L A0 lvl cb0 F FPM) (s : SplG) (B : ISt) (tr : List IntegerQuery)
    (hI : NInv O G r L cB A0 lvl cb0 F lvl.length s tr B) :
    XR W O (splFin blk) B (cC 0 + (1 + (splFinMu G r L cB s + 5 + 0)))
      (fun tr' C => SplLvDone O G r L A0 lvl cb0 F (tr ++ tr') C) := by
  have hW := E.hW
  have hQ := spl_valB_Q32 E.hV
  obtain ⟨-, ipk, itr, icc, -, -, icomps, inx, inodes, iinc, igp, ifr, igl, ikeep, ie, iaA, -, -, -,
    icur, -, -, icl, ifp⟩ := hI
  simp only [List.drop_length, splPairs, List.flatMap_nil] at ipk ifp
  have hnx := LV.hnx
  rw [(spl_levelOut O (2 * L) G.n (msz (prepG G r)) lvl).2.2] at hnx
  have hfpB : fpOf B ≤ F := le_trans (Nat.le_add_right _ _) ifp
  unfold splFin
  refine XR.seqs_cons0 (spi_setc vY 0 B) (fun B1 hB1 => ?_)
  refine XR.seqs_cons0 (spi_sub vY vY vCC B1) (fun B2 hB2 => ?_)
  subst hB1 hB2
  have hS : SplSame B ((B.setv vY 0).setv vY ((B.setv vY 0).v vY - (B.setv vY 0).v vCC)) :=
    spl_same_setv _ _ (by decide) (spl_same_setv _ _ (by decide) (spl_same_refl B))
  have hfpS := spl_same_fp hS
  have hY : ((B.setv vY 0).setv vY ((B.setv vY 0).v vY - (B.setv vY 0).v vCC)).v vY =
      -(s.cur.length : ℤ) := by
    simp only [ISt.setv_v, vY, vCC, Fin.reduceEq, if_true, if_false, Fin.isValue]
    simp only [vCC] at icc; rw [icc]; ring
  have hlenQ : s.cur.length ≤ splQB G FPM := by
    have := LV.hlen; have := ikeep.1; have := LV.hF; unfold splQB; omega
  have hinr := spl_inR hQ (z := ((B.setv vY 0).setv vY ((B.setv vY 0).v vY -
    (B.setv vY 0).v vCC)).v vY) (by rw [hY]; omega) (by rw [hY]; omega)
  set B2 := (B.setv vY 0).setv vY ((B.setv vY 0).v vY - (B.setv vY 0).v vCC)
  by_cases hc : s.cur = []
  · have hpk : packGo (splSz (2 * L)) G.n (msz (prepG G r)) [] s.cur s.a s.b = [] := by
      rw [hc]; simp [packGo]
    rw [hpk, List.append_nil] at ipk
    have hmu : splFinMu G r L cB s = 0 := by unfold splFinMu; rw [hpk]; simp
    rw [hmu]
    refine XR.seqs_cons (c1 := max 0 0 + 5) (XR.ite hW hinr (fun hlt => by rw [hY, hc] at hlt; simp at hlt)
      (fun _ => XR.skip' (P := fun tr C => C = B2 ∧ tr = []) ⟨rfl, rfl⟩)) (fun tr' C hC => XR.skip' ?_)
    obtain ⟨rfl, rfl⟩ := hC
    have hv : ∀ y : Fin NV, y ≠ vY → B2.v y = B.v y := by intro y h; simp [B2, h]
    unfold SplLvDone; rw [ipk]
    refine ⟨by simp [itr], by rw [hv vNX (by decide)]; exact inx,
      spl_nodesAt_tr hfpS.ge (fun j _ => by rw [hS.1])
        (fun i _ => by rw [hS.2.2 aL1 (by decide) (by decide) (by decide)]) inodes,
      spl_same_IncAt hS iinc, spl_same_GpAt hS igp, spl_same_Fresh hS ifr,
      by rw [hS.2.1 gL (by decide)]; exact igl, spl_keep_trans ikeep (spl_same_keep hS),
      fun j hj => by rw [hS.1]; exact ie j hj,
      by rw [hS.2.2 aA (by decide) (by decide) (by decide)]; exact iaA, by rw [hfpS]; exact hfpB⟩
  · set cs := s.cur.reverse with hcs
    have hpk : packGo (splSz (2 * L)) G.n (msz (prepG G r)) [] s.cur s.a s.b = [cs] := by
      simp [packGo, hc, hcs]
    rw [hpk] at ipk ifp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ifp
    have hmu : splFinMu G r L cB s = cB * splBw (2 * L) cs := by unfold splFinMu; rw [hpk]; simp
    rw [hmu]
    have hv : ∀ y : Fin NV, y ≠ vY → B2.v y = B.v y := by intro y h; simp [B2, h]
    have hcsne : cs ≠ [] := by simpa [hcs] using hc
    have hpwf : ∀ p ∈ cs, splPWF G (2 * L) p := fun p hp => icur p (by simpa [hcs] using hp)
    have hnx2 : (splNx O (2 * L) s.done).length ≤ fpOf B2 := by
      rw [ipk, spl_nx_append, List.length_append] at hnx
      rw [hfpS]; have := ikeep.1; omega
    have hblk := E.hblk cs (splNx O (2 * L) s.done) (bestOf cb0 (splCa O (2 * L) s.done)) B2
      (spl_same_GpAt hS igp) (spl_same_Fresh hS ifr) (by rw [hS.2.1 gL (by decide)]; exact igl)
      (spl_same_IncAt hS iinc) hcsne (fun p hp => (hpwf p hp).1)
      (spl_compsAt_tr hfpS.ge (fun j _ => by rw [hS.1])
        (fun i _ => by simp [B2]) (fun i _ => by simp [B2]) icomps)
      (fun p hp => (hpwf p hp).2.1) (le_trans (spl_bestOf_le _ _) LV.hcb) hnx2
      (by rw [hv vCC (by decide), icc, hcs, List.length_reverse])
      (by rw [hv vNX (by decide)]; exact inx)
      (spl_nodesAt_tr hfpS.ge (fun j _ => by rw [hS.1])
        (fun i _ => by rw [hS.2.2 aL1 (by decide) (by decide) (by decide)]) inodes)
      (fun Q hQ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hQ; exact (hpwf p hp).2.2)
      (spl_valB_mono E.hV (by rw [hfpS]; have := LV.hF; omega))
    have hpos : 0 < s.cur.length := List.length_pos_iff.2 hc
    have hneg : B2.v vY < 0 := by rw [hY]; omega
    refine XR.seqs_cons (XR.mono (XR.ite (cb := 0) hW hinr (fun _ => hblk) (fun hge => (hge hneg).elim))
      (c' := cB * splBw (2 * L) cs + 5) (by simp) (fun _ _ h => h))
      (fun tr' C hC => XR.skip' ?_)
    obtain ⟨q1, q2, q3, q4, q5, q6, -, q8, q9, q10, q11⟩ := hC
    have e1 : (blockOut O (2 * L) (cs.map fun p => compOf p.1 p.2)) = splBO O (2 * L) cs := rfl
    rw [e1] at q1 q9 q10 q11
    unfold SplLvDone; rw [ipk]
    refine ⟨by rw [List.append_nil, q1, itr, spl_tr_append, spl_tr_single], ?_, ?_, ?_,
      spl_keep_GpAt q2 (spl_same_GpAt hS igp), q3,
      by rw [q8, hS.2.1 gL (by decide)]; exact igl,
      spl_keep_trans ikeep (spl_keep_trans (spl_same_keep hS) q2),
      fun j hj => by rw [q5 j (by rw [hfpS]; have := ikeep.1; omega), hS.1]; exact ie j hj,
      by rw [q6, hS.2.2 aA (by decide) (by decide) (by decide)]; exact iaA, by
        rw [hfpS] at q4; omega⟩
    · rw [q10, spl_nx_append, spl_nx_single]
    · rw [spl_nx_append, spl_nx_single]; exact q11
    · rw [spl_ca_append, spl_ca_single, spl_bestOf_append]; exact q9

end ChenCapacityTerminals.Exact.SPI


end


