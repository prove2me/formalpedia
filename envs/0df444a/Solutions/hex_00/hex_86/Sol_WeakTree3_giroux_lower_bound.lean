-- Prove2me | solution 1 for WeakTree3.giroux_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-11T13:13:50.4708+00:00
-- url     : https://prove2.me/submissions/3e340635-960c-43a5-9478-2bf00540a238

import Mathlib


import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions


set_option linter.unusedSimpArgs false


/-!
Proof of the Giroux lower bound for the weak tree function:
tree(3) >= 3*2^48-8 = 844424930131960.

Inlines (verbatim, modulo import lines) the lower-bound dependency closure of
the Dstty/weak-tree3 Lean repository: TreeSemantics.lean, LowerBound.lean,
LowerBoundBridge.lean, LowerBoundActual.lean. The definition bundle
(WeakTree3.RootedTree, Embeds, BoundedBad, ...) is imported from the platform
Definitions module. No native_decide, sorry, admit or custom axioms are used.
-/


namespace WeakTree3

abbrev Z (n : Nat) : Address := List.replicate n 0

theorem ancestor_refl (a : Address) : Ancestor a a := List.prefix_refl a
theorem ancestor_nil (a : Address) : Ancestor [] a := List.nil_prefix

theorem ancestor_trans {a b c : Address} (h : Ancestor a b) (k : Ancestor b c) : Ancestor a c :=
  List.IsPrefix.trans h k

theorem ancestor_length {a b : Address} (h : Ancestor a b) : a.length ≤ b.length :=
  List.IsPrefix.length_le h

theorem ancestor_eq_of_length {a b : Address} (h : Ancestor a b) (e : a.length = b.length) : a = b := by
  obtain ⟨c, hc⟩ := h
  have hlen := congrArg List.length hc
  simp only [List.length_append] at hlen
  have hnil : c.length = 0 := by omega
  simpa [List.length_eq_zero_iff.mp hnil] using hc

theorem ancestor_of_prefix_length {a b c : Address} (h : Ancestor a c) (k : Ancestor b c)
    (hle : a.length ≤ b.length) : Ancestor a b := List.prefix_of_prefix_length_le h k hle

theorem meet_of_ancestor {a b : Address} (h : Ancestor a b) : Meet a a b :=
  ⟨ancestor_refl a, h, fun _ k _ => k⟩

theorem meet_unique {a b u v : Address} (h : Meet a u v) (k : Meet b u v) : a = b :=
  ancestor_eq_of_length (h.2.2 _ k.1 k.2.1 |> fun x => k.2.2 _ h.1 h.2.1) (by
    have h₁ := ancestor_length (h.2.2 _ k.1 k.2.1)
    have h₂ := ancestor_length (k.2.2 _ h.1 h.2.1)
    omega)

theorem meet_comm {a u v : Address} (h : Meet a u v) : Meet a v u :=
  ⟨h.2.1, h.1, fun x hv hu => h.2.2 x hu hv⟩

theorem ancestor_Z_iff {a : Address} {n : Nat} : Ancestor a (Z n) ↔ ∃ k, k ≤ n ∧ a = Z k := by
  constructor
  · intro h
    exact List.sublist_replicate_iff.mp (List.IsPrefix.sublist h)
  · rintro ⟨k, h, rfl⟩
    exact ⟨Z (n-k), by simp; omega⟩

theorem Z_ancestor_Z_iff {m n : Nat} : Ancestor (Z m) (Z n) ↔ m ≤ n := by
  constructor
  · intro h; simpa using ancestor_length h
  · intro h; exact ancestor_Z_iff.mpr ⟨m,h,rfl⟩

theorem embed_preserves_ancestor {s t : RootedTree} {f : Node s → Node t}
    (hf : ∀ w u v, Meet w.val u.val v.val → Meet (f w).val (f u).val (f v).val)
    {u v : Node s} (h : Ancestor u.val v.val) : Ancestor (f u).val (f v).val :=
  (hf u u v (meet_of_ancestor h)).2.1

theorem embed_reflects_ancestor {s t : RootedTree} {f : Node s → Node t}
    (hi : ∀ u v, f u = f v → u = v)
    (hf : ∀ w u v, Meet w.val u.val v.val → Meet (f w).val (f u).val (f v).val)
    {u v w : Node s} (h : Meet w.val u.val v.val)
    (h' : Ancestor (f u).val (f v).val) : Ancestor u.val v.val := by
  have he : (f w).val = (f u).val := meet_unique (hf w u v h) (meet_of_ancestor h')
  have hw := hi w u (Subtype.ext he)
  simpa [hw] using h.2.1

/-- An embedding cannot shorten a segment between comparable vertices. -/
theorem embed_depth_segment {s t : RootedTree} {f : Node s → Node t}
    (hi : ∀ u v, f u = f v → u = v)
    (hf : ∀ w u v, Meet w.val u.val v.val → Meet (f w).val (f u).val (f v).val)
    (u v : Node s) (h : Ancestor u.val v.val) :
    (f u).val.length + v.val.length ≤ (f v).val.length + u.val.length := by
  obtain ⟨l, hl⟩ := h
  induction l generalizing u with
  | nil =>
    have : u = v := Subtype.ext (by simpa using hl)
    simp [this]
  | cons i l ih =>
    let w : Node s := ⟨u.val ++ [i], s.prefixClosed _ _ v.property
      ⟨l, by simpa [List.append_assoc] using hl⟩⟩
    have hwu : w.val ++ l = v.val := by simpa [w, List.append_assoc] using hl
    have hk := ih w hwu
    have ha : Ancestor u.val w.val := ⟨[i], rfl⟩
    have hlen : w.val.length = u.val.length + 1 := by simp [w]
    have hm := embed_preserves_ancestor hf ha
    have hd := ancestor_length hm
    have hs : (f u).val.length ≠ (f w).val.length := by
      intro e
      have he := hi u w (Subtype.ext (ancestor_eq_of_length hm e))
      rw [← he] at hlen
      omega
    omega

def line (n : Nat) : List Address := (List.range (n+1)).map Z

@[simp] theorem mem_line {x : Address} {n : Nat} : x ∈ line n ↔ ∃ k, k ≤ n ∧ x = Z k := by
  simp only [line, List.mem_map, List.mem_range]
  constructor <;> rintro ⟨k,h,e⟩ <;> exact ⟨k, by omega, e.symm⟩

private theorem Z_inj {a b : Nat} (h : Z a = Z b) : a = b := by
  simpa using congrArg List.length h

private theorem nodup_map_of_injective {α β : Type} (f : α → β)
    (hf : ∀ {x y}, f x = f y → x = y) (l : List α) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at *
    refine ⟨?_, ih hl.2⟩
    rintro ⟨x,hx,e⟩
    exact hl.1 (hf e ▸ hx)

theorem line_nodup (n : Nat) : (line n).Nodup :=
  nodup_map_of_injective Z Z_inj _ List.nodup_range

@[simp] theorem line_length (n : Nat) : (line n).length = n+1 := by simp [line]

def chainTree (n : Nat) : RootedTree where
  vertices := line n
  nodup := line_nodup n
  root := mem_line.mpr ⟨0, Nat.zero_le _, rfl⟩
  prefixClosed := by
    intro a b hb h
    obtain ⟨k,hk,rfl⟩ := mem_line.mp hb
    obtain ⟨j,hj,rfl⟩ := ancestor_Z_iff.mp h
    exact mem_line.mpr ⟨j,Nat.le_trans hj hk,rfl⟩

@[simp] theorem chainTree_size (n : Nat) : (chainTree n).vertices.length = n+1 := line_length n

theorem embeds_of_vertex_subset {s t : RootedTree} (h : s.vertices ⊆ t.vertices) : Embeds s t := by
  refine ⟨fun x => ⟨x.val,h x.property⟩, ?_, ?_⟩
  · intro u v e; exact Subtype.ext (congrArg (fun x : Node t => x.val) e)
  · intro u v w hm; exact hm

theorem chainTree_embeds_iff {n m : Nat} : Embeds (chainTree n) (chainTree m) ↔ n ≤ m := by
  constructor
  · rintro ⟨f,hi,hf⟩
    let r : Node (chainTree n) := ⟨[],(chainTree n).root⟩
    let z : Node (chainTree n) := ⟨Z n, mem_line.mpr ⟨n, Nat.le_refl _, rfl⟩⟩
    have h := embed_depth_segment hi hf r z (ancestor_nil _)
    obtain ⟨k,hk,he⟩ := mem_line.mp (f z).property
    simp only [r,z,List.length_nil,List.length_replicate] at h
    rw [he,List.length_replicate] at h
    omega
  · intro h
    apply embeds_of_vertex_subset
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_line.mp hx
    exact mem_line.mpr ⟨k,Nat.le_trans hk h,rfl⟩

theorem ancestor_append_cancel {p a b : Address} : Ancestor (p ++ a) (p ++ b) ↔ Ancestor a b :=
  List.prefix_append_right_inj p

theorem meet_diverge {p l r : Address} {i j : Nat} (h : i ≠ j) :
    Meet p (p ++ i :: l) (p ++ j :: r) := by
  refine ⟨⟨_,rfl⟩,⟨_,rfl⟩,?_⟩
  intro x hl hr
  rcases List.prefix_or_prefix_of_prefix hl (List.prefix_append p (i::l)) with hp | hp
  · exact hp
  · obtain ⟨z, rfl⟩ := hp
    have hl' := ancestor_append_cancel.mp hl
    have hr' := ancestor_append_cancel.mp hr
    cases z with
    | nil => simp [ancestor_refl]
    | cons k z =>
      change k :: z <+: i :: l at hl'
      change k :: z <+: j :: r at hr'
      have e : i = j := (List.cons_prefix_cons.mp hl').1.symm.trans (List.cons_prefix_cons.mp hr').1
      exact (h e).elim

def armAddr (t i k : Nat) : Address := Z t ++ (i+1) :: Z k

def armLine (t i n : Nat) : List Address := (List.range (n+1)).map (armAddr t i)

@[simp] theorem mem_armLine {x : Address} {t i n : Nat} :
    x ∈ armLine t i n ↔ ∃ k, k ≤ n ∧ x = armAddr t i k := by
  simp only [armLine, List.mem_map, List.mem_range]
  constructor <;> rintro ⟨k,h,e⟩ <;> exact ⟨k, by omega, e.symm⟩

@[simp] theorem armAddr_length (t i k : Nat) : (armAddr t i k).length = t+1+k := by simp [armAddr]; omega

@[simp] theorem armLine_length (t i n : Nat) : (armLine t i n).length = n+1 := by simp [armLine]

theorem armLine_nodup (t i n : Nat) : (armLine t i n).Nodup := by
  apply nodup_map_of_injective _ _ _ List.nodup_range
  intro a b h
  have e := congrArg List.length h
  simp only [armAddr_length] at e
  omega

theorem armAddr_meet {t i j a b : Nat} (h : i ≠ j) :
    Meet (Z t) (armAddr t i a) (armAddr t j b) := meet_diverge (by omega)

theorem Z_ancestor_arm {u t i a : Nat} (h : u ≤ t) : Ancestor (Z u) (armAddr t i a) :=
  ancestor_trans (Z_ancestor_Z_iff.mpr h) ⟨_,rfl⟩

theorem arm_ancestor_same {t i a b : Nat} (h : a ≤ b) :
    Ancestor (armAddr t i a) (armAddr t i b) := by
  apply ancestor_append_cancel.mpr
  exact List.cons_prefix_cons.mpr ⟨rfl, Z_ancestor_Z_iff.mpr h⟩

theorem ancestor_arm_split {x : Address} {t i a : Nat} (h : Ancestor x (armAddr t i a)) :
    (∃ k, k ≤ t ∧ x = Z k) ∨ (∃ k, k ≤ a ∧ x = armAddr t i k) := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append (Z t) ((i+1)::Z a)) with hp | hp
  · exact Or.inl (ancestor_Z_iff.mp hp)
  · obtain ⟨z, rfl⟩ := hp
    cases z with
    | nil => exact Or.inl ⟨t, Nat.le_refl _, by simp⟩
    | cons j z =>
      have hp := ancestor_append_cancel.mp h
      obtain ⟨rfl,hz⟩ := List.cons_prefix_cons.mp hp
      obtain ⟨k,hk,rfl⟩ := ancestor_Z_iff.mp hz
      exact Or.inr ⟨k,hk,rfl⟩

private theorem no_arm_eq_Z {t i a k : Nat} (h : armAddr t i a = Z k) : False := by
  have hm : i+1 ∈ armAddr t i a := by simp [armAddr]
  rw [h] at hm
  simp at hm

private theorem no_arm_eq_other {t i j a b : Nat} (hij : i ≠ j)
    (h : armAddr t i a = armAddr t j b) : False := by
  have hm := armAddr_meet (t:=t) (a:=a) (b:=b) hij
  rw [h] at hm
  exact no_arm_eq_Z (meet_unique (meet_of_ancestor (ancestor_refl _)) hm)

private theorem nodup_append_of_disjoint {α : Type} {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (hd : ∀ x, x ∈ l → x ∈ r → False) : (l ++ r).Nodup := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    simp only [List.cons_append, List.nodup_cons] at hl ⊢
    refine ⟨?_,ih hl.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    intro hm
    exact (List.mem_append.mp hm).elim hl.1 (hd a List.mem_cons_self)

def forkTree (t a b : Nat) : RootedTree where
  vertices := line t ++ armLine t 0 a ++ armLine t 1 b
  nodup := by
    refine nodup_append_of_disjoint (nodup_append_of_disjoint (line_nodup _) (armLine_nodup _ _ _) ?_) (armLine_nodup _ _ _) ?_
    · intro x hx hy
      obtain ⟨k,_,rfl⟩ := mem_line.mp hx
      obtain ⟨j,_,e⟩ := mem_armLine.mp hy
      exact no_arm_eq_Z e.symm
    · intro x hx hy
      obtain ⟨j,_,e⟩ := mem_armLine.mp hy
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨k,_,rfl⟩ := mem_line.mp hx
        exact no_arm_eq_Z e.symm
      · obtain ⟨k,_,e'⟩ := mem_armLine.mp hx
        exact no_arm_eq_other (by decide : 0 ≠ 1) (e'.symm.trans e)
  root := by
    simp only [List.mem_append]
    exact Or.inl (Or.inl (mem_line.mpr ⟨0, Nat.zero_le _, rfl⟩))
  prefixClosed := by
    intro x y hy h
    simp only [List.mem_append] at hy ⊢
    rcases hy with (hy | hy) | hy
    · obtain ⟨k,hk,rfl⟩ := mem_line.mp hy
      obtain ⟨j,hj,rfl⟩ := ancestor_Z_iff.mp h
      exact Or.inl (Or.inl (mem_line.mpr ⟨j, Nat.le_trans hj hk,rfl⟩))
    · obtain ⟨k,hk,rfl⟩ := mem_armLine.mp hy
      rcases ancestor_arm_split h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
      · exact Or.inl (Or.inl (mem_line.mpr ⟨j,hj,rfl⟩))
      · exact Or.inl (Or.inr (mem_armLine.mpr ⟨j,Nat.le_trans hj hk,rfl⟩))
    · obtain ⟨k,hk,rfl⟩ := mem_armLine.mp hy
      rcases ancestor_arm_split h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
      · exact Or.inl (Or.inl (mem_line.mpr ⟨j,hj,rfl⟩))
      · exact Or.inr (mem_armLine.mpr ⟨j,Nat.le_trans hj hk,rfl⟩)

@[simp] theorem forkTree_size (t a b : Nat) : (forkTree t a b).vertices.length = t+a+b+3 := by
  simp [forkTree]; omega

theorem mem_forkTree {t a b : Nat} {x : Address} : x ∈ (forkTree t a b).vertices ↔
    (∃ k, k ≤ t ∧ x = Z k) ∨ (∃ k, k ≤ a ∧ x = armAddr t 0 k) ∨
    (∃ k, k ≤ b ∧ x = armAddr t 1 k) := by
  simp only [forkTree, List.mem_append, mem_line, mem_armLine, or_assoc]

def StrictMeet (w u v : Address) : Prop := Meet w u v ∧ w ≠ u ∧ w ≠ v

theorem strictMeet_not_ancestor {w u v : Address} (h : StrictMeet w u v) :
    ¬ Ancestor u v := fun ha => h.2.1 (meet_unique h.1 (meet_of_ancestor ha))

theorem strictMeet_comm {w u v : Address} (h : StrictMeet w u v) : StrictMeet w v u :=
  ⟨meet_comm h.1, h.2.2, h.2.1⟩

theorem embed_preserves_strictMeet {s t : RootedTree} {f : Node s → Node t}
    (hi : ∀ u v, f u = f v → u = v)
    (hf : ∀ w u v, Meet w.val u.val v.val → Meet (f w).val (f u).val (f v).val)
    {w u v : Node s} (h : StrictMeet w.val u.val v.val) :
    StrictMeet (f w).val (f u).val (f v).val := by
  refine ⟨hf _ _ _ h.1, ?_, ?_⟩
  · intro e; exact h.2.1 (congrArg (fun x : Node s => x.val) (hi _ _ (Subtype.ext e)))
  · intro e; exact h.2.2 (congrArg (fun x : Node s => x.val) (hi _ _ (Subtype.ext e)))

theorem fork_strictMeet_cases {t a b : Nat} {w u v : Address}
    (hu : u ∈ (forkTree t a b).vertices) (hv : v ∈ (forkTree t a b).vertices)
    (h : StrictMeet w u v) : w = Z t ∧
      ((∃ i j, i ≤ a ∧ j ≤ b ∧ u = armAddr t 0 i ∧ v = armAddr t 1 j) ∨
      (∃ i j, i ≤ b ∧ j ≤ a ∧ u = armAddr t 1 i ∧ v = armAddr t 0 j)) := by
  rcases mem_forkTree.mp hu with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
    rcases mem_forkTree.mp hv with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · rcases Nat.le_total i j with hij | hji
    · exact (strictMeet_not_ancestor h (Z_ancestor_Z_iff.mpr hij)).elim
    · exact (strictMeet_not_ancestor (strictMeet_comm h) (Z_ancestor_Z_iff.mpr hji)).elim
  · exact (strictMeet_not_ancestor h (Z_ancestor_arm hi)).elim
  · exact (strictMeet_not_ancestor h (Z_ancestor_arm hi)).elim
  · exact (strictMeet_not_ancestor (strictMeet_comm h) (Z_ancestor_arm hj)).elim
  · rcases Nat.le_total i j with hij | hji
    · exact (strictMeet_not_ancestor h (arm_ancestor_same hij)).elim
    · exact (strictMeet_not_ancestor (strictMeet_comm h) (arm_ancestor_same hji)).elim
  · exact ⟨meet_unique h.1 (armAddr_meet (by decide)), Or.inl ⟨i,j,hi,hj,rfl,rfl⟩⟩
  · exact (strictMeet_not_ancestor (strictMeet_comm h) (Z_ancestor_arm hj)).elim
  · exact ⟨meet_unique h.1 (armAddr_meet (by decide)), Or.inr ⟨i,j,hi,hj,rfl,rfl⟩⟩
  · rcases Nat.le_total i j with hij | hji
    · exact (strictMeet_not_ancestor h (arm_ancestor_same hij)).elim
    · exact (strictMeet_not_ancestor (strictMeet_comm h) (arm_ancestor_same hji)).elim

private def forkPivot (t a b : Nat) : Node (forkTree t a b) :=
  ⟨Z t, mem_forkTree.mpr (Or.inl ⟨t, Nat.le_refl _,rfl⟩)⟩
private def forkLeft (t a b : Nat) : Node (forkTree t a b) :=
  ⟨armAddr t 0 a, mem_forkTree.mpr (Or.inr (Or.inl ⟨a, Nat.le_refl _,rfl⟩))⟩
private def forkRight (t a b : Nat) : Node (forkTree t a b) :=
  ⟨armAddr t 1 b, mem_forkTree.mpr (Or.inr (Or.inr ⟨b, Nat.le_refl _,rfl⟩))⟩
private theorem fork_witness (t a b : Nat) : StrictMeet (forkPivot t a b).val
    (forkLeft t a b).val (forkRight t a b).val := by
  refine ⟨armAddr_meet (by decide), ?_, ?_⟩
  · intro h; exact no_arm_eq_Z h.symm
  · intro h; exact no_arm_eq_Z h.symm

theorem forkTree_embeds_le {t a b t' a' b' : Nat} (hab : a ≥ b) (hab' : a' ≥ b')
    (h : Embeds (forkTree t a b) (forkTree t' a' b')) : t ≤ t' ∧ a ≤ a' ∧ b ≤ b' := by
  obtain ⟨f,hi,hf⟩ := h
  let r : Node (forkTree t a b) := ⟨[], (forkTree t a b).root⟩
  let p := forkPivot t a b
  let u := forkLeft t a b
  let v := forkRight t a b
  have hsm : StrictMeet (f p).val (f u).val (f v).val :=
    embed_preserves_strictMeet hi hf (fork_witness t a b)
  obtain ⟨hp, hcases⟩ := fork_strictMeet_cases (f u).property (f v).property hsm
  have ht := embed_depth_segment hi hf r p (ancestor_nil _)
  have hu := embed_depth_segment hi hf p u (show Ancestor (Z t) (armAddr t 0 a) from Z_ancestor_arm (Nat.le_refl _))
  have hv := embed_depth_segment hi hf p v (show Ancestor (Z t) (armAddr t 1 b) from Z_ancestor_arm (Nat.le_refl _))
  change (f r).val.length + (Z t).length ≤ (f p).val.length + [].length at ht
  change (f p).val.length + (armAddr t 0 a).length ≤ (f u).val.length + (Z t).length at hu
  change (f p).val.length + (armAddr t 1 b).length ≤ (f v).val.length + (Z t).length at hv
  rw [hp] at ht hu hv
  simp only [List.length_replicate,List.length_nil,armAddr_length] at ht hu hv
  rcases hcases with ⟨i,j,hi',hj',hu',hv'⟩ | ⟨i,j,hi',hj',hu',hv'⟩ <;>
    rw [hu',armAddr_length] at hu <;> rw [hv',armAddr_length] at hv <;> omega

theorem chainTree_no_strictMeet {n : Nat} {w u v : Address}
    (hu : u ∈ (chainTree n).vertices) (hv : v ∈ (chainTree n).vertices) (h : StrictMeet w u v) : False := by
  obtain ⟨i,_,rfl⟩ := mem_line.mp hu
  obtain ⟨j,_,rfl⟩ := mem_line.mp hv
  rcases Nat.le_total i j with hij | hji
  · exact strictMeet_not_ancestor h (Z_ancestor_Z_iff.mpr hij)
  · exact strictMeet_not_ancestor (strictMeet_comm h) (Z_ancestor_Z_iff.mpr hji)

theorem not_forkTree_embeds_chainTree {t a b n : Nat} : ¬ Embeds (forkTree t a b) (chainTree n) := by
  rintro ⟨f,hi,hf⟩
  exact chainTree_no_strictMeet (f (forkLeft t a b)).property (f (forkRight t a b)).property
    (embed_preserves_strictMeet hi hf (fork_witness t a b))

private theorem ancestor_singleton {x : Address} {i : Nat} (h : Ancestor x [i]) : x = [] ∨ x = [i] := by
  change x <+: [i] at h
  simpa using List.prefix_cons_iff.mp h

private theorem ancestor_pair {x : Address} {i j : Nat} (h : Ancestor x [i,j]) :
    x = [] ∨ x = [i] ∨ x = [i,j] := by
  change x <+: [i,j] at h
  rcases List.prefix_cons_iff.mp h with rfl | ⟨s,rfl,hs⟩
  · exact Or.inl rfl
  · rcases ancestor_singleton hs with rfl | rfl <;> simp

def starTree : RootedTree where
  vertices := [[],[1],[2],[3]]
  nodup := by decide
  root := by decide
  prefixClosed := by
    intro x y hy hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl
    · exact Or.inl (List.prefix_nil.mp hx)
    · rcases ancestor_singleton hx with rfl | rfl <;> simp
    · rcases ancestor_singleton hx with rfl | rfl <;> simp
    · rcases ancestor_singleton hx with rfl | rfl <;> simp

def combTree : RootedTree where
  vertices := [[],[1],[2],[2,1],[2,2]]
  nodup := by decide
  root := by decide
  prefixClosed := by
    intro x y hy hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (List.prefix_nil.mp hx)
    · rcases ancestor_singleton hx with rfl | rfl <;> simp
    · rcases ancestor_singleton hx with rfl | rfl <;> simp
    · rcases ancestor_pair hx with rfl | rfl | rfl <;> simp
    · rcases ancestor_pair hx with rfl | rfl | rfl <;> simp

@[simp] theorem starTree_size : starTree.vertices.length = 4 := rfl
@[simp] theorem combTree_size : combTree.vertices.length = 5 := rfl

private def starRoot : Node starTree := ⟨[],by decide⟩
private def star₁ : Node starTree := ⟨[1],by decide⟩
private def star₂ : Node starTree := ⟨[2],by decide⟩
private def star₃ : Node starTree := ⟨[3],by decide⟩

private theorem strict_singletons {a b : Nat} (h : a ≠ b) : StrictMeet [] [a] [b] :=
  ⟨meet_diverge (p:=[]) (l:=[]) (r:=[]) h, by simp, by simp⟩

private theorem star₁₂ : StrictMeet starRoot.val star₁.val star₂.val := strict_singletons (by decide)
private theorem star₁₃ : StrictMeet starRoot.val star₁.val star₃.val := strict_singletons (by decide)
private theorem star₂₃ : StrictMeet starRoot.val star₂.val star₃.val := strict_singletons (by decide)

theorem not_starTree_embeds_chainTree {n : Nat} : ¬ Embeds starTree (chainTree n) := by
  rintro ⟨f,hi,hf⟩
  exact chainTree_no_strictMeet (f star₁).property (f star₂).property (embed_preserves_strictMeet hi hf star₁₂)

private theorem fork_no_three {t a b : Nat} {w u v z : Address}
    (hu : u ∈ (forkTree t a b).vertices) (hv : v ∈ (forkTree t a b).vertices)
    (hz : z ∈ (forkTree t a b).vertices)
    (h₁ : StrictMeet w u v) (h₂ : StrictMeet w u z) (h₃ : StrictMeet w v z) : False := by
  have impossible : ∀ {i p q}, StrictMeet w (armAddr t i p) (armAddr t i q) → False := by
    intro i p q h
    rcases Nat.le_total p q with hpq | hqp
    · exact strictMeet_not_ancestor h (arm_ancestor_same hpq)
    · exact strictMeet_not_ancestor (strictMeet_comm h) (arm_ancestor_same hqp)
  rcases (fork_strictMeet_cases hu hv h₁).2 with ⟨i,j,_,_,rfl,rfl⟩ | ⟨i,j,_,_,rfl,rfl⟩
  · rcases (fork_strictMeet_cases hu hz h₂).2 with ⟨p,q,_,_,_,rfl⟩ | ⟨p,q,_,_,e,_⟩
    · exact impossible h₃
    · exact no_arm_eq_other (by decide : 0 ≠ 1) e
  · rcases (fork_strictMeet_cases hu hz h₂).2 with ⟨p,q,_,_,e,_⟩ | ⟨p,q,_,_,_,rfl⟩
    · exact no_arm_eq_other (by decide : 1 ≠ 0) e
    · exact impossible h₃

theorem not_starTree_embeds_forkTree {t a b : Nat} : ¬ Embeds starTree (forkTree t a b) := by
  rintro ⟨f,hi,hf⟩
  exact fork_no_three (f star₁).property (f star₂).property (f star₃).property
    (embed_preserves_strictMeet hi hf star₁₂) (embed_preserves_strictMeet hi hf star₁₃)
    (embed_preserves_strictMeet hi hf star₂₃)

private def combRoot : Node combTree := ⟨[],by decide⟩
private def combPivot : Node combTree := ⟨[2],by decide⟩
private def comb₁ : Node combTree := ⟨[1],by decide⟩
private def comb₂ : Node combTree := ⟨[2,1],by decide⟩
private def comb₃ : Node combTree := ⟨[2,2],by decide⟩

private theorem comb_root_witness : StrictMeet combRoot.val comb₁.val combPivot.val := strict_singletons (by decide)
private theorem comb_pivot_witness : StrictMeet combPivot.val comb₂.val comb₃.val := by
  exact ⟨meet_diverge (p:=[2]) (l:=[]) (r:=[]) (by decide : 1 ≠ 2), by decide, by decide⟩

theorem not_combTree_embeds_chainTree {n : Nat} : ¬ Embeds combTree (chainTree n) := by
  rintro ⟨f,hi,hf⟩
  exact chainTree_no_strictMeet (f comb₁).property (f combPivot).property
    (embed_preserves_strictMeet hi hf comb_root_witness)

theorem not_combTree_embeds_forkTree {t a b : Nat} : ¬ Embeds combTree (forkTree t a b) := by
  rintro ⟨f,hi,hf⟩
  have h₁ := (fork_strictMeet_cases (f comb₁).property (f combPivot).property
    (embed_preserves_strictMeet hi hf comb_root_witness)).1
  have h₂ := (fork_strictMeet_cases (f comb₂).property (f comb₃).property
    (embed_preserves_strictMeet hi hf comb_pivot_witness)).1
  have e := hi combRoot combPivot (Subtype.ext (h₁.trans h₂.symm))
  exact (by decide : ([] : Address) ≠ [2]) (congrArg (fun x : Node combTree => x.val) e)

private theorem ancestor_decision {a b : Address} : Ancestor a b ↔ a <+: b := Iff.rfl

instance (a b : Address) : Decidable (Ancestor a b) :=
  decidable_of_iff (a.isPrefixOf b = true) List.isPrefixOf_iff_prefix

private theorem comb_mem {x : Address} (h : x ∈ combTree.vertices) :
    x = [] ∨ x = [1] ∨ x = [2] ∨ x = [2,1] ∨ x = [2,2] := by
  simpa [combTree] using h

private theorem comb_no_three_pairwise {u v z : Address}
    (hu : u ∈ combTree.vertices) (hv : v ∈ combTree.vertices) (hz : z ∈ combTree.vertices)
    (h₁ : ¬ Ancestor u v) (h₂ : ¬ Ancestor v u)
    (h₃ : ¬ Ancestor u z) (h₄ : ¬ Ancestor z u)
    (h₅ : ¬ Ancestor v z) (h₆ : ¬ Ancestor z v) :
    (u = [1] ∧ ((v = [2,1] ∧ z = [2,2]) ∨ (v = [2,2] ∧ z = [2,1]))) ∨
    (v = [1] ∧ ((u = [2,1] ∧ z = [2,2]) ∨ (u = [2,2] ∧ z = [2,1]))) ∨
    (z = [1] ∧ ((u = [2,1] ∧ v = [2,2]) ∨ (u = [2,2] ∧ v = [2,1]))) := by
  rcases comb_mem hu with rfl | rfl | rfl | rfl | rfl <;>
    rcases comb_mem hv with rfl | rfl | rfl | rfl | rfl <;>
    rcases comb_mem hz with rfl | rfl | rfl | rfl | rfl <;>
    first | exact (h₁ (by decide)).elim | exact (h₂ (by decide)).elim |
      exact (h₃ (by decide)).elim | exact (h₄ (by decide)).elim |
      exact (h₅ (by decide)).elim | exact (h₆ (by decide)).elim | decide

private theorem comb_no_three {w u v z : Address}
    (hu : u ∈ combTree.vertices) (hv : v ∈ combTree.vertices) (hz : z ∈ combTree.vertices)
    (h₁ : StrictMeet w u v) (h₂ : StrictMeet w u z) (h₃ : StrictMeet w v z) : False := by
  have hd : ∀ {w : Address}, Meet w [1] [2,1] → Meet w [2,1] [2,2] → False := by
    intro w h k
    have e : w = [] := meet_unique h (meet_diverge (p:=[]) (l:=[]) (r:=[1]) (by decide : 1 ≠ 2))
    have e' : w = [2] := meet_unique k comb_pivot_witness.1
    exact (by decide : ([] : Address) ≠ [2]) (e.symm.trans e')
  rcases comb_no_three_pairwise hu hv hz (strictMeet_not_ancestor h₁) (strictMeet_not_ancestor (strictMeet_comm h₁))
    (strictMeet_not_ancestor h₂) (strictMeet_not_ancestor (strictMeet_comm h₂))
    (strictMeet_not_ancestor h₃) (strictMeet_not_ancestor (strictMeet_comm h₃)) with
    ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hd h₁.1 h₃.1
  · exact hd h₂.1 (meet_comm h₃.1)
  · exact hd (meet_comm h₁.1) h₂.1
  · exact hd h₃.1 (meet_comm h₂.1)
  · exact hd (meet_comm h₂.1) h₁.1
  · exact hd (meet_comm h₃.1) (meet_comm h₁.1)

theorem not_starTree_embeds_combTree : ¬ Embeds starTree combTree := by
  rintro ⟨f,hi,hf⟩
  exact comb_no_three (f star₁).property (f star₂).property (f star₃).property
    (embed_preserves_strictMeet hi hf star₁₂) (embed_preserves_strictMeet hi hf star₁₃)
    (embed_preserves_strictMeet hi hf star₂₃)

theorem meet_prepend {p a b w : Address} (h : Meet w a b) : Meet (p++w) (p++a) (p++b) := by
  refine ⟨ancestor_append_cancel.mpr h.1,ancestor_append_cancel.mpr h.2.1,?_⟩
  intro x ha hb
  rcases List.prefix_or_prefix_of_prefix ha (List.prefix_append p a) with hp | hp
  · exact ancestor_trans hp ⟨w,rfl⟩
  · obtain ⟨z,rfl⟩ := hp
    exact ancestor_append_cancel.mpr (h.2.2 z (ancestor_append_cancel.mp ha) (ancestor_append_cancel.mp hb))

theorem meet_exists (u v : Address) : ∃ w, Meet w u v := by
  induction u generalizing v with
  | nil => exact ⟨[],meet_of_ancestor (ancestor_nil _)⟩
  | cons i u ih =>
    cases v with
    | nil => exact ⟨[],meet_comm (meet_of_ancestor (ancestor_nil _))⟩
    | cons j v =>
      by_cases h : i = j
      · subst j
        obtain ⟨w,hw⟩ := ih v
        exact ⟨i::w,meet_prepend (p:=[i]) hw⟩
      · exact ⟨[],meet_diverge (p:=[]) h⟩

theorem embeds_trans {r s t : RootedTree} (h : Embeds r s) (k : Embeds s t) : Embeds r t := by
  rcases h with ⟨f,hfi,hf⟩
  rcases k with ⟨g,hgi,hg⟩
  refine ⟨fun x => g (f x), fun x y e => hfi x y (hgi _ _ e), ?_⟩
  intro w u v hm
  exact hg _ _ _ (hf _ _ _ hm)

/-- Characterization of a chain embedding by depth, for arbitrary target trees. -/
theorem chainTree_embeds_tree_iff {n : Nat} {t : RootedTree} : Embeds (chainTree n) t ↔
    ∃ p ∈ t.vertices, n ≤ p.length := by
  constructor
  · rintro ⟨f,hi,hf⟩
    let r : Node (chainTree n) := ⟨[],(chainTree n).root⟩
    let z : Node (chainTree n) := ⟨Z n, mem_line.mpr ⟨n, Nat.le_refl _, rfl⟩⟩
    have h := embed_depth_segment hi hf r z (ancestor_nil _)
    change (f r).val.length + (Z n).length ≤ (f z).val.length + [].length at h
    have h' : (f r).val.length + n ≤ (f z).val.length := by simpa using h
    exact ⟨(f z).val,(f z).property,by omega⟩
  · rintro ⟨p,hp,hn⟩
    let f (x : Node (chainTree n)) : Node t :=
      ⟨p.take x.val.length, t.prefixClosed _ _ hp (List.take_prefix _ _)⟩
    have hlen (x : Node (chainTree n)) : (f x).val.length = x.val.length := by
      obtain ⟨k,hk,e⟩ := mem_line.mp x.property
      have hx : x.val.length ≤ p.length := by rw [e,List.length_replicate]; omega
      exact by simp [f,Nat.min_eq_left hx]
    have hcomp (x y : Node (chainTree n)) : Ancestor x.val y.val ∨ Ancestor y.val x.val := by
      obtain ⟨i,_,hi⟩ := mem_line.mp x.property
      obtain ⟨j,_,hj⟩ := mem_line.mp y.property
      rw [hi,hj,Z_ancestor_Z_iff,Z_ancestor_Z_iff]
      exact Nat.le_total _ _
    refine ⟨f, ?_, ?_⟩
    · intro u v e
      have h : (f u).val.length = (f v).val.length := congrArg (fun x : Node t => x.val.length) e
      rw [hlen,hlen] at h
      rcases hcomp u v with ha | ha
      · exact Subtype.ext (ancestor_eq_of_length ha h)
      · exact (Subtype.ext (ancestor_eq_of_length ha h.symm)).symm
    · intro w u v hm
      rcases hcomp u v with ha | ha
      · have e := meet_unique hm (meet_of_ancestor ha)
        have he : w = u := Subtype.ext e
        subst w
        exact meet_of_ancestor (List.take_prefix_take_left (ancestor_length ha))
      · have e := meet_unique hm (meet_comm (meet_of_ancestor ha))
        have he : w = v := Subtype.ext e
        subst w
        exact meet_comm (meet_of_ancestor (List.take_prefix_take_left (ancestor_length ha)))

theorem meet_take_branches {w u v : Address} (h : Meet w u v) {i j : Nat}
    (hi : w.length ≤ i) (hj : w.length ≤ j) : Meet w (u.take i) (v.take j) := by
  change w <+: u ∧ w <+: v ∧ _ at h
  refine ⟨List.prefix_take_iff.mpr ⟨h.1,hi⟩,List.prefix_take_iff.mpr ⟨h.2.1,hj⟩,?_⟩
  intro x xiu xjv
  exact h.2.2 x (ancestor_trans xiu (List.take_prefix _ _)) (ancestor_trans xjv (List.take_prefix _ _))

private theorem take_at_ancestor {w u : Address} (h : Ancestor w u) : u.take w.length = w :=
  (List.prefix_iff_eq_take.mp h).symm

/-- The concrete witness which characterizes embeddings of one-fork trees. -/
def ForkWitness (t a b : Nat) (s : RootedTree) : Prop :=
  ∃ w u v : Address, w ∈ s.vertices ∧ u ∈ s.vertices ∧ v ∈ s.vertices ∧
    Meet w u v ∧ t ≤ w.length ∧ w.length+a+1 ≤ u.length ∧ w.length+b+1 ≤ v.length

/-- Map a fork to an arbitrary target possessing a sufficiently deep branching witness. -/
theorem forkTree_embeds_of_witness {t a b : Nat} {s : RootedTree} (h : ForkWitness t a b s) :
    Embeds (forkTree t a b) s := by
  obtain ⟨w,u,v,hwm,hum,hvm,hw,ht,ha,hb⟩ := h
  let T := forkTree t a b
  let f (x : Address) : Address := if x.length ≤ t then
    w.take (w.length-t+x.length)
    else if x[t]? = some 1 then u.take (w.length+1+(x.length-t-1))
    else v.take (w.length+1+(x.length-t-1))
  have f_stem (k : Nat) (hk : k ≤ t) : f (Z k) = w.take (w.length-t+k) := by simp [f,hk]
  have f_left (k : Nat) : f (armAddr t 0 k) = u.take (w.length+1+k) := by
    have hh : (armAddr t 0 k)[t]? = some 1 := by simp [armAddr,List.getElem?_append_right]
    have hi : ¬ t + 1 + k ≤ t := by omega
    have he : t+1+k-t-1 = k := by omega
    simp [f,hh,hi,he]
  have f_right (k : Nat) : f (armAddr t 1 k) = v.take (w.length+1+k) := by
    have hh : (armAddr t 1 k)[t]? = some 2 := by simp [armAddr,List.getElem?_append_right]
    have hi : ¬ t + 1 + k ≤ t := by omega
    have he : t+1+k-t-1 = k := by omega
    simp [f,hh,hi,he]
  have f_pivot : f (Z t) = w := by
    rw [f_stem t (Nat.le_refl _)]
    have he : w.length - t + t = w.length := by omega
    simp [he]
  have f_mem {x : Address} (hx : x ∈ T.vertices) : f x ∈ s.vertices := by
    rcases mem_forkTree.mp hx with ⟨k,hk,rfl⟩ | ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩
    · rw [f_stem k hk]; exact s.prefixClosed _ _ hwm (List.take_prefix _ _)
    · rw [f_left]; exact s.prefixClosed _ _ hum (List.take_prefix _ _)
    · rw [f_right]; exact s.prefixClosed _ _ hvm (List.take_prefix _ _)
  have f_length {x : Address} (hx : x ∈ T.vertices) : (f x).length = w.length-t+x.length := by
    rcases mem_forkTree.mp hx with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · rw [f_stem k hk,List.length_take,List.length_replicate,Nat.min_eq_left (by omega)]
    · rw [f_left,List.length_take,armAddr_length,Nat.min_eq_left (by omega)]; omega
    · rw [f_right,List.length_take,armAddr_length,Nat.min_eq_left (by omega)]; omega
  have f_diverge (i j : Nat) : Meet w (f (armAddr t 0 i)) (f (armAddr t 1 j)) := by
    rw [f_left,f_right]
    exact meet_take_branches hw (by omega) (by omega)
  have f_stem_arm (k i : Nat) (hk : k ≤ t) {q : Address} (hv : Ancestor w q) :
      Ancestor (f (Z k)) (q.take (w.length+1+i)) := by
    rw [f_stem k hk, ← take_at_ancestor hv]
    -- Only rewrite the left occurrence of w when comparing two prefixes of v.
    rw [← take_at_ancestor hv]
    simp only [List.length_take,Nat.min_eq_left (ancestor_length hv),List.take_take]
    rw [Nat.min_eq_left (by omega : w.length-t+k ≤ w.length)]
    exact List.take_prefix_take_left (by omega)
  have f_on_meet {p x y : Address} (hx : x ∈ T.vertices) (hy : y ∈ T.vertices)
      (hm : Meet p x y) : Meet (f p) (f x) (f y) := by
    have choose_left {p x y : Address} (hp : Meet p x y) (hxy : Ancestor x y)
        (h' : Ancestor (f x) (f y)) : Meet (f p) (f x) (f y) := by
      rw [meet_unique hp (meet_of_ancestor hxy)]
      exact meet_of_ancestor h'
    rcases mem_forkTree.mp hx with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
      rcases mem_forkTree.mp hy with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · rcases Nat.le_total i j with h | h
      · apply choose_left hm (Z_ancestor_Z_iff.mpr h); rw [f_stem i hi,f_stem j hj]
        exact List.take_prefix_take_left (by omega)
      · apply meet_comm
        apply choose_left (meet_comm hm) (Z_ancestor_Z_iff.mpr h); rw [f_stem i hi,f_stem j hj]
        exact List.take_prefix_take_left (by omega)
    · apply choose_left hm (Z_ancestor_arm hi); rw [f_left]; exact f_stem_arm i j hi hw.1
    · apply choose_left hm (Z_ancestor_arm hi); rw [f_right]; exact f_stem_arm i j hi hw.2.1
    · apply meet_comm
      apply choose_left (meet_comm hm) (Z_ancestor_arm hj); rw [f_left]; exact f_stem_arm j i hj hw.1
    · rcases Nat.le_total i j with h | h
      · apply choose_left hm (arm_ancestor_same h); rw [f_left,f_left]
        exact List.take_prefix_take_left (by omega)
      · apply meet_comm
        apply choose_left (meet_comm hm) (arm_ancestor_same h); rw [f_left,f_left]
        exact List.take_prefix_take_left (by omega)
    · rw [meet_unique hm (armAddr_meet (by decide)),f_pivot]; exact f_diverge i j
    · apply meet_comm
      apply choose_left (meet_comm hm) (Z_ancestor_arm hj); rw [f_right]; exact f_stem_arm j i hj hw.2.1
    · rw [meet_unique (meet_comm hm) (armAddr_meet (by decide)),f_pivot]; exact meet_comm (f_diverge j i)
    · rcases Nat.le_total i j with h | h
      · apply choose_left hm (arm_ancestor_same h); rw [f_right,f_right]
        exact List.take_prefix_take_left (by omega)
      · apply meet_comm
        apply choose_left (meet_comm hm) (arm_ancestor_same h); rw [f_right,f_right]
        exact List.take_prefix_take_left (by omega)
  refine ⟨fun x => ⟨f x.val,f_mem x.property⟩,?_,?_⟩
  · intro x y e
    have hf : f x.val = f y.val := congrArg (fun z : Node s => z.val) e
    have hlen : x.val.length = y.val.length := by
      have he := congrArg List.length hf
      rw [f_length x.property,f_length y.property] at he
      omega
    obtain ⟨p,hp⟩ := meet_exists x.val y.val
    have hp' := f_on_meet x.property y.property hp
    rw [hf] at hp'
    have hpf := meet_unique hp' (meet_of_ancestor (ancestor_refl _))
    have hpm := T.prefixClosed _ _ y.property hp.2.1
    have hlen' : p.length = y.val.length := by
      have he := congrArg List.length hpf
      rw [f_length hpm,f_length y.property] at he
      omega
    exact Subtype.ext ((ancestor_eq_of_length hp.1 (hlen'.trans hlen.symm)).symm.trans
      (ancestor_eq_of_length hp.2.1 hlen'))
  · intro p x y h; exact f_on_meet x.property y.property h

theorem forkTree_embeds_witness_iff {t a b : Nat} {s : RootedTree} :
    Embeds (forkTree t a b) s ↔ ForkWitness t a b s := by
  constructor
  · rintro ⟨f,hi,hf⟩
    let r : Node (forkTree t a b) := ⟨[],(forkTree t a b).root⟩
    let p := forkPivot t a b
    let u := forkLeft t a b
    let v := forkRight t a b
    have ht := embed_depth_segment hi hf r p (ancestor_nil _)
    have hu := embed_depth_segment hi hf p u (show Ancestor (Z t) (armAddr t 0 a) from Z_ancestor_arm (Nat.le_refl _))
    have hv := embed_depth_segment hi hf p v (show Ancestor (Z t) (armAddr t 1 b) from Z_ancestor_arm (Nat.le_refl _))
    change (f r).val.length + (Z t).length ≤ (f p).val.length + [].length at ht
    change (f p).val.length + (armAddr t 0 a).length ≤ (f u).val.length + (Z t).length at hu
    change (f p).val.length + (armAddr t 1 b).length ≤ (f v).val.length + (Z t).length at hv
    simp only [List.length_replicate,List.length_nil,armAddr_length] at ht hu hv
    exact ⟨(f p).val,(f u).val,(f v).val,(f p).property,(f u).property,(f v).property,
      hf p u v (fork_witness t a b).1,by omega,by omega,by omega⟩
  · exact forkTree_embeds_of_witness

theorem forkTree_embeds_iff {t a b t' a' b' : Nat} (hab : a ≥ b) (hab' : a' ≥ b') :
    Embeds (forkTree t a b) (forkTree t' a' b') ↔ t ≤ t' ∧ a ≤ a' ∧ b ≤ b' := by
  refine ⟨forkTree_embeds_le hab hab', ?_⟩
  rintro ⟨ht,ha,hb⟩
  apply forkTree_embeds_of_witness
  refine ⟨(forkPivot t' a' b').val,(forkLeft t' a' b').val,(forkRight t' a' b').val,
    (forkPivot t' a' b').property,(forkLeft t' a' b').property,(forkRight t' a' b').property,
    (fork_witness t' a' b').1,?_,?_,?_⟩ <;> simp [forkPivot,forkLeft,forkRight] <;> omega

end WeakTree3

/-! Compact indexed attaining construction for weak `tree(3)`. -/
namespace WeakTree3.LowerBound

inductive Shape where
  | star
  | comb
  | fork (t a b : Nat)
  | chain (h : Nat)
  deriving DecidableEq, Repr

namespace Shape

def size : Shape → Nat
  | .star => 4
  | .comb => 5
  | .fork t a b => 1 + t + a + b
  | .chain h => h

def valid : Shape → Prop
  | .fork _ a b => 1 ≤ b ∧ b ≤ a
  | .chain h => 1 ≤ h
  | _ => True

instance (s : Shape) : Decidable s.valid := by
  cases s <;> unfold valid <;> infer_instance

/-- An upper approximation to embedding. Unused cases conservatively return `True`. -/
def mayEmbed : Shape → Shape → Prop
  | .star, .star => True
  | .star, _ => False
  | .comb, .fork .. => False
  | .comb, .chain _ => False
  | .fork t a b, .fork u c d => t ≤ u ∧ a ≤ c ∧ b ≤ d
  | .fork .., .chain _ => False
  | .chain h, .chain l => h ≤ l
  | _, _ => True

instance (s t : Shape) : Decidable (s.mayEmbed t) := by
  cases s <;> cases t <;> unfold mayEmbed <;> infer_instance

end Shape

/-- A length-`n` segment starting at node budget `B`; `P` records its family
    for the cross-segment badness checks. The `Fin` indexing avoids allocating
    the extremely long sequence as a list. -/
structure Segment (B n : Nat) (P : Shape → Prop) where
  get : Fin n → Shape
  fits : ∀ i, (get i).size ≤ B + i.val
  valid : ∀ i, (get i).valid
  member : ∀ i, P (get i)
  bad : ∀ i j, i < j → ¬ (get i).mayEmbed (get j)

namespace Segment

def weaken {B n : Nat} {P Q : Shape → Prop} (s : Segment B n P)
    (h : ∀ x, P x → Q x) : Segment B n Q :=
  ⟨s.get, s.fits, s.valid, fun i => h _ (s.member i), s.bad⟩

private def join {m n : Nat} (f : Fin m → Shape) (g : Fin n → Shape)
    (i : Fin (m+n)) : Shape :=
  if h : i.val < m then f ⟨i.val, h⟩ else g ⟨i.val-m, by omega⟩

def append {B m n : Nat} {P Q : Shape → Prop}
    (s : Segment B m P) (t : Segment (B+m) n Q)
    (cross : ∀ p q, P p → Q q → ¬ p.mayEmbed q) : Segment B (m+n) (fun p => P p ∨ Q p) := by
  refine ⟨join s.get t.get, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold join
    split
    · exact s.fits _
    · rename_i h
      have fit := t.fits ⟨i.val-m, by omega⟩
      have eq : B+m+(i.val-m)=B+i.val := by omega
      exact eq ▸ fit
  · intro i
    unfold join
    split
    · exact s.valid _
    · exact t.valid _
  · intro i
    unfold join
    split
    · exact Or.inl (s.member _)
    · exact Or.inr (t.member _)
  · intro i j hij
    have lt : i.val < j.val := hij
    unfold join
    split <;> split
    · exact s.bad _ _ lt
    · exact cross _ _ (s.member _) (t.member _)
    · omega
    · apply t.bad
      change i.val-m < j.val-m
      omega

end Segment

def Row (t k : Nat) : Shape → Prop
  | .fork u _ b => u = t ∧ b = k
  | _ => False

def Rows (t k : Nat) : Shape → Prop
  | .fork u _ b => u = t ∧ b ≤ k
  | _ => False

def rowLength (t k B : Nat) : Nat := B-t-2*k

def row (t k B : Nat) (hk : 1 ≤ k) (hB : t+2*k+1 ≤ B) :
    Segment B (rowLength t k B) (Row t k) where
  get i := .fork t (B-t-1-k-i.val) k
  fits i := by
    have hi := i.isLt
    change i.val < B-t-2*k at hi
    simp [Shape.size]
    omega
  valid i := by
    have hi := i.isLt
    change i.val < B-t-2*k at hi
    simp [Shape.valid, hk]
    omega
  member _ := ⟨rfl,rfl⟩
  bad i j hij := by
    have hi := i.isLt
    have hj := j.isLt
    have lt : i.val < j.val := hij
    change i.val < B-t-2*k at hi
    change j.val < B-t-2*k at hj
    simp [Shape.mayEmbed]
    omega

def rowsLength (t : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, B => rowLength t (k+1) B + rowsLength t k (B + rowLength t (k+1) B)

/-- Closed form for the next budget after the descending rows of a fixed stem. -/
theorem rows_next_budget (t k B : Nat) (hB : t+2*k+1 ≤ B) :
    B + rowsLength t k B + 2 = t + 2^k * (B-t-2*k+2) := by
  induction k generalizing B with
  | zero => simp [rowsLength]; omega
  | succ k ih =>
    let L := rowLength t (k+1) B
    have hL : L = B-t-2*(k+1) := rfl
    have hfit : t+2*k+1 ≤ B+L := by omega
    have ih' := ih (B+L) hfit
    have harg : B+L-t-2*k+2 = 2*(B-t-2*(k+1)+2) := by omega
    rw [harg, ← Nat.mul_assoc, ← Nat.pow_succ] at ih'
    simpa only [rowsLength, Nat.add_assoc] using ih'

def rows (t : Nat) : (k B : Nat) → (t+2*k+1 ≤ B) → Segment B (rowsLength t k B) (Rows t k)
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | k+1, B, hB => by
    let s := row t (k+1) B (by omega) hB
    let r := rows t k (B+rowLength t (k+1) B) (by omega)
    exact (s.append r (by
      intro p q hp hq
      cases p <;> cases q <;> simp [Row, Rows, Shape.mayEmbed] at *
      case fork.fork => omega)).weaken (by
        intro p hp
        cases p <;> simp [Row, Rows] at *
        case fork => rcases hp with h | h <;> exact ⟨h.1, by omega⟩)

def Chains : Shape → Prop
  | .chain _ => True
  | _ => False

def chains (B : Nat) : Segment B B Chains where
  get i := .chain (B-i.val)
  fits i := by simp [Shape.size]; omega
  valid i := by have := i.isLt; simp [Shape.valid]; omega
  member _ := by trivial
  bad i j hij := by
    have hj := j.isLt
    have lt : i.val < j.val := hij
    simp [Shape.mayEmbed]
    omega

def prefixGet (i : Fin 8) : Shape :=
  match i.val with
  | 0 => .star
  | 1 => .comb
  | 2 => .fork 3 1 1
  | 3 => .fork 2 2 2
  | 4 => .fork 2 4 1
  | 5 => .fork 2 3 1
  | 6 => .fork 2 2 1
  | _ => .fork 2 1 1

def Prefix : Shape → Prop
  | .star | .comb => True
  | .fork t _ _ => 2 ≤ t
  | _ => False

instance (s : Shape) : Decidable (Prefix s) := by
  cases s <;> unfold Prefix <;> infer_instance

def initial : Segment 4 8 Prefix where
  get := prefixGet
  fits := by decide
  valid := by decide
  member := by decide
  bad := by decide

def NoChains : Shape → Prop
  | .chain _ => False
  | _ => True

theorem rows_length_first : rowsLength 1 5 12 = 83 := by decide

theorem rows_length_second : 95 + rowsLength 0 47 95 = 3*2^47-2 := by decide

def firstPhases : Segment 4 91 (fun s => Prefix s ∨ Rows 1 5 s) := by
  exact initial.append (rows 1 5 12 (by decide)) (by
    intro p q hp hq
    cases p <;> cases q <;> simp [Prefix, Rows, Shape.mayEmbed] at *
    case fork.fork => omega)

def allForkPhases : Segment 4 (91+rowsLength 0 47 95) NoChains := by
  exact (firstPhases.append (rows 0 47 95 (by decide)) (by
    intro p q hp hq
    cases p <;> cases q <;> simp [Prefix, Rows, Shape.mayEmbed] at *
    case fork.fork => rcases hp with h | h <;> omega)).weaken (by
      intro p hp
      cases p <;> simp_all [NoChains, Prefix, Rows])

/-- The eight opening moves, 83 stem-one forks, all admissible rows of stem
    zero in descending short-arm order, and then descending chains. -/
def attaining : Segment 4 (3 * 2^48 - 8) (fun _ => True) := by
  exact (allForkPhases.append (chains (4+(91+rowsLength 0 47 95))) (by
    intro p q hp hq
    cases p <;> cases q <;> simp [NoChains, Chains, Shape.mayEmbed] at *)).weaken (by
      intro _ _; trivial)

end WeakTree3.LowerBound

/-! The proof-to-tree interface for the lower bound. -/
namespace WeakTree3.LowerBound

/-- A realization needs only the necessary direction of the embedding test.
    The target may be more restrictive than the abstract comparison. -/
structure TreeRealization where
  tree : Shape → RootedTree
  size : ∀ s, s.valid → (tree s).vertices.length = s.size
  mayEmbed : ∀ s t, s.valid → t.valid → Embeds (tree s) (tree t) → s.mayEmbed t

/-- Arithmetic, pairwise badness and all index shifts are discharged by `attaining`;
    the only remaining input here is the realization in the target tree model. -/
theorem attaining_of_realization (r : TreeRealization) :
    ∃ trees : Fin (3 * 2^48 - 8) → RootedTree, BoundedBad trees := by
  refine ⟨fun i => r.tree (attaining.get i), ?_, ?_⟩
  · intro i
    rw [r.size (attaining.get i) (attaining.valid i), Nat.add_comm]
    exact attaining.fits i
  · intro i j hij h
    exact attaining.bad i j hij (r.mayEmbed _ _ (attaining.valid i) (attaining.valid j) h)

section Realization

variable (starTree combTree : RootedTree) (forkTree : Nat → Nat → Nat → RootedTree)
  (chainTree : Nat → RootedTree)

/-- Translate the positive arm lengths in the sequence to zero-based tree parameters. -/
def realizeShape : Shape → RootedTree
  | .star => starTree
  | .comb => combTree
  | .fork t a b => forkTree t (a-1) (b-1)
  | .chain h => chainTree (h-1)

/-- Turn tree constructors with their sizes and the necessary embedding rules
    into the realization required by `attaining_of_realization`. -/
def realizationOfConstructors
    (star_size : starTree.vertices.length = 4)
    (comb_size : combTree.vertices.length = 5)
    (fork_size : ∀ t a b, (forkTree t a b).vertices.length = t+a+b+3)
    (chain_size : ∀ h, (chainTree h).vertices.length = h+1)
    (star_comb : ¬ Embeds starTree combTree)
    (star_fork : ∀ t a b, ¬ Embeds starTree (forkTree t a b))
    (star_chain : ∀ h, ¬ Embeds starTree (chainTree h))
    (comb_fork : ∀ t a b, ¬ Embeds combTree (forkTree t a b))
    (comb_chain : ∀ h, ¬ Embeds combTree (chainTree h))
    (fork_fork : ∀ t a b u c d, b ≤ a → d ≤ c →
      Embeds (forkTree t a b) (forkTree u c d) → t ≤ u ∧ a ≤ c ∧ b ≤ d)
    (fork_chain : ∀ t a b h, ¬ Embeds (forkTree t a b) (chainTree h))
    (chain_chain : ∀ h l, Embeds (chainTree h) (chainTree l) → h ≤ l) : TreeRealization where
  tree := realizeShape starTree combTree forkTree chainTree
  size s hs := by
    cases s with
    | star => exact star_size
    | comb => exact comb_size
    | fork t a b =>
      rcases hs with ⟨hb, hba⟩
      simp [realizeShape, Shape.size, fork_size]
      omega
    | chain h =>
      change 1 ≤ h at hs
      simp [realizeShape, Shape.size, chain_size]
      omega
  mayEmbed s t hs ht he := by
    cases s <;> cases t <;> simp [realizeShape] at he <;> simp [Shape.mayEmbed]
    case star.comb => exact star_comb he
    case star.fork => exact star_fork _ _ _ he
    case star.chain => exact star_chain _ he
    case comb.fork => exact comb_fork _ _ _ he
    case comb.chain => exact comb_chain _ he
    case fork.fork t a b u c d =>
      rcases hs with ⟨hb, hba⟩
      rcases ht with ⟨hd, hdc⟩
      have ⟨htu, hac, hbd⟩ :=
        fork_fork t (a-1) (b-1) u (c-1) (d-1) (by omega) (by omega) he
      exact ⟨htu, by omega, by omega⟩
    case fork.chain => exact fork_chain _ _ _ _ he
    case chain.chain h l =>
      change 1 ≤ h at hs
      change 1 ≤ l at ht
      have hh := chain_chain (h-1) (l-1) he
      omega

end Realization

end WeakTree3.LowerBound

/-! The lower bound in the actual rooted-tree model. -/
namespace WeakTree3.LowerBound

noncomputable def actualRealization : TreeRealization :=
  realizationOfConstructors starTree combTree forkTree chainTree
    (by simpa only using starTree_size)
    (by simpa only using combTree_size)
    (fun t a b => by simpa only using forkTree_size t a b)
    (fun h => by simpa only using chainTree_size h)
    not_starTree_embeds_combTree
    (fun _ _ _ => not_starTree_embeds_forkTree)
    (fun _ => not_starTree_embeds_chainTree)
    (fun _ _ _ => not_combTree_embeds_forkTree)
    (fun _ => not_combTree_embeds_chainTree)
    (fun _ _ _ _ _ _ => forkTree_embeds_le)
    (fun _ _ _ _ => not_forkTree_embeds_chainTree)
    (fun _ _ => chainTree_embeds_iff.mp)

noncomputable def rootedSequence (i : Fin (3 * 2^48 - 8)) : RootedTree :=
  actualRealization.tree (attaining.get i)

theorem rootedSequence_bad : BoundedBad rootedSequence := by
  constructor
  · intro i
    change (actualRealization.tree (attaining.get i)).vertices.length ≤ i.val+4
    rw [actualRealization.size _ (attaining.valid i), Nat.add_comm]
    exact attaining.fits i
  · intro i j hij h
    exact attaining.bad i j hij
      (actualRealization.mayEmbed _ _ (attaining.valid i) (attaining.valid j) h)

theorem tree3_lower_bound :
    ∃ trees : Fin (3 * 2^48 - 8) → RootedTree, BoundedBad trees :=
  ⟨rootedSequence, rootedSequence_bad⟩

end WeakTree3.LowerBound


open WeakTree3

theorem solution :
    ∃ trees : Fin (3 * 2^48 - 8) → WeakTree3.RootedTree,
      WeakTree3.BoundedBad trees := by
  exact WeakTree3.LowerBound.tree3_lower_bound

