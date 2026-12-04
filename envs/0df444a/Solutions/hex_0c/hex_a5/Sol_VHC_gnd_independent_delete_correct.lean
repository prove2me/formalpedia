-- Prove2me | solution 1 for VHC.gnd_independent_delete_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T02:21:19.404716+00:00
-- url     : https://prove2.me/submissions/e7080ae7-3f94-4298-8cde-7c969ec054c1

import Definitions.hex_dc.hex_7d.Def_VHC_Elections


namespace VHC.DeleteClique
abbrev Edges := List (ℕ × ℕ)
def clique (E : Edges) (K : Finset ℕ) := ∀ a∈K, ∀ b∈K, a≠b → (a,b)∈E ∨ (b,a)∈E

/-- The join graph has the complementary edges on the original side, every
cross edge, and an independent set on the new side. -/
def joinEdges (V T : List ℕ) (E : Edges) : Edges :=
  ((V.product V).filter fun (a,b) => a≠b ∧ (a,b)∉E ∧ (b,a)∉E) ++ V.product T

private theorem mem_join {V T : List ℕ} {E : Edges} {a b : ℕ} :
    (a,b)∈joinEdges V T E ↔
    (a∈V ∧ b∈V ∧ a≠b ∧ (a,b)∉E ∧ (b,a)∉E) ∨ (a∈V ∧ b∈T) := by
  simp [joinEdges,and_assoc]

theorem loopless (V T : List ℕ) (E : Edges) (sep : Disjoint V.toFinset T.toFinset) :
    Loopless (joinEdges V T E) := by
  rintro ⟨a,b⟩ edge
  rcases mem_join.mp edge with h|h
  · exact h.2.2.1
  · intro e; change a=b at e; subst b
    exact Finset.disjoint_left.mp sep (by simpa using h.1) (by simpa using h.2)

private theorem left_iff {V T : List ℕ} {E : Edges} {K S : Finset ℕ}
    (sep : Disjoint V.toFinset T.toFinset) (hK : K⊆V.toFinset) :
    IsIndependent S (joinEdges V T E) K ↔ K⊆S ∧ clique E K := by
  constructor
  · rintro ⟨sub,no⟩; refine ⟨sub,?_⟩
    intro a ha b hb hne
    by_contra! h
    exact no (a,b) (mem_join.mpr (Or.inl ⟨by simpa using hK ha,by simpa using hK hb,hne,h.1,h.2⟩)) ⟨ha,hb⟩
  · rintro ⟨sub,cl⟩; refine ⟨sub,?_⟩
    rintro ⟨a,b⟩ edge ⟨ha,hb⟩
    rcases mem_join.mp edge with h|h
    · exact (cl a ha b hb h.2.2.1).elim h.2.2.2.1 h.2.2.2.2
    · exact Finset.disjoint_left.mp sep (hK hb) (by simpa using h.2)

private theorem side {V T : List ℕ} {E : Edges} {K S : Finset ℕ} (hS : S⊆V.toFinset∪T.toFinset)
    (ind : IsIndependent S (joinEdges V T E) K) :
    K⊆V.toFinset ∨ K⊆T.toFinset := by
  by_cases left : K⊆V.toFinset
  · exact Or.inl left
  · obtain ⟨b,hb,hbv⟩ := Finset.not_subset.mp left
    have bt := (Finset.mem_union.mp (hS (ind.1 hb))).resolve_left hbv
    refine Or.inr (fun a ha => ?_)
    rcases Finset.mem_union.mp (hS (ind.1 ha)) with av|at'
    · exact False.elim (ind.2 (a,b) (mem_join.mpr (Or.inr ⟨by simpa using av,by simpa using bt⟩)) ⟨ha,hb⟩)
    · exact at'

/-- Allowing deletions on the new side creates no extra yes-instances. Any
maximum independent set containing its distinguished vertex has size at most
the original size of that side. -/
theorem transfer (V T : List ℕ) (E : Edges) (k p : ℕ)
    (sep : Disjoint V.toFinset T.toFinset) (hp : p∈T.toFinset) :
    (∃ W : Finset ℕ, W⊆V.toFinset ∧ W.card≤k ∧
        ∀ K⊆V.toFinset \ W, clique E K → K.card≤T.toFinset.card) ↔
    ∃ W : Finset ℕ, W⊆V.toFinset∪T.toFinset ∧ W.card≤k ∧
      InMaxIndependent ((V.toFinset∪T.toFinset) \ W) (joinEdges V T E) p := by
  constructor
  · rintro ⟨W,sub,wk,bound⟩
    refine ⟨W,sub.trans Finset.subset_union_left,wk,T.toFinset,?_,hp,?_⟩
    · constructor
      · intro a ha
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha,fun h => Finset.disjoint_left.mp sep (sub h) ha⟩
      · rintro ⟨a,b⟩ edge ⟨ha,hb⟩
        have av : a∈V := (mem_join.mp edge).elim And.left And.left
        exact Finset.disjoint_left.mp sep (by simpa using av) ha
    · intro J hJ
      rcases side Finset.sdiff_subset hJ with jv|jt
      · apply bound J
        · intro a ha; exact Finset.mem_sdiff.mpr ⟨jv ha,(Finset.mem_sdiff.mp (hJ.1 ha)).2⟩
        · exact ((left_iff sep jv).mp hJ).2
      · exact Finset.card_le_card jt
  · rintro ⟨W,_,wk,I,hI,pi,bound⟩
    refine ⟨W∩V.toFinset,Finset.inter_subset_right,(Finset.card_le_card Finset.inter_subset_left).trans wk,?_⟩
    have it := (side Finset.sdiff_subset hI).resolve_left (fun iv => Finset.disjoint_left.mp sep (iv pi) hp)
    intro K hK cl
    have kv := hK.trans Finset.sdiff_subset
    apply (bound K _).trans (Finset.card_le_card it)
    apply (left_iff sep kv).mpr
    refine ⟨?_,cl⟩
    intro a ha
    have hh := Finset.mem_sdiff.mp (hK ha)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hh.1,fun aw => hh.2 (Finset.mem_inter.mpr ⟨aw,hh.1⟩)⟩

abbrev GraphInput := List ℕ × Edges × ℕ × ℕ

private def yesInstance : GraphInput := ([0],[],0,0)
private def noInstance : GraphInput := ([],[],0,0)

private theorem yes_spec : ISMemberDelete yesInstance := by
  refine ⟨by simp [yesInstance,Loopless],by decide,∅,by simp,by simp,({0} : Finset ℕ),?_,by simp,?_⟩
  · simp [IsIndependent,yesInstance]
  · intro J hj
    apply Finset.card_le_card
    simpa [yesInstance] using hj.1

private theorem no_spec : ¬ ISMemberDelete noInstance := by simp [ISMemberDelete,noInstance]

private theorem zero_iff (V : List ℕ) (E : Edges) (k : ℕ) :
    GNodeDeletion (V,E,k,0) ↔ Loopless E ∧ V.toFinset.card≤k := by
  constructor
  · rintro ⟨hl,W,sub,wk,bound⟩
    have vsub : V.toFinset⊆W := by
      intro a ha; by_contra h
      have small := bound {a} (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨ha,h⟩))
        (by intro x hx y hy neq; simp only [Finset.mem_singleton] at hx hy; exact (neq (hx.trans hy.symm)).elim)
      simp at small
    exact ⟨hl,(Finset.card_le_card vsub).trans wk⟩
  · rintro ⟨hl,h⟩
    refine ⟨hl,V.toFinset,Finset.Subset.rfl,h,?_⟩
    intro K sub _
    simpa using Finset.card_le_card sub

def transform : GraphInput → GraphInput := fun ⟨V,E,k,l⟩ =>
  if E.all (fun e => decide (e.1≠e.2)) then
    if l=0 then (if V.toFinset.card≤k then yesInstance else noInstance)
    else
      let offset := V.sum+1
      let T := List.range' offset l
      (V++T,joinEdges V T E,k,offset)
  else noInstance

theorem correct (g : GraphInput) : GNodeDeletion g ↔ ISMemberDelete (transform g) := by
  obtain ⟨V,E,k,l⟩ := g
  have valid : E.all (fun e => decide (e.1≠e.2)) ↔ Loopless E := by simp [Loopless]
  by_cases hl : Loopless E
  · rw [transform,if_pos (valid.2 hl)]
    by_cases z : l=0
    · subst l
      rw [if_pos rfl,zero_iff]
      by_cases small : V.toFinset.card≤k <;> simp [small,hl,yes_spec,no_spec]
    · rw [if_neg z]
      let offset := V.sum+1
      let T := List.range' offset l
      have sum_bound (a : ℕ) (vs : List ℕ) (h : a∈vs) : a≤vs.sum := by
        induction vs with
        | nil => simp at h
        | cons b bs ih => rcases List.mem_cons.mp h with rfl|mem
                          · simp
                          · have := ih mem; simp <;> omega
      have sep : Disjoint V.toFinset T.toFinset := by
        apply Finset.disjoint_left.mpr
        intro a av at'
        have av' := sum_bound a V (by simpa using av)
        have range : offset≤a := (List.mem_range'_1.mp (by simpa [T] using at' : a∈List.range' offset l)).1
        dsimp [offset] at range <;> omega
      have hp : offset∈T.toFinset := by simp [T] <;> omega
      have card : T.toFinset.card=l := by
        rw [List.toFinset_card_of_nodup (List.nodup_range' (s := offset) (n := l) 1)]
        exact List.length_range'
      change (Loopless E ∧ _) ↔ Loopless (joinEdges V T E) ∧ offset∈V++T ∧ _
      rw [and_iff_right hl,and_iff_right (loopless V T E sep),and_iff_right (List.mem_append_right V (List.mem_toFinset.mp hp))]
      simp only [List.toFinset_append]
      simpa only [card,clique] using transfer V T E k offset sep hp
  · rw [transform,if_neg (fun e => hl (valid.1 e))]
    simp [GNodeDeletion,hl,no_spec]

end VHC.DeleteClique

open CookPvsNP VHC
theorem solution : ∀ (V : List ℕ) (E : List (ℕ × ℕ)) (k l : ℕ),
  GNodeDeletion (V,E,k,l) ↔ ISMemberDelete
    (if E.all (fun e => decide (e.1≠e.2)) then
       if l=0 then (if V.toFinset.card≤k then ([0],[],0,0) else ([],[],0,0))
       else let offset := V.sum+1
            let T := List.range' offset l
            let comp := (V.product V).filter (fun (a,b) => a≠b ∧ (a,b)∉E ∧ (b,a)∉E)
            (V++T,comp ++ V.product T,k,offset)
     else ([],[],0,0)) := fun V E k l => VHC.DeleteClique.correct (V,E,k,l)
