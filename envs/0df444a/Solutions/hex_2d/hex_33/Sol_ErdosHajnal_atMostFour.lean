-- Prove2me | solution 1 for ErdosHajnal.atMostFour
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-01T05:00:32.644985+00:00
-- url     : https://prove2.me/submissions/4a19d724-7553-4d8a-bc94-5cc1a5954ea1

import Mathlib
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal

set_option autoImplicit false

open SimpleGraph


section -- P4Split


open SimpleGraph Set
universe u
namespace EHSmall

private theorem crossing {V : Type*} {G : SimpleGraph V} {P : V → Prop} {x y : V}
    (hw : G.Reachable x y) (hx : P x) (hy : ¬ P y) :
    ∃ a b, G.Reachable x a ∧ G.Adj a b ∧ P a ∧ ¬ P b := by
  classical
  obtain ⟨walk⟩ := hw
  induction walk with
  | nil => exact (hy hx).elim
  | @cons u v w huv path ih =>
    by_cases hv : P v
    · obtain ⟨a,b,hr,hab,ha,hb⟩ := ih hv hy
      exact ⟨a,b,huv.reachable.trans hr,hab,ha,hb⟩
    · exact ⟨u,v,(SimpleGraph.Reachable.refl _),huv,hx,hv⟩

private theorem inducedP4 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h01 : G.Adj a b) (h12 : G.Adj b c) (h23 : G.Adj c d)
    (h02 : ¬ G.Adj a c) (h03 : ¬ G.Adj a d) (h13 : ¬ G.Adj b d) (hne : a ≠ d) :
    pathGraph 4 ⊴ G := by
  classical
  have e01 := h01.ne
  have e12 := h12.ne
  have e23 := h23.ne
  have e02 : a ≠ c := by rintro rfl; exact h03 h23
  have e13 : b ≠ d := by rintro rfl; exact h03 h01
  let f : Fin 4 → V := ![a,b,c,d]
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  · intro i j
    change G.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j
    fin_cases i <;> fin_cases j <;> simp_all [f, pathGraph_adj, G.adj_comm]

private theorem comp_has_neighbor {V : Type*} {G : SimpleGraph V} (hg : G.Preconnected)
    (v : V) (u : ({v}ᶜ : Set V)) :
    ∃ x : ({v}ᶜ : Set V), (G.induce {v}ᶜ).Reachable u x ∧ G.Adj v x.val := by
  classical
  let J := G.induce ({v}ᶜ : Set V)
  let P (a : V) := ∃ h : a ∈ ({v}ᶜ : Set V), J.Reachable u ⟨a,h⟩
  have hu : P u.val := ⟨u.prop,SimpleGraph.Reachable.refl _⟩
  have hv : ¬ P v := by rintro ⟨h,_⟩; simpa using h
  obtain ⟨a,b,_,hab,⟨ha,ha'⟩,hb⟩ := crossing (hg u.val v) hu hv
  have he : b = v := by
    by_contra hb'
    have hmem : b ∈ ({v}ᶜ : Set V) := by simpa using hb'
    have hEdge : J.Adj ⟨a,ha⟩ ⟨b,hmem⟩ := hab
    exact hb ⟨hmem,ha'.trans hEdge.reachable⟩
  exact ⟨⟨a,ha⟩,ha',he ▸ hab.symm⟩

private theorem p4_self_complementary : pathGraph 4 ⊴ (pathGraph 4)ᶜ := by
  let f : Fin 4 → Fin 4 := ![1,3,0,2]
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  · intro i j
    change (pathGraph 4)ᶜ.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j
    fin_cases i <;> fin_cases j <;> simp [f, pathGraph_adj, SimpleGraph.compl_adj]

theorem p4_free_compl {V : Type*} (G : SimpleGraph V) (h : ¬pathGraph 4 ⊴ G) :
    ¬pathGraph 4 ⊴ Gᶜ := by
  intro h'
  have hc : (pathGraph 4)ᶜ ⊴ G := by
    simpa only [compl_compl] using (compl_isIndContained_compl.mpr h')
  exact h (p4_self_complementary.trans hc)

private theorem induce_compl_eq {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (G.induce S)ᶜ = Gᶜ.induce S := by
  ext x y
  simp [SimpleGraph.compl_adj, Subtype.ext_iff]

private theorem p4_extension {V : Type*} [Fintype V] {G : SimpleGraph V} (hg : G.Preconnected)
    (hc : Gᶜ.Preconnected) (v : V) (hsmall : 1 < Fintype.card (α := V))
    (hcut : ¬(Gᶜ.induce ({v}ᶜ : Set V)).Preconnected) : pathGraph 4 ⊴ G := by
  classical
  let J := Gᶜ.induce ({v}ᶜ : Set V)
  have hn : ∃ u : V, u ≠ v := by
    letI := Fintype.one_lt_card_iff_nontrivial.mp hsmall
    exact exists_ne v
  obtain ⟨u,hu⟩ := hn
  obtain ⟨a,ha⟩ := (hg v u).nonempty_neighborSet_left hu.symm
  let a' : ({v}ᶜ : Set V) := ⟨a,by simpa using ha.ne.symm⟩
  have hbad : ∃ b, ¬ J.Reachable a' b := by
    by_contra! hall
    exact hcut fun x y => (hall x).symm.trans (hall y)
  obtain ⟨b,hb⟩ := hbad
  obtain ⟨b',hb',hvb⟩ := comp_has_neighbor hc v b
  obtain ⟨t,ht,hvt⟩ := comp_has_neighbor hc v a'
  let P (x : ({v}ᶜ : Set V)) := G.Adj v x.val
  have hnt : ¬ P t := hvt.2
  obtain ⟨x,y,hx,hxy,hvx,hvy⟩ := crossing ht (show P a' from ha) hnt
  have hnotax : ¬J.Reachable a' b' := fun h => hb (h.trans hb'.symm)
  have hxb : ¬J.Reachable x b' := fun h => hnotax (hx.trans h)
  have hyb : ¬J.Reachable y b' := fun h => hxb (hxy.reachable.trans h)
  have heb (w : ({v}ᶜ : Set V)) (h : ¬J.Reachable w b') : G.Adj w.val b'.val := by
    by_contra hno
    have hne : w.val ≠ b'.val := fun e => h (Subtype.ext e ▸ SimpleGraph.Reachable.refl w)
    exact h ((show J.Adj w b' from ⟨hne,hno⟩).reachable)
  apply inducedP4 hvx (heb x hxb) (heb y hyb).symm hvb.2 hvy hxy.2
  exact fun e => (show y.val ∉ ({v} : Set V) from y.prop) (Set.mem_singleton_iff.mpr e.symm)

theorem p4_free_split {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hlarge : 1 < Fintype.card V) (hfree : ¬pathGraph 4 ⊴ G) :
    ¬ G.Preconnected ∨ ¬ Gᶜ.Preconnected := by
  classical
  let n := Fintype.card V
  have hn : Fintype.card V = n := rfl
  clear_value n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_contra! hh
    obtain ⟨hg,hc⟩ := hh
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hlarge
    let gc : G.Connected := ⟨hg⟩
    obtain ⟨v,hv⟩ := gc.exists_connected_induce_compl_singleton_of_finite_nontrivial
    let S : Set V := {v}ᶜ
    let J := G.induce S
    have hs : Fintype.card S = n-1 := by
      change Fintype.card {x : V // ¬ x ∈ ({v} : Set V)} = n-1
      have h1 : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl (fun x : V => x ∈ ({v} : Set V)), h1, hn]
    have hne : 1 < Fintype.card S := by
      obtain ⟨z,hz⟩ := exists_ne v
      obtain ⟨a,ha⟩ := (hg v z).nonempty_neighborSet_left hz.symm
      obtain ⟨b,hb⟩ := (hc v z).nonempty_neighborSet_left hz.symm
      change G.Adj v a at ha
      change Gᶜ.Adj v b at hb
      let a' : S := ⟨a,by simpa [S] using ha.ne.symm⟩
      let b' : S := ⟨b,by simpa [S] using hb.ne.symm⟩
      have hab : a' ≠ b' := by
        intro e
        have ev : a = b := congrArg (fun t : S => t.val) e
        rw [← ev] at hb
        exact hb.2 ha
      letI : Nontrivial S := ⟨⟨a',b',hab⟩⟩
      exact Fintype.one_lt_card
    have hsub : ¬pathGraph 4 ⊴ J :=
      fun h => hfree (h.trans (Embedding.induce S).isIndContained)
    have hp := ih (Fintype.card S) (by omega) J hne hsub rfl
    have hcut : ¬(Gᶜ.induce S).Preconnected := by
      rw [← induce_compl_eq]
      exact hp.resolve_left (fun h => h hv.preconnected)
    exact hfree (p4_extension hg hc v hlarge hcut)

#print axioms p4_free_split

end EHSmall

end

section -- P4Product


open SimpleGraph Set
universe u
namespace EHSmall

private theorem map_clique {V : Type*} {U : Type*} {G : SimpleGraph V} {H : SimpleGraph U}
    (f : G ↪g H) {s : Finset V} (hs : G.IsClique s) : H.IsClique (s.map f.toEmbedding) := by
  intro x hx y hy hne
  obtain ⟨x',hx',rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y',hy',rfl⟩ := Finset.mem_map.mp hy
  exact f.map_adj_iff.mpr (hs hx' hy' (fun e => hne (congrArg f e)))

private theorem cliqueNum_le_of_embedding {V U : Type*} [Fintype V] [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph U} (e : G ↪g H) : G.cliqueNum ≤ H.cliqueNum := by
  obtain ⟨s,hs,hc⟩ := G.exists_isNClique_cliqueNum
  have h := (map_clique e hs).card_le_cliqueNum
  simpa only [Finset.card_map, hc] using h

private theorem product_join_indep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
    (hcross : ∀ x ∈ S, ∀ y ∈ Sᶜ, ¬ G.Adj x y) :
    (G.induce S)ᶜ.cliqueNum + (G.induce Sᶜ)ᶜ.cliqueNum ≤ Gᶜ.cliqueNum := by
  classical
  obtain ⟨s,hs,hsCard⟩ := (G.induce S)ᶜ.exists_isNClique_cliqueNum
  obtain ⟨t,ht,htCard⟩ := (G.induce Sᶜ)ᶜ.exists_isNClique_cliqueNum
  let f : (G.induce S)ᶜ ↪g Gᶜ := Embedding.complEquiv (Embedding.induce S)
  let g : (G.induce Sᶜ)ᶜ ↪g Gᶜ := Embedding.complEquiv (Embedding.induce Sᶜ)
  let a := s.map f.toEmbedding
  let b := t.map g.toEmbedding
  have hA (x : V) (hx : x ∈ a) : x ∈ S := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    exact u.prop
  have hB (x : V) (hx : x ∈ b) : x ∈ Sᶜ := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    exact u.prop
  have ha : Gᶜ.IsClique a := map_clique f hs
  have hb : Gᶜ.IsClique b := map_clique g ht
  have dis : Disjoint a b := Finset.disjoint_left.mpr (fun x hx hy => hB x hy (hA x hx))
  have hh : Gᶜ.IsClique (↑(a ∪ b) : Set V) := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact ha hx hy hne
    · exact ⟨hne,hcross x (hA x hx) y (hB y hy)⟩
    · exact ⟨hne, fun h => hcross y (hA y hy) x (hB x hx) h.symm⟩
    · exact hb hx hy hne
  have H := hh.card_le_cliqueNum
  rw [Finset.card_union_of_disjoint dis] at H
  simpa only [a,b,Finset.card_map,hsCard,htCard] using H

private theorem split_product {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : ¬ G.Preconnected)
    (smaller : ∀ (S : Set V) [Fintype S], Fintype.card S < Fintype.card V →
      Fintype.card S ≤ (G.induce S).cliqueNum * (G.induce S)ᶜ.cliqueNum) :
    Fintype.card V ≤ G.cliqueNum * Gᶜ.cliqueNum := by
  classical
  change ¬ (∀ x y, G.Reachable x y) at h
  push_neg at h
  obtain ⟨u,v,hn⟩ := h
  let S : Set V := fun z => G.Reachable u z
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype (Sᶜ : Set V) := Fintype.ofFinite (Sᶜ : Set V)
  have posS : 0 < Fintype.card S := by
    letI : Nonempty S := ⟨⟨u,SimpleGraph.Reachable.refl _⟩⟩
    exact Fintype.card_pos
  have posT : 0 < Fintype.card (Sᶜ : Set V) := by
    letI : Nonempty (Sᶜ : Set V) := ⟨⟨v,hn⟩⟩
    exact Fintype.card_pos
  have he : Fintype.card S + Fintype.card (Sᶜ : Set V) = Fintype.card V := by
    rw [Fintype.card_compl_set]
    exact Nat.add_sub_of_le (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  have hs := smaller S (by omega)
  have ht := smaller (Sᶜ : Set V) (by omega)
  have cross (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ Sᶜ) : ¬G.Adj x y :=
    fun hadj => hy (hx.trans hadj.reachable)
  calc
    Fintype.card V = Fintype.card S + Fintype.card (Sᶜ : Set V) := he.symm
    _ ≤ (G.induce S).cliqueNum * (G.induce S)ᶜ.cliqueNum +
        (G.induce Sᶜ).cliqueNum * (G.induce Sᶜ)ᶜ.cliqueNum := Nat.add_le_add hs ht
    _ ≤ G.cliqueNum * ((G.induce S)ᶜ.cliqueNum + (G.induce Sᶜ)ᶜ.cliqueNum) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (cliqueNum_le_of_embedding (Embedding.induce S)))
        (Nat.mul_le_mul_right _ (cliqueNum_le_of_embedding (Embedding.induce Sᶜ)))
    _ ≤ G.cliqueNum * Gᶜ.cliqueNum := Nat.mul_le_mul_left _ (product_join_indep G S cross)

theorem p4_free_product {V : Type u} [Fintype V] (G : SimpleGraph V) (hfree : ¬pathGraph 4 ⊴ G) :
    Fintype.card V ≤ G.cliqueNum * Gᶜ.cliqueNum := by
  classical
  let n := Fintype.card V
  have he : Fintype.card V = n := rfl
  clear_value n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases small : Fintype.card V ≤ 1
    · by_cases hz : Fintype.card V = 0
      · simp [hz]
      · letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨v⟩ := ‹Nonempty V›
        have pos (J : SimpleGraph V) : 1 ≤ J.cliqueNum := by
          have hc : J.IsClique (↑({v} : Finset V) : Set V) := by simp
          simpa using hc.card_le_cliqueNum
        exact small.trans (by simpa using Nat.mul_le_mul (pos G) (pos Gᶜ))
    · have hstep (J : SimpleGraph V) (hf : ¬pathGraph 4 ⊴ J) (hj : ¬ J.Preconnected) :
          Fintype.card V ≤ J.cliqueNum * Jᶜ.cliqueNum := by
        apply split_product J hj
        intro S _ hS
        have hfS : ¬pathGraph 4 ⊴ J.induce S := fun p => hf (p.trans (Embedding.induce S).isIndContained)
        exact ih (Fintype.card S) (hS.trans_eq he) (J.induce S) hfS rfl
      rcases p4_free_split G (by omega) hfree with hh | hh
      · exact hstep G hfree hh
      · simpa only [compl_compl, mul_comm] using hstep Gᶜ (p4_free_compl G hfree) hh

theorem p4_EH : ErdosHajnalConjectureFor (pathGraph 4) := by
  refine ⟨1/2,by norm_num,?_⟩
  intro V _ G hf
  obtain ⟨s,hcs,hsc⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨t,hct,htc⟩ := Gᶜ.exists_isNClique_cliqueNum
  have hp := p4_free_product G hf
  have cmp (a b : ℕ) (hab : a ≤ b) (hn : Fintype.card V ≤ a*b) :
      ((Fintype.card V : ℕ) : ℝ)^(1/2:ℝ) ≤ (b : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h2 : Fintype.card V ≤ b*b := hn.trans (Nat.mul_le_mul_right _ hab)
    exact_mod_cast (by simpa only [pow_two] using h2 : Fintype.card V ≤ b^2)
  rcases le_total G.cliqueNum Gᶜ.cliqueNum with hc | hc
  · exact ⟨t,Or.inr hct,by simpa only [htc] using cmp _ _ hc hp⟩
  · exact ⟨s,Or.inl hcs,by simpa only [hsc] using cmp _ _ hc (by simpa only [mul_comm] using hp)⟩

#print axioms p4_free_product
#print axioms p4_EH

end EHSmall

end

section -- TwoEdges


open SimpleGraph Set
open scoped BigOperators
noncomputable section
namespace EHSmall

def twoEdges : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ i.val / 2 = j.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem embed_twoEdges {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (eab : G.Adj a b) (ecd : G.Adj c d) (hac : ¬G.Adj a c) (had : ¬G.Adj a d)
    (hbc : ¬G.Adj b c) (hbd : ¬G.Adj b d) : twoEdges ⊴ G := by
  classical
  have n₁ := eab.ne
  have n₂ := ecd.ne
  have n₃ : a ≠ c := by rintro rfl; exact had ecd
  have n₄ : a ≠ d := by rintro rfl; exact hac ecd.symm
  have n₅ : b ≠ c := by rintro rfl; exact hbd ecd
  have n₆ : b ≠ d := by rintro rfl; exact hbc ecd.symm
  let f : Fin 4 → V := ![a,b,c,d]
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  · intro i j
    change G.Adj (f i) (f j) ↔ twoEdges.Adj i j
    fin_cases i <;> fin_cases j <;> simp_all [f, twoEdges, G.adj_comm]

private theorem misses_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q : Finset V) (hQ : G.IsNClique G.cliqueNum Q) {x : V} (hx : x ∉ Q) :
    ∃ q ∈ Q, ¬G.Adj x q := by
  classical
  by_contra! hh
  have hC : G.IsClique (↑(insert x Q) : Set V) := by
    rw [Finset.coe_insert]
    exact hQ.1.insert (fun y hy _ => hh y hy)
  have h := hC.card_le_cliqueNum
  rw [Finset.card_insert_of_notMem hx, hQ.2] at h
  omega

private theorem uniquely_missed_not_adjacent {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Q : Finset V} (hQ : G.IsNClique G.cliqueNum Q)
    {q x y : V} (hq : q ∈ Q) (hx : x ∉ Q) (hy : y ∉ Q)
    (cx : ∀ z ∈ Q.erase q, G.Adj x z) (cy : ∀ z ∈ Q.erase q, G.Adj y z) : ¬G.Adj x y := by
  intro hxy
  let A := Q.erase q
  have ha : G.IsClique (↑A : Set V) := hQ.1.subset (by intro x hx; exact Finset.mem_of_mem_erase hx)
  have hb : G.IsClique (↑(insert y A) : Set V) := by
    rw [Finset.coe_insert]
    exact ha.insert fun z hz _ => cy z hz
  have hc : G.IsClique (↑(insert x (insert y A)) : Set V) := by
    rw [Finset.coe_insert]
    apply hb.insert
    intro z hz _
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hxy
    · exact cx z hz
  have h := hc.card_le_cliqueNum
  have hy' : y ∉ A := fun hh => hy (Finset.mem_of_mem_erase hh)
  have hx' : x ∉ insert y A := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hxy.ne, fun hh => hx (Finset.mem_of_mem_erase hh)⟩
  rw [Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hy', Finset.card_erase_of_mem hq, hQ.2] at h
  have hp : 0 < G.cliqueNum := hQ.2 ▸ Finset.card_pos.mpr ⟨q,hq⟩
  omega

theorem twoEdges_free_product {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hf : ¬twoEdges ⊴ G) : Fintype.card V ≤ G.cliqueNum^2 * Gᶜ.cliqueNum := by
  classical
  obtain ⟨Q,hQ⟩ := G.exists_isNClique_cliqueNum
  let C (a b : Q) (x : V) : Prop :=
    if a = b then x = a.val ∨ (x ∉ Q ∧ ¬G.Adj x a.val ∧ ∀ z ∈ Q.erase a.val, G.Adj x z)
    else x ∉ Q ∧ ¬G.Adj x a.val ∧ ¬G.Adj x b.val
  let part (p : Q × Q) : Finset V := Finset.univ.filter (C p.1 p.2)
  have mpart {p : Q × Q} {x : V} : x ∈ part p ↔ C p.1 p.2 x := by simp [part]
  have clique (p : Q × Q) : Gᶜ.IsClique (↑(part p) : Set V) := by
    obtain ⟨a,b⟩ := p
    intro x hx y hy hne
    refine ⟨hne,?_⟩
    have hx' := mpart.mp hx
    have hy' := mpart.mp hy
    by_cases hab : a = b
    · subst b
      simp only [C, if_pos rfl] at hx' hy'
      rcases hx' with rfl | hx' <;> rcases hy' with rfl | hy'
      · exact (hne rfl).elim
      · exact fun ha => hy'.2.1 ha.symm
      · exact hx'.2.1
      · exact uniquely_missed_not_adjacent hQ a.prop hx'.1 hy'.1 hx'.2.2 hy'.2.2
    · simp only [C, if_neg hab] at hx' hy'
      intro hxy
      have hab' : a.val ≠ b.val := fun e => hab (Subtype.ext e)
      have eab := hQ.1 a.prop b.prop hab'
      exact hf (embed_twoEdges hxy eab hx'.2.1 hx'.2.2 hy'.2.1 hy'.2.2)
  have covered (x : V) : ∃ p : Q × Q, x ∈ part p := by
    by_cases hx : x ∈ Q
    · let q : Q := ⟨x,hx⟩
      exact ⟨(q,q),mpart.mpr (by simp [C,q])⟩
    · obtain ⟨a,ha,hxa⟩ := misses_clique G Q hQ hx
      let q : Q := ⟨a,ha⟩
      by_cases h : ∀ z ∈ Q.erase a, G.Adj x z
      · exact ⟨(q,q),mpart.mpr (by simp only [C,if_pos rfl]; exact Or.inr ⟨hx,hxa,h⟩)⟩
      · push_neg at h
        obtain ⟨b,hb,hxb⟩ := h
        let u : Q := ⟨b,Finset.mem_of_mem_erase hb⟩
        have hqu : q ≠ u := fun e => (Finset.ne_of_mem_erase hb) (congrArg Subtype.val e).symm
        exact ⟨(q,u),mpart.mpr (by simp only [C,if_neg hqu]; exact ⟨hx,hxa,hxb⟩)⟩
  have hcard (p : Q × Q) : (part p).card ≤ Gᶜ.cliqueNum := (clique p).card_le_cliqueNum
  let parts := (Finset.univ : Finset (Q × Q)).biUnion part
  have hall : (Finset.univ : Finset V) ⊆ parts := by
    intro x _
    obtain ⟨p,hp⟩ := covered x
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,hp⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := by simp
    _ ≤ parts.card := Finset.card_le_card hall
    _ ≤ ∑ p : Q × Q, (part p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Q × Q, Gᶜ.cliqueNum := Finset.sum_le_sum fun p _ => hcard p
    _ = G.cliqueNum^2 * Gᶜ.cliqueNum := by simp [hQ.2, pow_two, mul_assoc]

theorem twoEdges_EH : ErdosHajnalConjectureFor twoEdges := by
  refine ⟨1/3,by norm_num,?_⟩
  intro V _ G hf
  obtain ⟨s,hcs,hsc⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨t,hct,htc⟩ := Gᶜ.exists_isNClique_cliqueNum
  have hprod := twoEdges_free_product G hf
  let n := Fintype.card V
  let m := max G.cliqueNum Gᶜ.cliqueNum
  have hC : n ≤ m^3 := by
    calc
      _ ≤ G.cliqueNum^2 * Gᶜ.cliqueNum := hprod
      _ ≤ m^2*m := Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (le_max_right _ _)
      _ = m^3 := rfl
  have hN : (n : ℝ) ≤ (m : ℝ)^3 := by exact_mod_cast hC
  have hR := Real.rpow_le_rpow (show 0 ≤ (n : ℝ) by positivity) hN (show 0 ≤ (1/3 : ℝ) by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (↑(3 : ℕ) : ℝ)*(1/3:ℝ)=1 by norm_num, Real.rpow_one] at hR
  rcases le_total G.cliqueNum Gᶜ.cliqueNum with h | h
  · exact ⟨t,Or.inr hct,by simpa [m,max_eq_right h,htc,n] using hR⟩
  · exact ⟨s,Or.inl hcs,by simpa [m,max_eq_left h,hsc,n] using hR⟩

#print axioms twoEdges_free_product
#print axioms twoEdges_EH

end EHSmall

end

section -- PolyClosure


open SimpleGraph Set
open scoped BigOperators
noncomputable section
namespace EHSmall

def homNum {V : Type*} (G : SimpleGraph V) : ℕ := max G.cliqueNum Gᶜ.cliqueNum

def PolyHom {W : Type*} (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), ¬H ⊴ G → Fintype.card V ≤ homNum G ^ k

theorem PolyHom.mono_forbidden {U W : Type*} {H : SimpleGraph U} {J : SimpleGraph W} {k : ℕ}
    (h : PolyHom J k) (e : H ⊴ J) : PolyHom H k :=
  fun G hf => h G (fun hh => hf (e.trans hh))

theorem PolyHom.complement {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (h : PolyHom H k) : PolyHom Hᶜ k := by
  intro V _ G hf
  have hfree : ¬H ⊴ Gᶜ := by
    intro he
    exact hf (by simpa only [compl_compl] using (compl_isIndContained_compl.mpr he))
  simpa only [homNum,compl_compl,max_comm] using h Gᶜ hfree

private theorem homNum_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    homNum (G.induce S) ≤ homNum G := by
  have h : (G.induce S)ᶜ = Gᶜ.induce S := by
    ext x y; simp [SimpleGraph.compl_adj,Subtype.ext_iff]
  unfold homNum
  rw [h]
  exact max_le_max (G.cliqueNum_induce_le S) (Gᶜ.cliqueNum_induce_le S)

private theorem attach_isolated {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (w : W) (hiso : ∀ x : W, ¬H.Adj w x) (q : V)
    (e : H.induce ({w}ᶜ : Set W) ↪g G.induce {x | x ≠ q ∧ ¬G.Adj x q}) : H ⊴ G := by
  classical
  let f (x : W) : V := if hx : x = w then q else (e ⟨x,hx⟩).val
  have outside (x : W) (hx : x ≠ w) : f x ≠ q ∧ ¬G.Adj (f x) q := by
    have h := (e ⟨x,hx⟩).prop
    change (e ⟨x,hx⟩).val ≠ q ∧ ¬G.Adj (e ⟨x,hx⟩).val q at h
    simpa only [f,dif_neg hx] using h
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro x y he
    by_cases hx : x = w <;> by_cases hy : y = w
    · exact hx.trans hy.symm
    · exact ((outside y hy).1 (by simpa only [f,dif_pos hx] using he.symm)).elim
    · exact ((outside x hx).1 (by simpa only [f,dif_pos hy] using he)).elim
    · have hval : (e ⟨x,hx⟩).val = (e ⟨y,hy⟩).val := by simpa only [f,dif_neg hx,dif_neg hy] using he
      exact congrArg Subtype.val (e.injective (Subtype.ext hval))
  · intro x y
    change G.Adj (f x) (f y) ↔ H.Adj x y
    by_cases hx : x = w <;> by_cases hy : y = w
    · subst x; subst y; simp
    · subst x
      have h₁ : ¬G.Adj (f w) (f y) := fun h => (outside y hy).2 (by simpa [f] using h.symm)
      exact iff_of_false h₁ (hiso y)
    · subst y
      have h₁ : ¬G.Adj (f x) (f w) := fun h => (outside x hx).2 (by simpa [f] using h)
      exact iff_of_false h₁ (fun h => hiso x h.symm)
    · simp only [f,dif_neg hx,dif_neg hy]
      exact e.map_adj_iff (v := ⟨x,hx⟩) (w := ⟨y,hy⟩)

private theorem exists_nonadj_max_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q : Finset V) (hQ : G.IsNClique G.cliqueNum Q) (x : V) (hx : x ∉ Q) :
    ∃ q ∈ Q, ¬G.Adj x q := by
  classical
  by_contra! h
  have hh : G.IsClique (↑(insert x Q) : Set V) := by
    rw [Finset.coe_insert]
    exact hQ.1.insert (fun y hy _ => h y hy)
  have hc := hh.card_le_cliqueNum
  rw [Finset.card_insert_of_notMem hx,hQ.2] at hc
  omega

private theorem card_le_one_of_homNum_lt_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : homNum G < 2) : Fintype.card V ≤ 1 := by
  classical
  by_contra! hV
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,y,hxy⟩ := exists_pair_ne V
  by_cases ha : G.Adj x y
  · have hc : G.IsClique (↑({x,y} : Finset V) : Set V) := by
      simpa using SimpleGraph.isClique_pair.mpr (fun _ => ha)
    have hK := hc.card_le_cliqueNum
    simp only [Finset.card_pair hxy] at hK
    exact (not_lt_of_ge (hK.trans (le_max_left _ _))) h
  · have eh : Gᶜ.Adj x y := ⟨hxy,ha⟩
    have hc : Gᶜ.IsClique (↑({x,y} : Finset V) : Set V) := by
      simpa using SimpleGraph.isClique_pair.mpr (fun _ => eh)
    have hK := hc.card_le_cliqueNum
    simp only [Finset.card_pair hxy] at hK
    exact (not_lt_of_ge (hK.trans (le_max_right _ _))) h

theorem PolyHom.of_isolated {W : Type*} {H : SimpleGraph W} (w : W) (hiso : ∀ x, ¬H.Adj w x)
    {k : ℕ} (hsmall : PolyHom (H.induce ({w}ᶜ : Set W)) k) : PolyHom H (k+2) := by
  classical
  intro V _ G hf
  let m := homNum G
  by_cases hm : m < 2
  · have hsmall' := card_le_one_of_homNum_lt_two G hm
    by_cases h0 : Fintype.card V = 0
    · simp [h0]
    · letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨x⟩ := ‹Nonempty V›
      have hcl : G.IsClique (↑({x} : Finset V) : Set V) := by simp
      have hK : 1 ≤ G.cliqueNum := by simpa using hcl.card_le_cliqueNum
      exact hsmall'.trans (Nat.one_le_pow _ _ (hK.trans (le_max_left _ _)))
  · obtain ⟨Q,hQ⟩ := G.exists_isNClique_cliqueNum
    let part (q : Q) := insert q.val (Finset.univ.filter fun x => x ≠ q.val ∧ ¬G.Adj x q.val)
    have small (q : Q) : (part q).card ≤ m^k+1 := by
      let S : Set V := {x | x ≠ q.val ∧ ¬G.Adj x q.val}
      letI : Fintype S := Fintype.ofFinite S
      have hfree : ¬H.induce ({w}ᶜ : Set W) ⊴ G.induce S := by
        rintro ⟨f⟩
        exact hf (attach_isolated w hiso q.val f)
      have hk := (hsmall (G.induce S) hfree).trans (Nat.pow_le_pow_left (homNum_induce_le G S) _)
      have hCard : Fintype.card S = (Finset.univ.filter fun x => x ≠ q.val ∧ ¬G.Adj x q.val).card :=
        Fintype.card_of_subtype _ (by intro x; simp [S])
      have hn : q.val ∉ (Finset.univ.filter fun x => x ≠ q.val ∧ ¬G.Adj x q.val) := by simp
      simpa only [part,Finset.card_insert_of_notMem hn,← hCard] using Nat.add_le_add_right hk 1
    have cover (x : V) : ∃ q : Q, x ∈ part q := by
      by_cases hx : x ∈ Q
      · exact ⟨⟨x,hx⟩, by simp [part]⟩
      · obtain ⟨q,hq,hn⟩ := exists_nonadj_max_clique G Q hQ x hx
        exact ⟨⟨q,hq⟩,by simp [part,hn,show x ≠ q from fun e => hx (e.symm ▸ hq)]⟩
    have hall : (Finset.univ : Finset V) ⊆ (Finset.univ : Finset Q).biUnion part := by
      intro x _; obtain ⟨q,hq⟩ := cover x
      exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,hq⟩
    have hsize : m^k+1 ≤ m^k*m := by
      have hK := Nat.one_le_pow k m (by omega)
      calc _ ≤ m^k+m^k := by omega
           _ = m^k*2 := by omega
           _ ≤ m^k*m := Nat.mul_le_mul_left _ (by omega)
    calc
      Fintype.card V = (Finset.univ : Finset V).card := by simp
      _ ≤ ((Finset.univ : Finset Q).biUnion part).card := Finset.card_le_card hall
      _ ≤ ∑ q : Q, (part q).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Q, (m^k+1) := Finset.sum_le_sum fun q _ => small q
      _ = G.cliqueNum * (m^k+1) := by simp [hQ.2]
      _ ≤ m * (m^k*m) := Nat.mul_le_mul (le_max_left _ _) hsize
      _ = m^(k+2) := by simp [pow_add,pow_two]; ring

theorem PolyHom.eh {W : Type*} {H : SimpleGraph W} {k : ℕ} (hk : 0 < k) (h : PolyHom H k) :
    ErdosHajnalConjectureFor H := by
  refine ⟨1/(k:ℝ),by positivity,?_⟩
  intro V _ G hf
  obtain ⟨s,hcs,hsc⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨t,hct,htc⟩ := Gᶜ.exists_isNClique_cliqueNum
  have hp : (Fintype.card V : ℝ) ≤ (homNum G : ℝ)^k := by exact_mod_cast h G hf
  have hR := Real.rpow_le_rpow (show 0 ≤ (Fintype.card V : ℝ) by positivity) hp
    (show 0 ≤ (1/(k:ℝ)) by positivity)
  have he : (k:ℝ)*(1/(k:ℝ)) = 1 := by field_simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), he, Real.rpow_one] at hR
  rcases le_total G.cliqueNum Gᶜ.cliqueNum with h | h
  · exact ⟨t,Or.inr hct,by simpa only [homNum,max_eq_right h,htc] using hR⟩
  · exact ⟨s,Or.inl hcs,by simpa only [homNum,max_eq_left h,hsc] using hR⟩

#print axioms PolyHom.of_isolated
#print axioms PolyHom.eh

end EHSmall

end

section -- SmallClass


open Set SimpleGraph
namespace EHSmall

private def edgeBit (a b c d e f : Bool) (i j : ℕ) : Bool :=
  if min i j = 0 then (if max i j = 1 then a else if max i j = 2 then b else c)
  else if min i j = 1 then (if max i j = 2 then d else e) else f

private def coded (n : ℕ) (a b c d e f : Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ edgeBit a b c d e f i.val j.val = true
  symm := ⟨fun _ _ h => ⟨h.1.symm,by simpa only [edgeBit,min_comm,max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def EmbCheck {n : ℕ} (G : SimpleGraph (Fin n)) (J : SimpleGraph (Fin 4)) :=
  ∃ f : Fin n → Fin 4, (∀ x y, f x = f y → x = y) ∧ ∀ x y, J.Adj (f x) (f y) ↔ G.Adj x y

private def ClassCheck {n : ℕ} (G : SimpleGraph (Fin n)) :=
  (∃ w, ∀ x, ¬G.Adj w x) ∨ (∃ w, ∀ x, w ≠ x → G.Adj w x) ∨
  EmbCheck G (pathGraph 4) ∨ EmbCheck G twoEdges ∨ EmbCheck G twoEdgesᶜ

local instance (n : ℕ) (a b c d e f : Bool) : DecidableRel (coded n a b c d e f).Adj := fun i j => by
  change Decidable (i ≠ j ∧ edgeBit a b c d e f i.val j.val = true)
  infer_instance
local instance : DecidableRel (pathGraph 4).Adj := fun i j => decidable_of_iff _ pathGraph_adj.symm
local instance : DecidableRel twoEdges.Adj := fun i j => by
  change Decidable (i ≠ j ∧ i.val/2=j.val/2)
  infer_instance
local instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Decidable (ClassCheck G) := by
  unfold ClassCheck EmbCheck
  infer_instance

private theorem classify_codes (n : ℕ) (h₁ : 2 ≤ n) (h₂ : n ≤ 4) (a b c d e f : Bool) :
    ClassCheck (coded n a b c d e f) := by
  interval_cases n <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f
  all_goals first
    | exact Or.inl ⟨0, by decide⟩
    | exact Or.inl ⟨1, by decide⟩
    | exact Or.inl ⟨2, by decide⟩
    | exact Or.inl ⟨3, by decide⟩
    | exact Or.inr (Or.inl ⟨0, by decide⟩)
    | exact Or.inr (Or.inl ⟨1, by decide⟩)
    | exact Or.inr (Or.inl ⟨2, by decide⟩)
    | exact Or.inr (Or.inl ⟨3, by decide⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨![0,1,2,3], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![0,1,2,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![0,1,2,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![0,1,3,2], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![0,1,3,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![0,1,3,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![0,2,1,3], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![0,2,1,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![0,2,1,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![0,2,3,1], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![0,2,3,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![0,2,3,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![0,3,1,2], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![0,3,1,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![0,3,1,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![0,3,2,1], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![0,3,2,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![0,3,2,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![1,0,2,3], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![1,0,2,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![1,0,2,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![1,0,3,2], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![1,0,3,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![1,0,3,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![1,2,0,3], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![1,2,0,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![1,2,0,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![1,2,3,0], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![1,2,3,0], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![1,2,3,0], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![1,3,0,2], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![1,3,0,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![1,3,0,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![1,3,2,0], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![1,3,2,0], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![1,3,2,0], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![2,0,1,3], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![2,0,1,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![2,0,1,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![2,0,3,1], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![2,0,3,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![2,0,3,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![2,1,0,3], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![2,1,0,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![2,1,0,3], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![2,1,3,0], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![2,1,3,0], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![2,1,3,0], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![2,3,0,1], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![2,3,0,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![2,3,0,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![2,3,1,0], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![2,3,1,0], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![2,3,1,0], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![3,0,1,2], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![3,0,1,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![3,0,1,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![3,0,2,1], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![3,0,2,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![3,0,2,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![3,1,0,2], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![3,1,0,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![3,1,0,2], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![3,1,2,0], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![3,1,2,0], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![3,1,2,0], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![3,2,0,1], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![3,2,0,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![3,2,0,1], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inl ⟨![3,2,1,0], by decide, by decide⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![3,2,1,0], by decide, by decide⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨![3,2,1,0], by decide, by decide⟩)))

private theorem exists_code (n : ℕ) (h₁ : 2 ≤ n) (h₂ : n ≤ 4) (G : SimpleGraph (Fin n)) :
    ∃ a b c d e f, coded n a b c d e f = G := by
  classical
  interval_cases n
  all_goals
    refine ⟨decide (G.Adj 0 1),decide (G.Adj 0 2),decide (G.Adj 0 3),decide (G.Adj 1 2),
      decide (G.Adj 1 3),decide (G.Adj 2 3),?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coded,edgeBit,G.adj_comm] <;> exact G.adj_comm _ _

private theorem EmbCheck.contained {n : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin 4)}
    (h : EmbCheck G J) : G ⊴ J := by
  obtain ⟨f,hf,hm⟩ := h
  exact ⟨⟨⟨f, fun {i j} h => hf i j h⟩, fun {i j} => hm i j⟩⟩

theorem small_classification {W : Type*} [Fintype W] (H : SimpleGraph W)
    (h₁ : 2 ≤ Fintype.card W) (h₂ : Fintype.card W ≤ 4) :
    (∃ w, ∀ x, ¬H.Adj w x) ∨ (∃ w, ∀ x, w ≠ x → H.Adj w x) ∨
    H ⊴ pathGraph 4 ∨ H ⊴ twoEdges ∨ H ⊴ twoEdgesᶜ := by
  classical
  let e := Fintype.equivFin W
  let G := H.comap e.symm
  let iso : G ≃g H := SimpleGraph.Iso.comap e.symm H
  obtain ⟨a,b,c,d,j,f,henc⟩ := exists_code _ h₁ h₂ G
  have hc : ClassCheck G := henc ▸ classify_codes _ h₁ h₂ a b c d j f
  rcases hc with ⟨w,hw⟩ | ⟨w,hw⟩ | hp | hz | hz
  · left
    refine ⟨iso w, fun x hx => ?_⟩
    obtain ⟨u,rfl⟩ := iso.toEquiv.surjective x
    exact hw u (iso.map_adj_iff.mp hx)
  · right; left
    refine ⟨iso w, fun x hx => ?_⟩
    obtain ⟨u,rfl⟩ := iso.toEquiv.surjective x
    exact iso.map_adj_iff.mpr (hw u (fun h => hx (congrArg iso h)))
  · exact Or.inr (Or.inr (Or.inl (iso.isIndContained'.trans hp.contained)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (iso.isIndContained'.trans hz.contained))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (iso.isIndContained'.trans hz.contained))))

#print axioms small_classification

end EHSmall

end

section -- FourMain


open SimpleGraph Set
namespace EHSmall

private theorem base_poly {W : Type*} [Fintype W] (H : SimpleGraph W) (hs : Fintype.card W ≤ 1) :
    PolyHom H 1 := by
  classical
  intro V _ G hf
  suffices hz : Fintype.card V = 0 by simp [hz]
  by_contra hn
  letI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hs
  letI : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨v⟩ := ‹Nonempty V›
  apply hf
  refine ⟨⟨⟨fun _ => v,fun {_ _} _ => Subsingleton.elim _ _⟩,?_⟩⟩
  intro x y
  have e : x = y := Subsingleton.elim _ _
  subst y
  simp

theorem p4_poly : PolyHom (pathGraph 4) 2 := by
  intro V _ G hf
  have h := p4_free_product G hf
  rw [pow_two]
  exact h.trans (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))

theorem twoEdges_poly : PolyHom twoEdges 3 := by
  intro V _ G hf
  have h := twoEdges_free_product G hf
  rw [show (3 : ℕ) = 2+1 by decide,pow_succ]
  exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (le_max_right _ _))

theorem bound_atMostFour {W : Type} [Fintype W] (H : SimpleGraph W) (hW : Fintype.card W ≤ 4) :
    ∃ k : ℕ, 0 < k ∧ PolyHom H k := by
  classical
  let n := Fintype.card W
  have hn : Fintype.card W = n := rfl
  clear_value n
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases hs : Fintype.card W ≤ 1
    · exact ⟨1,by decide,base_poly H hs⟩
    have cut (J : SimpleGraph W) (w : W) : ∃ k : ℕ, 0 < k ∧ PolyHom (J.induce ({w}ᶜ : Set W)) k := by
      let S : Set W := {w}ᶜ
      have hsize : Fintype.card S = n-1 := by
        change Fintype.card {x : W // x ∉ ({w} : Set W)} = n-1
        have h1 : Fintype.card ({w} : Set W) = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl (fun x : W => x ∈ ({w} : Set W)), h1, hn]
      exact ih (Fintype.card S) (by omega) (J.induce S) (by omega) rfl
    rcases small_classification H (by omega) hW with ⟨w,hw⟩ | ⟨w,hw⟩ | hp | he | he
    · obtain ⟨k,hk,hf⟩ := cut H w
      exact ⟨k+2,by omega,hf.of_isolated w hw⟩
    · have isoW : ∀ x, ¬ Hᶜ.Adj w x := fun x h => h.2 (hw x h.1)
      obtain ⟨k,hk,hf⟩ := cut Hᶜ w
      have hh : PolyHom Hᶜᶜ (k+2) := PolyHom.complement (PolyHom.of_isolated w isoW hf)
      rw [compl_compl] at hh
      exact ⟨k+2,by omega,hh⟩
    · exact ⟨2,by decide,p4_poly.mono_forbidden hp⟩
    · exact ⟨3,by decide,twoEdges_poly.mono_forbidden he⟩
    · exact ⟨3,by decide,PolyHom.mono_forbidden (PolyHom.complement twoEdges_poly) he⟩

theorem at_most_four_checked {W : Type} [Fintype W] (H : SimpleGraph W)
    (hW : Fintype.card W ≤ 4) : ErdosHajnalConjectureFor H := by
  obtain ⟨k,hk,h⟩ := bound_atMostFour H hW
  exact h.eh hk

#print axioms at_most_four_checked

end EHSmall

end

namespace ErdosHajnal

theorem _root_.solution {W : Type} [Fintype W] (H : SimpleGraph W)
    (hW : Fintype.card W ≤ 4) : ErdosHajnalConjectureFor H := EHSmall.at_most_four_checked H hW

end ErdosHajnal

