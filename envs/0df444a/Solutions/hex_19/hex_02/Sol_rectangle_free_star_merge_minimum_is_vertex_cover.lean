-- Prove2me | solution 1 for rectangle_free_star_merge_minimum_is_vertex_cover
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:21:34.072825+00:00
-- url     : https://prove2.me/submissions/04191042-d836-4d4e-9853-0c3f327b3d1c

import Definitions.hex_8b.hex_53.Def_B66P0607

namespace StarMerge
variable {R C : Type*} [DecidableEq R] [DecidableEq C]
variable {E : Finset (Edge R C)}

private theorem coversIff (D : Finset (Vertex R C)) :
    cover E D ↔ ∀ e∈E,∃ v∈D,touch e v := by
  constructor
  · intro h e he
    rcases h e he with a|b
    · exact ⟨Sum.inl e.1,a,Or.inl rfl⟩
    · exact ⟨Sum.inr e.2,b,Or.inr rfl⟩
  · intro h e he
    obtain ⟨v,hv,ht⟩ := h e he
    rcases ht with rfl|rfl
    · exact Or.inl hv
    · exact Or.inr hv

private theorem usedCover (L : Layout E) : cover E (used L) := by
  apply (coversIff _).mpr
  exact fun e he => ⟨L.pivot e,Finset.mem_image_of_mem _ he,L.valid e he⟩

private theorem single {L : Layout E} {e f : Edge R C} (he : e∈E) (hf : f∈E)
    (n : (fiber L (L.pivot e)).card=1) (eq : L.pivot e=L.pivot f) : e=f := by
  apply Finset.card_le_one.mp n.le
  · simp [fiber,he]
  · simp [fiber,hf,eq]

private theorem resIff {L : Layout E} (ht : terminal L) :
    residual E (centers L) = E.filter (fun e => (fiber L (L.pivot e)).card=1) := by
  ext e
  rw [residual,Finset.mem_filter,Finset.mem_filter]
  constructor
  · rintro ⟨he,hn⟩
    have inF : e∈fiber L (L.pivot e) := by simp [fiber,he]
    have u : L.pivot e∈used L := Finset.mem_image_of_mem _ he
    have pos := Finset.card_pos.mpr ⟨e,inF⟩
    refine ⟨he,?_⟩
    by_contra hc
    have hs : L.pivot e∈centers L := Finset.mem_filter.mpr ⟨u,by omega⟩
    rcases L.valid e he with H|H
    · exact hn.1 (H ▸ hs)
    · exact hn.2 (H ▸ hs)
  · rintro ⟨he,hn⟩
    exact ⟨he,fun z => ht.1 e he hn _ z (Or.inl rfl),fun z => ht.1 e he hn _ z (Or.inr rfl)⟩

private theorem terminalIff (L : Layout E) : terminal L ↔
    matching (residual E (centers L)) ∧
      ∀ e∈E, e∉residual E (centers L) → L.pivot e∈centers L := by
  constructor
  · intro h
    rw [resIff h]
    refine ⟨h.2,fun e he hf => ?_⟩
    have mem : e∈fiber L (L.pivot e) := by simp [fiber,he]
    have pos := Finset.card_pos.mpr ⟨e,mem⟩
    have notOne : (fiber L (L.pivot e)).card≠1 := fun z => hf (Finset.mem_filter.mpr ⟨he,z⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he,by omega⟩
  · rintro ⟨m,h⟩
    have s (e : Edge R C) (he : e∈E) (hc : (fiber L (L.pivot e)).card=1) :
        e∈residual E (centers L) := by
      by_contra hn
      have z := (Finset.mem_filter.mp (h e he hn)).2
      omega
    refine ⟨fun e he hc v hv ht => ?_,fun e he f hf v et ft => ?_⟩
    · have z := (Finset.mem_filter.mp (s e he hc)).2
      rcases ht with H|H
      · exact z.1 (H ▸ hv)
      · exact z.2 (H ▸ hv)
    · obtain ⟨ea,eb⟩ := Finset.mem_filter.mp he
      obtain ⟨fa,fb⟩ := Finset.mem_filter.mp hf
      exact m e (s e ea eb) f (s f fa fb) v et ft

private theorem score {L : Layout E} (ht : terminal L) :
    count L=(centers L).card+(residual E (centers L)).card := by
  let S := E.filter (fun e => (fiber L (L.pivot e)).card=1)
  have dfs : Disjoint (centers L) (S.image L.pivot) := by
    apply Finset.disjoint_left.mpr
    intro v hv hs
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
    have a := (Finset.mem_filter.mp (show e∈S from he)).2
    have b := (Finset.mem_filter.mp hv).2
    omega
  have par : used L=centers L ∪ S.image L.pivot := by
    apply Finset.Subset.antisymm
    · intro v hv
      by_cases hc : v∈centers L
      · exact Finset.mem_union_left _ hc
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
        have inp : e∈ fiber L (L.pivot e) := by simp [fiber,he]
        have nh : ¬ 2≤(fiber L (L.pivot e)).card := fun h => hc (Finset.mem_filter.mpr ⟨hv,h⟩)
        have hp := Finset.card_pos.mpr ⟨e,inp⟩
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,by omega⟩))
    · intro v hv
      rcases Finset.mem_union.mp hv with hc|hc
      · exact (Finset.mem_filter.mp hc).1
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hc
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp (show e∈S from he)).1
  have im : (S.image L.pivot).card=S.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    have ca := Finset.mem_filter.mp (show a∈S from ha)
    have cb := Finset.mem_filter.mp (show b∈S from hb)
    exact single (L:=L) ca.1 cb.1 ca.2 he
  unfold count
  rw [par,Finset.card_union_of_disjoint dfs,im,resIff ht]

private theorem starRect (rf : rectangleFree E) {A : Finset (Edge R C)} (hs : A⊆E) (hn : A.Nonempty) :
    rectangular A ↔ ∃ v,∀ e∈A,touch e v := by
  constructor
  · intro hr
    obtain ⟨e,he⟩ := hn
    have aligned (x y : Edge R C) (hx : x∈A) (hy : y∈A) (hrow : x.1≠y.1) : x.2=y.2 := by
      by_contra hcol
      exact rf x.1 y.1 x.2 y.2 hrow hcol (hs hx) (hs (hr x hx y hy)) (hs (hr y hy x hx)) (hs hy)
    by_cases all : ∀ f∈A,f.1=e.1
    · exact ⟨Sum.inl e.1,fun f hf => Or.inl (congrArg Sum.inl (all f hf).symm)⟩
    push_neg at all
    obtain ⟨f,hf,hne⟩ := all
    have ee := aligned f e hf he hne
    refine ⟨Sum.inr e.2,fun t ht => Or.inr (congrArg Sum.inr ?_)⟩
    by_cases eq : t.1=e.1
    · exact (ee.symm.trans (aligned f t hf ht (by simpa [eq] using hne)))
    · exact (aligned t e ht he eq).symm
  · rintro ⟨v,hv⟩ e he f hf
    cases v with
    | inl r =>
      have he' : r=e.1 := by simpa [touch] using hv e he
      have hf' : r=f.1 := by simpa [touch] using hv f hf
      exact (show (e.1,f.2)=f by cases f; simp_all) ▸ hf
    | inr c =>
      have he' : c=e.2 := by simpa [touch] using hv e he
      have hf' : c=f.2 := by simpa [touch] using hv f hf
      exact (show (e.1,f.2)=e by cases e; simp_all) ▸ he

private theorem minCover [Fintype R] [Fintype C] (E : Finset (Edge R C)) :
    ∃ D : Finset (Vertex R C),cover E D ∧ ∀ D',cover E D' → D.card≤D'.card := by
  classical
  let covs : Finset (Finset (Vertex R C)) := Finset.univ.filter (cover E)
  have h : covs.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ => Or.inl (Finset.mem_univ _)⟩⟩
  obtain ⟨D,hD,least⟩ := Finset.exists_min_image covs Finset.card h
  exact ⟨D,(Finset.mem_filter.mp hD).2,fun D' h' => least _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)⟩

private theorem privateEdge {D : Finset (Vertex R C)} (cov : cover E D)
    (least : ∀ D',cover E D' → D.card≤D'.card) {v : Vertex R C} (hv : v∈D) :
    ∃ e∈E, touch e v ∧ ∀ w∈D,touch e w → w=v := by
  classical
  by_contra no
  have c' : cover E (D.erase v) := by
    apply (coversIff _).mpr
    intro e he
    obtain ⟨w,hw,hw'⟩ := (coversIff _).mp cov e he
    by_cases vw : w=v
    · subst w
      have j : ¬∀ u∈D,touch e u → u=v := fun H => no ⟨e,he,hw',H⟩
      push_neg at j
      obtain ⟨u,hu,ht,neq⟩ := j
      exact ⟨u,Finset.mem_erase.mpr ⟨neq,hu⟩,ht⟩
    · exact ⟨w,Finset.mem_erase.mpr ⟨vw,hw⟩,hw'⟩
  exact (not_lt_of_ge (least _ c')) (Finset.card_erase_lt_of_mem hv)

private def fromCover (D : Finset (Vertex R C)) (hc : cover E D) : Layout E where
  pivot e := if Sum.inl e.1∈D then Sum.inl e.1 else Sum.inr e.2
  valid := fun e _ => by by_cases h : Sum.inl e.1∈D <;> simp [touch,h]

private theorem inCover {D : Finset (Vertex R C)} (hc : cover E D) {e : Edge R C} (he : e∈E) :
    (fromCover D hc).pivot e∈D := by
  rcases hc e he with h|h
  · simp [fromCover,h]
  · by_cases h' : Sum.inl e.1∈D <;> simp [fromCover,h,h']

private theorem sameSide {e f g : Edge R C} {w a b : Vertex R C}
    (ew : touch e w) (fw : touch f w) (ea : touch e a) (fb : touch f b)
    (aw : a≠w) (bw : b≠w) (ga : touch g a) (gb : touch g b) : a=b := by
  cases w with
  | inl r =>
    have x : r=e.1 := by simpa [touch] using ew
    have y : r=f.1 := by simpa [touch] using fw
    rcases ea with h|h
    · exact (aw (h.trans (congrArg Sum.inl x.symm))).elim
    · rcases fb with j|j
      · exact (bw (j.trans (congrArg Sum.inl y.symm))).elim
      · rw [h] at ga
        rw [j] at gb
        rw [h,j]
        have aa : e.2=g.2 := by simpa [touch] using ga
        have bb : f.2=g.2 := by simpa [touch] using gb
        simp [aa,bb]
  | inr c =>
    have x : c=e.2 := by simpa [touch] using ew
    have y : c=f.2 := by simpa [touch] using fw
    rcases ea with h|h
    · rcases fb with j|j
      · rw [h] at ga
        rw [j] at gb
        rw [h,j]
        have aa : e.1=g.1 := by simpa [touch] using ga
        have bb : f.1=g.1 := by simpa [touch] using gb
        simp [aa,bb]
      · exact (bw (j.trans (congrArg Sum.inr y.symm))).elim
    · exact (aw (h.trans (congrArg Sum.inr x.symm))).elim

private theorem bestTerminal {D : Finset (Vertex R C)} (cov : cover E D)
    (least : ∀ D',cover E D' → D.card≤D'.card) : terminal (fromCover D cov) := by
  classical
  let L := fromCover D cov
  have priv (e : Edge R C) (he : e∈E) (hc : (fiber L (L.pivot e)).card=1) :
      ∀ w∈D,touch e w → w=L.pivot e := by
    obtain ⟨f,hf,_,h⟩ := privateEdge cov least (inCover cov he)
    have p : L.pivot f=L.pivot e := h _ (inCover cov hf) (L.valid f hf)
    have ef := single he hf hc p.symm
    subst f
    exact h
  have only (e g : Edge R C) (he : e∈E) (hg : g∈E) (hs : (fiber L (L.pivot e)).card=1)
      (one : ∀ w∈D,touch g w → w=L.pivot e) : g=e := by
    exact (single he hg hs (one _ (inCover cov hg) (L.valid g hg)).symm).symm
  constructor
  · intro e he hc v hv hit
    obtain ⟨hused,hcard⟩ := Finset.mem_filter.mp hv
    obtain ⟨f,hf,ff⟩ := Finset.mem_image.mp hused
    have vd : v∈D := ff ▸ inCover cov hf
    rw [priv e he hc v vd hit,hc] at hcard
    omega
  · intro e eS f fS w ew fw
    obtain ⟨he,se⟩ := Finset.mem_filter.mp eS
    obtain ⟨hf,sf⟩ := Finset.mem_filter.mp fS
    by_contra diff
    have aD : L.pivot e∈D := inCover cov he
    have bD : L.pivot f∈D := inCover cov hf
    have ab : L.pivot e≠L.pivot f := fun h => diff (single he hf se h)
    have bad : w∉D := fun hw => ab ((priv e he se _ hw ew).symm.trans (priv f hf sf _ hw fw))
    have wa : L.pivot e≠w := fun h => bad (h ▸ aD)
    have wb : L.pivot f≠w := fun h => bad (h ▸ bD)
    let D' := insert w ((D.erase (L.pivot e)).erase (L.pivot f))
    have ct : D'.card<D.card := by
      have hi : w∉(D.erase (L.pivot e)).erase (L.pivot f) := by simp [Finset.mem_erase,bad]
      have mem : L.pivot f∈D.erase (L.pivot e) := Finset.mem_erase.mpr ⟨ab.symm,bD⟩
      simp [D',Finset.card_insert_of_notMem hi,Finset.card_erase_of_mem mem,Finset.card_erase_of_mem aD]
      have t := Finset.card_pos.mpr ⟨L.pivot f,mem⟩
      rw [Finset.card_erase_of_mem aD] at t
      omega
    have newCover : cover E D' := by
      apply (coversIff _).mpr
      intro g hg
      by_cases hgood : ∃ u∈D',touch g u
      · exact hgood
      have old (v : Vertex R C) (hv : v∈D) (t : touch g v) : v=L.pivot e ∨ v=L.pivot f := by
        by_contra h
        push_neg at h
        exact hgood ⟨v,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h.2,Finset.mem_erase.mpr ⟨h.1,hv⟩⟩),t⟩
      rcases old (L.pivot g) (inCover cov hg) (L.valid g hg) with u|u
      · have covOnly : ∀ v∈D,touch g v → v=L.pivot e := by
          intro v hv hgv
          rcases old v hv hgv with eq|eq
          · exact eq
          · exact False.elim (ab (sameSide ew fw (L.valid e he) (L.valid f hf) wa wb (u ▸ L.valid g hg) (eq ▸ hgv)))
        have eq := only e g he hg se covOnly
        exact False.elim (hgood ⟨w,Finset.mem_insert_self _ _,eq.symm ▸ ew⟩)
      · have covOnly : ∀ v∈D,touch g v → v=L.pivot f := by
          intro v hv hgv
          rcases old v hv hgv with eq|eq
          · exact False.elim (ab (sameSide ew fw (L.valid e he) (L.valid f hf) wa wb (eq ▸ hgv) (u ▸ L.valid g hg)))
          · exact eq
        have eq := only f g hf hg sf covOnly
        exact False.elim (hgood ⟨w,Finset.mem_insert_self _ _,eq.symm ▸ fw⟩)
    exact (not_lt_of_ge (least _ newCover)) ct

end StarMerge

open StarMerge

theorem solution {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (E : Finset (Edge R C)) (rf : rectangleFree E) :
    (∀ A : Finset (Edge R C), A⊆E → A.Nonempty → (rectangular A ↔ ∃ v,∀ e∈A,touch e v)) ∧
    (∀ L : Layout E, (terminal L ↔ matching (residual E (centers L)) ∧
      ∀ e∈E, e∉residual E (centers L) → L.pivot e∈centers L) ∧
      (terminal L → count L=(centers L).card+(residual E (centers L)).card)) ∧
    (∃ D : Finset (Vertex R C), cover E D ∧ (∀ D',cover E D' → D.card≤D'.card) ∧
      (∀ L : Layout E,D.card≤count L) ∧ ∃ L : Layout E,terminal L ∧ count L=D.card) := by
  refine ⟨fun _ ha hn => starRect rf ha hn,fun L => ⟨terminalIff L,score⟩,?_⟩
  obtain ⟨D,hD,least⟩ := minCover E
  let L := fromCover D hD
  have upper : count L≤D.card := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact inCover hD he
  exact ⟨D,hD,least,fun l => least _ (usedCover l),L,bestTerminal hD least,le_antisymm upper (least _ (usedCover L))⟩
