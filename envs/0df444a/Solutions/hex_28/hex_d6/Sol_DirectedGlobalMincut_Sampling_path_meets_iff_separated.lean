-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.path_meets_iff_separated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:59.711174+00:00
-- url     : https://prove2.me/submissions/8a4d8d7d-3f1c-4be1-9b68-873d72568bf9

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace TCN

variable {n m : ℕ}

def Rel (G : Graph n m) (T : Finset (Fin m)) (x y : Fin n) : Prop :=
  ∃ a ∈ T, G.tail a = x ∧ G.head a = y

structure TP (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) : Prop where
  sub : T ⊆ G.arcs
  noroot : ∀ a ∈ T, G.head a ≠ r
  uniq : ∀ v, v ≠ r → ∃! a, a ∈ T ∧ G.head a = v
  reach : ∀ v, Relation.ReflTransGen (Rel G T) r v

lemma tp_of {G : Graph n m} {r : Fin n} {T : Finset (Fin m)} (h : IsTree G r T) : TP G r T := by
  obtain ⟨A, hv, hr, ha⟩ := h
  subst hr ha
  refine ⟨A.arcs_subset, A.root_inDeg, fun v hv' => A.inDeg_one v (by simp [hv]) hv', fun v => ?_⟩
  exact A.reach v (by simp [hv])

variable {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

lemma TP.eq_of_head (h : TP G r T) {a b : Fin m} (ha : a ∈ T) (hb : b ∈ T)
    (hab : G.head a = G.head b) : a = b := by
  obtain ⟨c, _, hc⟩ := h.uniq (G.head a) (h.noroot a ha)
  exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm

lemma TP.not_cyc (h : TP G r T) (x : Fin n) : ¬ Relation.TransGen (Rel G T) x x := by
  have key : ∀ x, Relation.TransGen (Rel G T) x x →
      x ≠ r ∧ ∃ a ∈ T, G.head a = x ∧ Relation.TransGen (Rel G T) (G.tail a) (G.tail a) := by
    intro x hx
    obtain ⟨y, hxy, a, ha, hay, hax⟩ := Relation.TransGen.tail'_iff.1 hx
    refine ⟨fun hxr => h.noroot a ha (hax.trans hxr), a, ha, hax, ?_⟩
    rw [hay]
    exact Relation.TransGen.head' ⟨a, ha, hay, hax⟩ hxy
  have : ∀ u, Relation.ReflTransGen (Rel G T) r u → ¬ Relation.TransGen (Rel G T) u u := by
    intro u hu
    induction hu with
    | refl => intro hc; exact (key r hc).1 rfl
    | @tail s t _ hst ih =>
      obtain ⟨a, ha, has, hat⟩ := hst
      intro hc
      obtain ⟨_, b, hb, hbt, hcb⟩ := key t hc
      have : a = b := h.eq_of_head ha hb (hat.trans hbt.symm)
      subst this
      rw [has] at hcb
      exact ih hcb
  exact this x (h.reach x)

lemma TP.antisymm (h : TP G r T) {x y : Fin n} (hxy : Relation.ReflTransGen (Rel G T) x y)
    (hyx : Relation.ReflTransGen (Rel G T) y x) : x = y := by
  by_contra hne
  rcases Relation.ReflTransGen.cases_head hxy with h1 | ⟨c, hxc, hcy⟩
  · exact hne h1
  · exact h.not_cyc x (Relation.TransGen.head' hxc (hcy.trans hyx))

def Sub (G : Graph n m) (T : Finset (Fin m)) (c u : Fin n) : Prop :=
  Relation.ReflTransGen (Rel G T) c u

lemma TP.not_sub_root (h : TP G r T) {c : Fin n} (hc : c ≠ r) : ¬ Sub G T c r := by
  intro hs
  rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, _, a, ha, _, har⟩
  · exact hc h1.symm
  · exact h.noroot a ha har

lemma TP.sub_step_iff (h : TP G r T) {f e : Fin m} (hf : f ∈ T) (he : e ∈ T) (hne : e ≠ f) :
    Sub G T (G.head f) (G.tail e) ↔ Sub G T (G.head f) (G.head e) := by
  constructor
  · intro hs; exact hs.tail ⟨e, he, rfl, rfl⟩
  · intro hs
    rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, hz, a, ha, haz, hae⟩
    · exact absurd (h.eq_of_head he hf h1) hne
    · have : a = e := h.eq_of_head ha he hae
      subst this
      rw [haz]; exact hz

lemma TP.ureach_sub (h : TP G r T) {f : Fin m} (hf : f ∈ T) {u v : Fin n}
    (huv : UndirectedReach G (T.erase f) u v) :
    (Sub G T (G.head f) u ↔ Sub G T (G.head f) v) := by
  induction huv with
  | refl => exact Iff.rfl
  | @tail s t _ hst ih =>
    obtain ⟨e, he, hst⟩ := hst
    have hne : e ≠ f := Finset.ne_of_mem_erase he
    have heT : e ∈ T := Finset.mem_of_mem_erase he
    have := h.sub_step_iff hf heT hne
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ih, ← h1, ← h2]; exact this
    · rw [ih, ← h1, ← h2]; exact this.symm

lemma TP.mem_path (h : TP G r T) {f e : Fin m} (hf : f ∈ T)
    (hsep : ¬ (Sub G T (G.head f) (G.tail e) ↔ Sub G T (G.head f) (G.head e))) :
    f ∈ pathEdges G T e := by
  classical
  unfold pathEdges
  rw [Finset.mem_filter]
  exact ⟨hf, fun hr => hsep (h.ureach_sub hf hr)⟩

lemma TP.card (h : TP G r T) : T.card = (Finset.univ.erase r).card := by
  apply Finset.card_bij (fun a _ => G.head a)
  · intro a ha; simp [h.noroot a ha]
  · intro a ha b hb hab; exact h.eq_of_head ha hb hab
  · intro v hv
    obtain ⟨a, ⟨ha, hav⟩, _⟩ := h.uniq v (Finset.ne_of_mem_erase hv)
    exact ⟨a, ha, hav⟩



lemma ureach_mono {A B : Finset (Fin m)} (hAB : A ⊆ B) {u v : Fin n}
    (h : UndirectedReach G A u v) : UndirectedReach G B u v := by
  unfold UndirectedReach at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨e, he, h⟩ := hst
    exact ih.tail ⟨e, hAB he, h⟩

lemma ureach_symm {A : Finset (Fin m)} {u v : Fin n}
    (h : UndirectedReach G A u v) : UndirectedReach G A v u := by
  unfold UndirectedReach at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨e, he, h⟩ := hst
    exact Relation.ReflTransGen.head ⟨e, he, h.symm⟩ ih

lemma ureach_trans {A : Finset (Fin m)} {u v w : Fin n}
    (h1 : UndirectedReach G A u v) (h2 : UndirectedReach G A v w) : UndirectedReach G A u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Every vertex is joined in `T \ F` to its lowest ancestor that is the root or the head of an
arc of `F ∩ T`. -/
lemma TP.top (h : TP G r T) (F : Finset (Fin m)) (x : Fin n) :
    ∃ z, (z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) ∧ Sub G T z x ∧
      UndirectedReach G (T \ F) x z ∧
      ∀ f ∈ F, f ∈ T → Sub G T (G.head f) x → Sub G T (G.head f) z := by
  classical
  have hx := h.reach x
  induction hx with
  | refl =>
    refine ⟨r, Or.inl rfl, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, ?_⟩
    intro f _ _ hs; exact hs
  | @tail s t _ hst ih =>
    obtain ⟨z, hz, hzs, hreach, hlow⟩ := ih
    obtain ⟨a, ha, has, hat⟩ := hst
    by_cases haF : a ∈ F
    · refine ⟨t, Or.inr ⟨a, haF, ha, hat⟩, Relation.ReflTransGen.refl,
        Relation.ReflTransGen.refl, ?_⟩
      intro f _ _ hs; exact hs
    · refine ⟨z, hz, hzs.tail ⟨a, ha, has, hat⟩, ?_, ?_⟩
      · have : UndirectedReach G (T \ F) t s :=
          Relation.ReflTransGen.single ⟨a, Finset.mem_sdiff.2 ⟨ha, haF⟩, Or.inr ⟨has, hat⟩⟩
        exact ureach_trans this hreach
      · intro f hf hfT hs
        rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨w, hw, b, hb, hbw, hbt⟩
        · have : f = a := h.eq_of_head hfT ha (h1.symm.trans hat.symm)
          subst this; exact absurd hf haF
        · have : b = a := h.eq_of_head hb ha (hbt.trans hat.symm)
          subst this
          rw [has] at hbw
          rw [← hbw] at hw
          exact hlow f hf hfT hw

lemma TP.sub_of_top (h : TP G r T) (F : Finset (Fin m)) {u v z z' : Fin n}
    (hsep : ∀ f ∈ F, f ∈ T → (Sub G T (G.head f) u ↔ Sub G T (G.head f) v))
    (hz : z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) (hzu : Sub G T z u)
    (hlow : ∀ f ∈ F, f ∈ T → Sub G T (G.head f) v → Sub G T (G.head f) z') :
    Sub G T z z' := by
  rcases hz with rfl | ⟨f, hf, hfT, rfl⟩
  · exact h.reach z'
  · exact hlow f hf hfT ((hsep f hf hfT).1 hzu)

lemma TP.connect (h : TP G r T) (F : Finset (Fin m)) {u v : Fin n}
    (hsep : ∀ f ∈ F, f ∈ T → (Sub G T (G.head f) u ↔ Sub G T (G.head f) v)) :
    UndirectedReach G (T \ F) u v := by
  obtain ⟨z, hz, hzu, hru, hlu⟩ := h.top F u
  obtain ⟨z', hz', hzv, hrv, hlv⟩ := h.top F v
  have h1 := h.sub_of_top F hsep hz hzu hlv
  have hsep' : ∀ f ∈ F, f ∈ T → (Sub G T (G.head f) v ↔ Sub G T (G.head f) u) :=
    fun f hf hfT => (hsep f hf hfT).symm
  have h2 := h.sub_of_top F hsep' hz' hzv hlu
  have : z = z' := h.antisymm h1 h2
  subst this
  exact ureach_trans hru (ureach_symm hrv)

theorem cut_neighbors (hT : IsTree G r T) (F : Finset (Fin m)) (e : Fin m) :
    (∃ f ∈ F, f ∈ pathEdges G T e) ↔ ¬ UndirectedReach G (T \ F) (G.tail e) (G.head e) := by
  classical
  have h := tp_of hT
  constructor
  · rintro ⟨f, hf, hfp⟩ hr
    unfold pathEdges at hfp
    rw [Finset.mem_filter] at hfp
    apply hfp.2
    refine ureach_mono ?_ hr
    intro a ha
    rw [Finset.mem_sdiff] at ha
    exact Finset.mem_erase.2 ⟨fun hfa => ha.2 (hfa ▸ hf), ha.1⟩
  · intro hn
    by_contra hall
    push Not at hall
    apply hn
    apply h.connect F
    intro f hf hfT
    have hnp := hall f hf
    unfold pathEdges at hnp
    rw [Finset.mem_filter] at hnp
    push Not at hnp
    exact h.ureach_sub hfT (hnp hfT)

end TCN

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (F : Finset (Fin m)) (e : Fin m) :
    (∃ f ∈ F, f ∈ pathEdges G T e) ↔ ¬ UndirectedReach G (T \ F) (G.tail e) (G.head e) :=
  TCN.cut_neighbors hT F e
