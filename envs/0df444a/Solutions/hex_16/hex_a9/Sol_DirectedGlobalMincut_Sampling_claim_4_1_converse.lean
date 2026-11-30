-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.claim_4_1_converse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:44:39.992641+00:00
-- url     : https://prove2.me/submissions/ac8e8ca1-4e76-4d5d-b07f-dfdabeb208f8

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace CVF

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


def IsTop (G : Graph n m) (r : Fin n) (T F : Finset (Fin m)) (z x : Fin n) : Prop :=
  (z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) ∧ Sub G T z x ∧
    ∀ f ∈ F, f ∈ T → Sub G T (G.head f) x → Sub G T (G.head f) z

lemma TP.top_unique (h : TP G r T) {F : Finset (Fin m)} {x z1 z2 : Fin n}
    (h1 : IsTop G r T F z1 x) (h2 : IsTop G r T F z2 x) : z1 = z2 := by
  have a : ∀ {z1 z2}, IsTop G r T F z1 x → IsTop G r T F z2 x → Sub G T z1 z2 := by
    intro z1 z2 h1 h2
    rcases h1.1 with rfl | ⟨f, hf, hfT, rfl⟩
    · exact h.reach z2
    · exact h2.2.2 f hf hfT h1.2.1
  exact h.antisymm (a h1 h2) (a h2 h1)

lemma TP.top_step (h : TP G r T) {F : Finset (Fin m)} {z s t : Fin n} {a : Fin m}
    (ha : a ∈ T) (haF : a ∉ F) (has : G.tail a = s) (hat : G.head a = t)
    (hz : IsTop G r T F z s) : IsTop G r T F z t := by
  refine ⟨hz.1, hz.2.1.tail ⟨a, ha, has, hat⟩, ?_⟩
  intro f hf hfT hs
  rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨w, hw, b, hb, hbw, hbt⟩
  · have : f = a := h.eq_of_head hfT ha (h1.symm.trans hat.symm)
    subst this; exact absurd hf haF
  · have : b = a := h.eq_of_head hb ha (hbt.trans hat.symm)
    subst this
    rw [has] at hbw
    rw [← hbw] at hw
    exact hz.2.2 f hf hfT hw

lemma TP.top_exists (h : TP G r T) (F : Finset (Fin m)) (x : Fin n) :
    ∃ z, IsTop G r T F z x ∧ UndirectedReach G (T \ F) x z := by
  classical
  have hx := h.reach x
  induction hx with
  | refl =>
    exact ⟨r, ⟨Or.inl rfl, Relation.ReflTransGen.refl, fun f _ _ hs => hs⟩,
      Relation.ReflTransGen.refl⟩
  | @tail s t _ hst ih =>
    obtain ⟨z, hz, hreach⟩ := ih
    obtain ⟨a, ha, has, hat⟩ := hst
    by_cases haF : a ∈ F
    · exact ⟨t, ⟨Or.inr ⟨a, haF, ha, hat⟩, Relation.ReflTransGen.refl, fun f _ _ hs => hs⟩,
        Relation.ReflTransGen.refl⟩
    · refine ⟨z, h.top_step ha haF has hat hz, ?_⟩
      have : UndirectedReach G (T \ F) t s :=
        Relation.ReflTransGen.single ⟨a, Finset.mem_sdiff.2 ⟨ha, haF⟩, Or.inr ⟨has, hat⟩⟩
      exact ureach_trans this hreach

lemma TP.self_top (h : TP G r T) {F : Finset (Fin m)} {z : Fin n}
    (hz : z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) : IsTop G r T F z z :=
  ⟨hz, Relation.ReflTransGen.refl, fun _ _ _ hs => hs⟩

lemma TP.top_of_reach (h : TP G r T) {F : Finset (Fin m)} {u v z : Fin n}
    (huv : UndirectedReach G (T \ F) u v) (hz : IsTop G r T F z u) : IsTop G r T F z v := by
  induction huv with
  | refl => exact hz
  | @tail s t _ hst ih =>
    obtain ⟨e, he, hst⟩ := hst
    rw [Finset.mem_sdiff] at he
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.top_step he.1 he.2 h1 h2 ih
    · obtain ⟨z', hz', _⟩ := h.top_exists F t
      have := h.top_step he.1 he.2 h1 h2 hz'
      rw [h.top_unique ih this]; exact hz'

theorem comp_count (hT : IsTree G r T) (F : Finset (Fin m)) (hF : F ⊆ T) :
    (Finset.univ.image (fun v => Finset.univ.filter (fun u => UndirectedReach G (T \ F) v u))).card
      = F.card + 1 := by
  classical
  have h := tp_of hT
  choose top htop hreach using h.top_exists F
  let C : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (fun u => UndirectedReach G (T \ F) v u)
  have key : ∀ v w, C v = C w ↔ top v = top w := by
    intro v w
    constructor
    · intro hc
      have : w ∈ C v := by rw [hc]; simp [C]; exact Relation.ReflTransGen.refl
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact h.top_unique (h.top_of_reach this (htop v)) (htop w)
    · intro ht
      have hvw : UndirectedReach G (T \ F) v w :=
        ureach_trans (hreach v) (by rw [ht]; exact ureach_symm (hreach w))
      ext u
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hu => ureach_trans (ureach_symm hvw) hu, fun hu => ureach_trans hvw hu⟩
  let Z : Finset (Fin n) := insert r (F.image G.head)
  have himg : Finset.univ.image C = Z.image C := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨top v, ?_, ?_⟩
      · rcases (htop v).1 with h1 | ⟨f, hf, _, h2⟩
        · rw [h1]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨f, hf, h2⟩)
      · rw [key]
        exact h.top_unique (htop (top v)) (h.self_top (htop v).1)
    · rintro ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  have hZ : ∀ z ∈ Z, z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with h1 | h1
    · exact Or.inl h1
    · obtain ⟨f, hf, h2⟩ := Finset.mem_image.1 h1
      exact Or.inr ⟨f, hf, hF hf, h2⟩
  rw [himg, Finset.card_image_of_injOn]
  · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
    · intro a ha b hb hab
      exact h.eq_of_head (hF ha) (hF hb) hab
    · intro hr
      obtain ⟨f, hf, h2⟩ := Finset.mem_image.1 hr
      exact h.noroot f (hF hf) h2
  · intro z1 hz1 z2 hz2 hc
    have := (key z1 z2).1 hc
    have e1 := h.top_unique (htop z1) (h.self_top (hZ z1 hz1))
    have e2 := h.top_unique (htop z2) (h.self_top (hZ z2 hz2))
    rw [← e1, ← e2, this]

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



lemma balance_pair {V : Type} [Fintype V] [DecidableEq V] (H : Network V (V × V))
    (hh : H.graph.head = Prod.snd) (ht : H.graph.tail = Prod.fst) (g : V × V → ℝ)
    (hg : ∀ a, a ∉ H.graph.arcs → g a = 0) (v : V) :
    balance H g v = (∑ u, g (u, v)) - ∑ w, g (v, w) := by
  classical
  unfold balance
  rw [hh, ht]
  have e1 : ∑ e ∈ H.graph.arcs.filter (fun e => e.2 = v), g e
      = ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e => e.2 = v), g e := by
    apply Finset.sum_subset
    · intro a ha; simp only [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2⟩
    · intro a ha hna
      simp only [Finset.mem_filter] at ha hna
      exact hg a (fun h => hna ⟨h, ha.2⟩)
  have e2 : ∑ e ∈ H.graph.arcs.filter (fun e => e.1 = v), g e
      = ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e => e.1 = v), g e := by
    apply Finset.sum_subset
    · intro a ha; simp only [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2⟩
    · intro a ha hna
      simp only [Finset.mem_filter] at ha hna
      exact hg a (fun h => hna ⟨h, ha.2⟩)
  rw [e1, e2]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma warm_arcs (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (a : WarmNode r T × WarmNode r T) :
    a ∈ (warmNetwork G r T q).graph.arcs ↔ warmAdj G r T a.1 a.2 := by
  simp [warmNetwork]

open Classical in
noncomputable def gF (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (h : Fin m → ℝ)
    (c : Fin m → {f // f ∈ T} → ℝ) : WarmNode r T × WarmNode r T → ℝ
  | (.inl v, .inr (.inl e)) => if e ∈ G.arcs ∧ G.head e = v.1 then h e else 0
  | (.inr (.inl e), .inr (.inr f)) => if e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e then c e f else 0
  | (.inl _, .inl _) => 0
  | (.inl _, .inr (.inr _)) => 0
  | (.inr _, .inl _) => 0
  | (.inr (.inl _), .inr (.inl _)) => 0
  | (.inr (.inr _), .inr _) => 0

open Classical in
/-- A transport plan `c` from arcs to tree arcs along fundamental paths yields a demand flow. -/
theorem flow_of_transport (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (h : Fin m → ℝ) (c : Fin m → {f // f ∈ T} → ℝ)
    (h0 : ∀ e, 0 ≤ h e) (c0 : ∀ e f, 0 ≤ c e f)
    (hin : ∀ v : {v : Fin n // v ≠ r}, ∑ e ∈ G.arcs.filter (fun e => G.head e = v.1), h e = 1)
    (hroot : ∀ e, G.head e = r → h e = 0) (harc : ∀ e, e ∉ G.arcs → h e = 0)
    (hsink : ∀ f, ∑ e, (if e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e then c e f else 0) = 1)
    (hedge : ∀ e, ∑ f, (if e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e then c e f else 0) = h e) :
    DemandFlow (warmNetwork G r T q) (gF G r T h c) ∧
      warmProjection G r T (gF G r T h c) = h := by
  have off : ∀ a, a ∉ (warmNetwork G r T q).graph.arcs → gF G r T h c a = 0 := by
    intro a ha
    rw [warm_arcs] at ha
    rcases a with ⟨v | e | f, v' | e' | f'⟩ <;> simp only [gF]
    · rw [if_neg]; exact ha
    · rw [if_neg]; exact ha
  refine ⟨⟨?_, off, ?_⟩, ?_⟩
  · rintro ⟨v | e | f, v' | e' | f'⟩ <;> simp only [gF] <;> (try split_ifs) <;>
      first | exact le_refl _ | exact h0 _ | exact c0 _ _
  · intro v
    rw [balance_pair _ rfl rfl _ off]
    rcases v with v | e | f
    · simp only [Fintype.sum_sum_type, gF, Finset.sum_const_zero, add_zero, zero_add]
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter fun a => a ∈ G.arcs ∧ G.head a = v.1) =
          G.arcs.filter (fun e => G.head e = v.1) := by ext; simp
      rw [hf, hin v]
      simp [warmNetwork]
    · simp only [Fintype.sum_sum_type, gF, Finset.sum_const_zero, add_zero, zero_add]
      rw [hedge e]
      have : ∑ x : {v : Fin n // v ≠ r}, (if e ∈ G.arcs ∧ G.head e = x.1 then h e else 0) = h e := by
        by_cases hr : G.head e = r
        · rw [hroot e hr]; simp
        · rw [Finset.sum_eq_single ⟨G.head e, hr⟩]
          · by_cases he : e ∈ G.arcs
            · rw [if_pos ⟨he, rfl⟩]
            · rw [if_neg (fun h' => he h'.1), harc e he]
          · intro b _ hb
            rw [if_neg]
            rintro ⟨_, h2⟩; exact hb (Subtype.ext h2.symm)
          · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [this]
      simp [warmNetwork]
    · simp only [Fintype.sum_sum_type, gF, Finset.sum_const_zero, add_zero, zero_add]
      rw [hsink f]
      simp [warmNetwork]
  · funext e
    unfold warmProjection
    split_ifs with hr
    · by_cases he : e ∈ G.arcs
      · simp [gF, he]
      · simp [gF, he, harc e he]
    · push Not at hr; rw [hroot e hr]


/-- Real-valued consequences of the cut condition: unit in-degree and the fractional Hall bound. -/
theorem real_charact (hT : IsTree G r T) (w : Fin m → ℝ) (w0 : ∀ e, 0 ≤ w e)
    (htot : ∑ e, w e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + w e) S) :
    (∀ v : {v : Fin n // v ≠ r}, ∑ e ∈ G.arcs.filter (fun e => G.head e = v.1), w e = 1) ∧
    (∀ e, G.head e = r → w e = 0) ∧ (∀ e, e ∉ G.arcs → w e = 0) ∧
    (∀ F ⊆ T, (F.card : ℝ) ≤ ∑ e ∈ G.arcs.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e), w e) := by
  classical
  have ht := tp_of hT
  have force : ∀ S, IsRootedCut r S → (T ∩ G.enteringArcs S).card ≤ 1 →
      1 ≤ ∑ e ∈ G.enteringArcs S, w e := by
    intro S hS h1
    have h2 := hcut S hS
    simp only [cutWeight, incidence] at h2
    rw [Finset.sum_add_distrib, Finset.sum_boole] at h2
    have e1 : (Finset.filter (fun e => e ∈ T) (G.enteringArcs S)) = T ∩ G.enteringArcs S := by
      ext e; simp [and_comm]
    rw [e1] at h2
    have : ((T ∩ G.enteringArcs S).card : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  let A : Fin n → Finset (Fin m) := fun v => G.arcs.filter (fun e => G.head e = v)
  have hin1 : ∀ v, v ≠ r → 1 ≤ ∑ e ∈ A v, w e := by
    intro v hv
    have hS : IsRootedCut r {v} := ⟨Finset.singleton_nonempty v, by simpa using Ne.symm hv⟩
    have hc : (T ∩ G.enteringArcs {v}).card ≤ 1 := by
      obtain ⟨a, _, ha⟩ := ht.uniq v hv
      apply Finset.card_le_one.2
      intro x hx y hy
      simp only [Finset.mem_inter, Digraph.enteringArcs, Finset.mem_filter,
        Finset.mem_singleton] at hx hy
      exact (ha x ⟨hx.1, hx.2.2.2⟩).trans (ha y ⟨hy.1, hy.2.2.2⟩).symm
    calc 1 ≤ ∑ e ∈ G.enteringArcs {v}, w e := force {v} hS hc
      _ ≤ ∑ e ∈ A v, w e := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e he
            simp only [Digraph.enteringArcs, Finset.mem_filter, Finset.mem_singleton] at he
            exact Finset.mem_filter.2 ⟨he.1, he.2.2⟩
          · intro _ _ _; exact w0 _
  let s := G.arcs.filter (fun e => G.head e ≠ r)
  have hfib : ∑ v ∈ Finset.univ.erase r, ∑ e ∈ A v, w e = ∑ e ∈ s, w e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ.erase r) (g := G.head)]
    · apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext e
      simp only [A, s, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ Finset.ne_of_mem_erase hv⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · intro e he
      simp only [s, Finset.mem_filter] at he
      exact Finset.mem_erase.2 ⟨he.2, Finset.mem_univ _⟩
  have hn1 : 1 ≤ n := Fin.pos r
  have hcardr : ((Finset.univ.erase r).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hn1, Nat.cast_one]
  have hone : ∑ _v ∈ Finset.univ.erase r, (1 : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardr]
  have hlow : (n : ℝ) - 1 ≤ ∑ v ∈ Finset.univ.erase r, ∑ e ∈ A v, w e := by
    rw [← hone]
    exact Finset.sum_le_sum (fun v hv => hin1 v (Finset.ne_of_mem_erase hv))
  have hsplit : ∑ e, w e = ∑ e ∈ s, w e + ∑ e ∈ Finset.univ \ s, w e := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hrest0 : 0 ≤ ∑ e ∈ Finset.univ \ s, w e := Finset.sum_nonneg (fun e _ => w0 e)
  have hoff : ∀ e, e ∉ s → w e = 0 := by
    intro e he
    have h0 : ∑ e ∈ Finset.univ \ s, w e = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => w0 e)).1 h0 e
      (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, he⟩)
  have hAv : ∀ v, v ≠ r → ∑ e ∈ A v, w e = 1 := by
    have hsum : ∑ _v ∈ Finset.univ.erase r, (1 : ℝ) = ∑ v ∈ Finset.univ.erase r, ∑ e ∈ A v, w e := by
      linarith
    have := (Finset.sum_eq_sum_iff_of_le (fun v hv => hin1 v (Finset.ne_of_mem_erase hv))).1 hsum
    intro v hv
    exact (this v (Finset.mem_erase.2 ⟨hv, Finset.mem_univ _⟩)).symm
  refine ⟨fun v => hAv v.1 v.2, ?_, ?_, ?_⟩
  · intro e he
    apply hoff e
    simp only [s, Finset.mem_filter, not_and, not_not]
    exact fun _ => he
  · intro e he
    apply hoff e
    simp only [s, Finset.mem_filter, not_and]
    exact fun h' => absurd h' he
  -- fractional Hall condition
  intro F hFT
  choose top htop hreach using ht.top_exists F
  have hZ_self : ∀ f ∈ F, top (G.head f) = G.head f := by
    intro f hf
    exact ht.top_unique (htop _) (ht.self_top (Or.inr ⟨f, hf, hFT hf, rfl⟩))
  have htop_r : top r = r := ht.top_unique (htop r) (ht.self_top (Or.inl rfl))
  have hstep : ∀ a ∈ T, a ∉ F → top (G.tail a) = top (G.head a) := by
    intro a ha haF
    exact ht.top_unique (ht.top_step ha haF rfl rfl (htop (G.tail a))) (htop (G.head a))
  let C : Fin m → Finset (Fin n) := fun f => Finset.univ.filter (fun x => top x = G.head f)
  have hge : ∀ f ∈ F, 1 ≤ ∑ e ∈ G.enteringArcs (C f), w e := by
    intro f hf
    apply force
    · refine ⟨⟨G.head f, by simp [C, hZ_self f hf]⟩, ?_⟩
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, htop_r]
      exact fun h' => ht.noroot f (hFT hf) h'.symm
    · apply Finset.card_le_one.2
      have key : ∀ a ∈ T ∩ G.enteringArcs (C f), a = f := by
        intro a ha
        simp only [Finset.mem_inter, Digraph.enteringArcs, Finset.mem_filter, C,
          Finset.mem_univ, true_and] at ha
        obtain ⟨haT, _, htl, hh⟩ := ha
        by_cases haF : a ∈ F
        · have hs := ht.top_unique (htop (G.head a)) (ht.self_top (Or.inr ⟨a, haF, haT, rfl⟩))
          rw [hs] at hh
          exact ht.eq_of_head haT (hFT hf) hh
        · exact absurd (by rw [hstep a haT haF]; exact hh) htl
      intro x hx y hy
      rw [key x hx, key y hy]
  have hdisj : (F : Set (Fin m)).PairwiseDisjoint (fun f => G.enteringArcs (C f)) := by
    intro f hf g hg hfg
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Digraph.enteringArcs, Finset.mem_filter, C, Finset.mem_univ, true_and] at h1 h2
    exact hfg (ht.eq_of_head (hFT hf) (hFT hg) (h1.2.2.symm.trans h2.2.2))
  have hsub : F.biUnion (fun f => G.enteringArcs (C f)) ⊆
      G.arcs.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e) := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨f, hf, hent⟩ := he
    simp only [Digraph.enteringArcs, Finset.mem_filter, C, Finset.mem_univ, true_and] at hent
    obtain ⟨harc, htl, hh⟩ := hent
    have hsep : ¬ UndirectedReach G (T \ F) (G.tail e) (G.head e) := by
      intro hr'
      apply htl
      rw [← hh]
      exact ht.top_unique (ht.top_of_reach hr' (htop _)) (htop _)
    exact Finset.mem_filter.2 ⟨harc, (cut_neighbors hT F e).2 hsep⟩
  calc (F.card : ℝ) = ∑ _f ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ f ∈ F, ∑ e ∈ G.enteringArcs (C f), w e := Finset.sum_le_sum hge
    _ = ∑ e ∈ F.biUnion (fun f => G.enteringArcs (C f)), w e := (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => w0 _)


/-- Approximate transport at scale `K`: integral Hall with ceilings. -/
theorem transport_approx (G : Graph n m) (T : Finset (Fin m)) (K : ℕ) (hK : 0 < K) (w : Fin m → ℝ)
    (w0 : ∀ e, 0 ≤ w e)
    (hall : ∀ F ⊆ T, (F.card : ℝ) ≤
      ∑ e ∈ G.arcs.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e), w e) :
    ∃ c : Fin m → {f // f ∈ T} → ℝ, (∀ e f, c e f ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ f, ∑ e, (if e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e then c e f else 0) = 1) ∧
      (∀ e, ∑ f, (if e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e then c e f else 0) ≤ w e + 1 / K) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  let a : Fin m → ℕ := fun e => ⌈(K : ℝ) * w e⌉₊
  let X := {f // f ∈ T} × Fin K
  let Y := Σ e : Fin m, Fin (a e)
  let t : X → Finset Y := fun x => Finset.univ.filter (fun y => y.1 ∈ G.arcs ∧ x.1.1 ∈ pathEdges G T y.1)
  have hallN : ∀ F ⊆ T, K * F.card ≤
      ∑ e ∈ G.arcs.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e), a e := by
    intro F hF
    have h1 := hall F hF
    have : ((K * F.card : ℕ) : ℝ) ≤
        ((∑ e ∈ G.arcs.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e), a e : ℕ) : ℝ) := by
      push_cast
      calc (K : ℝ) * F.card ≤ K * ∑ e ∈ G.arcs.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e), w e :=
            mul_le_mul_of_nonneg_left h1 hKr.le
        _ = ∑ e ∈ G.arcs.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e), (K : ℝ) * w e := by
            rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum (fun e _ => Nat.le_ceil _)
    exact_mod_cast this
  have hcond : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    let F : Finset (Fin m) := s.image (fun x => x.1.1)
    have hFT : F ⊆ T := by
      intro f hf
      simp only [F, Finset.mem_image] at hf
      obtain ⟨x, _, rfl⟩ := hf; exact x.1.2
    have h1 : s.card ≤ K * F.card := by
      have := Finset.card_le_mul_card_image (f := fun x : X => x.1.1) s K (by
        intro f _
        calc (s.filter (fun x : X => x.1.1 = f)).card
            ≤ (Finset.univ : Finset (Fin K)).card := by
              apply Finset.card_le_card_of_injOn (fun x => x.2)
              · intro x _; exact Finset.mem_coe.2 (Finset.mem_univ _)
              · intro x hx y hy hxy
                simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
                exact Prod.ext (Subtype.ext (hx.2.trans hy.2.symm)) hxy
          _ = K := by simp)
      exact this
    have h2 : (s.biUnion t) = Finset.univ.filter (fun y : Y => y.1 ∈ G.arcs ∧ ∃ f ∈ F, f ∈ pathEdges G T y.1) := by
      ext y
      simp only [Finset.mem_biUnion, t, Finset.mem_filter, Finset.mem_univ, true_and, F,
        Finset.mem_image]
      constructor
      · rintro ⟨x, hx, h1, h2⟩; exact ⟨h1, x.1.1, ⟨x, hx, rfl⟩, h2⟩
      · rintro ⟨h1, f, ⟨x, hx, rfl⟩, h2⟩; exact ⟨x, hx, h1, h2⟩
    have h3 : (Finset.univ.filter (fun y : Y => y.1 ∈ G.arcs ∧ ∃ f ∈ F, f ∈ pathEdges G T y.1)).card =
        ∑ e ∈ G.arcs.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e), a e := by
      have : (Finset.univ.filter (fun y : Y => y.1 ∈ G.arcs ∧ ∃ f ∈ F, f ∈ pathEdges G T y.1)) =
          (G.arcs.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e)).sigma (fun e => Finset.univ) := by
        ext ⟨e, i⟩
        rw [Finset.mem_sigma]; simp
      rw [this, Finset.card_sigma]
      simp
    rw [h2, h3]
    exact h1.trans (hallN F hFT)
  obtain ⟨φ, hφinj, hφmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hcond
  have hφ : ∀ x, (φ x).1 ∈ G.arcs ∧ x.1.1 ∈ pathEdges G T (φ x).1 := by
    intro x; have := hφmem x; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  let cnt : Fin m → {f // f ∈ T} → ℕ := fun e f =>
    (Finset.univ.filter (fun i : Fin K => (φ (f, i)).1 = e)).card
  have hcntK : ∀ e f, cnt e f ≤ K := by
    intro e f
    calc cnt e f ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = K := by simp
  refine ⟨fun e f => (cnt e f : ℝ) / K, fun e f => ⟨by positivity, ?_⟩, ?_, ?_⟩
  · rw [div_le_one hKr]; exact_mod_cast hcntK e f
  · intro f
    have hz : ∀ e, ¬ (e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e) → cnt e f = 0 := by
      intro e he
      apply Finset.card_eq_zero.2
      apply Finset.filter_eq_empty_iff.2
      intro i _ hi
      apply he; rw [← hi]; exact hφ (f, i)
    have : ∀ e, (if e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e then (cnt e f : ℝ) / K else 0) =
        (cnt e f : ℝ) / K := by
      intro e; split_ifs with h
      · rfl
      · rw [hz e h]; simp
    simp_rw [this]
    rw [← Finset.sum_div]
    have hs : ∑ e, cnt e f = K := by
      simp only [cnt]
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      simp
    rw [show (∑ e, (cnt e f : ℝ)) = ((∑ e, cnt e f : ℕ) : ℝ) by push_cast; rfl, hs]
    field_simp
  · intro e
    have hz : ∀ f, ¬ (e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e) → cnt e f = 0 := by
      intro f he
      apply Finset.card_eq_zero.2
      apply Finset.filter_eq_empty_iff.2
      intro i _ hi
      apply he; rw [← hi]; exact hφ (f, i)
    have : ∀ f, (if e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e then (cnt e f : ℝ) / K else 0) =
        (cnt e f : ℝ) / K := by
      intro f; split_ifs with h
      · rfl
      · rw [hz f h]; simp
    simp_rw [this]
    rw [← Finset.sum_div]
    have hs : ∑ f, cnt e f ≤ a e := by
      have h1 : ∑ f, cnt e f = (Finset.univ.filter (fun x : X => (φ x).1 = e)).card := by
        simp only [cnt, Finset.card_filter]
        rw [Fintype.sum_prod_type]
      rw [h1]
      have h2 : (Finset.univ.filter (fun x : X => (φ x).1 = e)).card ≤
          (Finset.univ.filter (fun y : Y => y.1 = e)).card := by
        apply Finset.card_le_card_of_injOn φ
        · intro x hx
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
          exact hx
        · intro x _ y _ hxy; exact hφinj hxy
      refine h2.trans (le_of_eq ?_)
      have : (Finset.univ.filter (fun y : Y => y.1 = e)) =
          ({e} : Finset (Fin m)).sigma (fun e => Finset.univ) := by
        ext ⟨e', i⟩; rw [Finset.mem_sigma]; simp
      rw [this, Finset.card_sigma]; simp
    have hae : (a e : ℝ) < K * w e + 1 := Nat.ceil_lt_add_one (by have := w0 e; positivity)
    have hsr : (∑ f, (cnt e f : ℝ)) ≤ a e := by
      rw [show (∑ f, (cnt e f : ℝ)) = ((∑ f, cnt e f : ℕ) : ℝ) by push_cast; rfl]
      exact_mod_cast hs
    rw [div_le_iff₀ hKr]
    have : (w e + 1 / K) * K = K * w e + 1 := by field_simp
    rw [this]; linarith

/-- Exact real transport: limit of the approximate plans. -/
theorem transport_real (G : Graph n m) (T : Finset (Fin m)) (w : Fin m → ℝ)
    (w0 : ∀ e, 0 ≤ w e) (htot : ∑ e, w e = T.card)
    (hall : ∀ F ⊆ T, (F.card : ℝ) ≤
      ∑ e ∈ G.arcs.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e), w e) :
    ∃ c : Fin m → {f // f ∈ T} → ℝ, (∀ e f, 0 ≤ c e f) ∧
      (∀ f, ∑ e, (if e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e then c e f else 0) = 1) ∧
      (∀ e, ∑ f, (if e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e then c e f else 0) = w e) := by
  choose c hc using fun k : ℕ => transport_approx G T (k + 1) (Nat.succ_pos k) w w0 hall
  let s : Set (Fin m → {f // f ∈ T} → ℝ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1))
  have hs : IsCompact s := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hmem : ∀ k, c k ∈ s := by
    intro k
    simp only [s, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact fun e f => (hc k).1 e f
  obtain ⟨c0, hc0s, φ, hφ, hlim⟩ := hs.tendsto_subseq hmem
  have hcoord : ∀ e f, Filter.Tendsto (fun k => c (φ k) e f) Filter.atTop (nhds (c0 e f)) :=
    fun e f => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim e) f
  let P : Fin m → {f // f ∈ T} → Prop := fun e f => e ∈ G.arcs ∧ f.1 ∈ pathEdges G T e
  have hif : ∀ e f, Filter.Tendsto (fun k => if P e f then c (φ k) e f else 0) Filter.atTop
      (nhds (if P e f then c0 e f else 0)) := by
    intro e f
    by_cases hp : P e f
    · simp only [hp, if_true]; exact hcoord e f
    · simp only [hp, if_false]; exact tendsto_const_nhds
  have hrow : ∀ f, ∑ e, (if P e f then c0 e f else 0) = 1 := by
    intro f
    have h1 := tendsto_finset_sum (Finset.univ : Finset (Fin m)) (fun e _ => hif e f)
    have h2 : (fun k => ∑ e, (if P e f then c (φ k) e f else 0)) = fun _ => (1 : ℝ) :=
      funext fun k => (hc (φ k)).2.1 f
    rw [h2] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hcol : ∀ e, ∑ f, (if P e f then c0 e f else 0) ≤ w e := by
    intro e
    have h1 := tendsto_finset_sum (Finset.univ : Finset {f // f ∈ T}) (fun f _ => hif e f)
    have h2 : Filter.Tendsto (fun k : ℕ => w e + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds (w e)) := by
      have := (tendsto_const_nhds (x := w e)).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    apply le_of_tendsto_of_tendsto' h1 h2
    intro k
    have hb := (hc (φ k)).2.2 e
    have hk : (k : ℝ) + 1 ≤ ((φ k + 1 : ℕ) : ℝ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right (hφ.id_le k) 1
    have : 1 / ((φ k + 1 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk
    exact hb.trans (by linarith)
  have hsum : ∑ e, ∑ f, (if P e f then c0 e f else 0) = ∑ e, w e := by
    rw [Finset.sum_comm, htot]
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  have hcol_eq := (Finset.sum_eq_sum_iff_of_le (fun e _ => hcol e)).1 hsum
  refine ⟨c0, fun e f => ?_, hrow, fun e => hcol_eq e (Finset.mem_univ _)⟩
  have := hc0s
  simp only [s, Set.mem_pi, Set.mem_univ, forall_true_left] at this
  exact (this e f).1

/-- Real converse of Claim 4.1. -/
theorem converse_real (hT : IsTree G r T) (q : Fin m → ℝ) (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e)
    (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ g, DemandFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = h := by
  obtain ⟨hin, hroot, harc, hhall⟩ := real_charact hT h h0 htot hcut
  have ht := tp_of hT
  have hn1 : 1 ≤ n := Fin.pos r
  have hTc : (T.card : ℝ) = (n : ℝ) - 1 := by
    rw [ht.card, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hn1, Nat.cast_one]
  obtain ⟨c, c0, hsink, hedge⟩ := transport_real G T h h0 (by rw [htot, hTc]) hhall
  exact ⟨_, flow_of_transport G r T q h c h0 c0 hin hroot harc hsink hedge⟩

end CVF

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e)
    (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ g : (WarmNode r T × WarmNode r T) → ℝ, DemandFlow (warmNetwork G r T q) g ∧
      warmProjection G r T g = h :=
  CVF.converse_real hT q h h0 htot hcut
