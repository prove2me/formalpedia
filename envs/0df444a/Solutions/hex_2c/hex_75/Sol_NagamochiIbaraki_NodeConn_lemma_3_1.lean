-- Prove2me | solution 1 for NagamochiIbaraki.NodeConn.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T22:59:59.135937+00:00
-- url     : https://prove2.me/submissions/331c1326-543b-4c8f-b4e0-caa25d2eb422

import Mathlib
import Definitions.hex_b0.hex_10.Def_NagamochiIbaraki_NodeConn_Multigraph
import Definitions.hex_ea.hex_27.Def_NagamochiIbaraki_NodeConn_Forest
set_option autoImplicit false
namespace NagamochiIbaraki.NodeConn

section inv
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def PasE (ends : E → Sym2 V) (s : State V E) (e : E) (b : V) : Prop :=
  s.idx e ≠ 0 ∧ ∃ a, ends e = s(a, b) ∧ s.order.idxOf a < s.order.idxOf b

structure Inv (ends : E → Sym2 V) (s : State V E) : Prop where
  nodup : s.order.Nodup
  mem_iff : ∀ v, v ∈ s.order ↔ (v ∈ s.done ∨ s.cur = some v)
  cur_max : ∀ x, s.cur = some x → x ∉ s.done ∧ ∀ v ∈ s.order, s.order.idxOf v ≤ s.order.idxOf x
  done_idx : ∀ v ∈ s.done, ∀ e, v ∈ ends e → s.idx e ≠ 0
  orient : ∀ e, s.idx e ≠ 0 → ∃ a b, ends e = s(a,b) ∧ s.order.idxOf a < s.order.idxOf b
  passive : ∀ b, b ∉ s.order → ∀ i, (∃ e, PasE ends s e b ∧ s.idx e = i) ↔ (1 ≤ i ∧ i ≤ s.r b)
  below : ∀ b e, PasE ends s e b → ∀ i, 1 ≤ i → i < s.idx e → ∃ e', PasE ends s e' b ∧ s.idx e' = i
  uniq : ∀ b e e', PasE ends s e b → PasE ends s e' b → s.idx e = s.idx e' → e = e'
  mono : ∀ b e e' a a', ends e = s(a,b) → s.order.idxOf a < s.order.idxOf b →
    ends e' = s(a',b) → s.order.idxOf a' < s.order.idxOf b → s.idx e ≠ 0 → s.idx e < s.idx e' →
    s.order.idxOf a ≤ s.order.idxOf a'

theorem inv_init (ends : E → Sym2 V) : Inv ends (init : State V E) := by
  refine ⟨by simp [init], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; simp [init]
  · intro x hx; simp [init] at hx
  · intro v hv; simp [init] at hv
  · intro e he; simp [init] at he
  · intro b _ i
    constructor
    · rintro ⟨e, ⟨h1, _⟩, _⟩; simp [init] at h1
    · rintro ⟨h1, h2⟩; simp [init] at h2; omega
  · intro b e h; exact absurd h.1 (by simp [init])
  · intro b e e' h; exact absurd h.1 (by simp [init])
  · intro b e e' a a' _ _ _ _ h; exact absurd h (by simp [init])

theorem inv_finish (ends : E → Sym2 V) (s : State V E) (hs : Inv ends s) (x : V)
    (hx : s.cur = some x) (hall : ∀ e : E, x ∈ ends e → s.idx e ≠ 0) :
    Inv ends { s with done := insert x s.done, cur := none } := by
  have hcm := hs.cur_max x hx
  refine ⟨hs.nodup, ?_, ?_, ?_, hs.orient, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hs.mem_iff, hx]
    simp [Finset.mem_insert, or_comm, eq_comm]
  · intro y hy; simp at hy
  · intro v hv e hve
    simp only [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact hall e hve
    · exact hs.done_idx v hv e hve
  · exact hs.passive
  · exact hs.below
  · exact hs.uniq
  · exact hs.mono

theorem lt_stable (ends : E → Sym2 V) (s : State V E) (hs : Inv ends s) (x : V) (hx : x ∉ s.order)
    (e : E) (he : s.idx e ≠ 0) (a b : V) (hab : ends e = s(a,b)) :
    (s.order ++ [x]).idxOf a < (s.order ++ [x]).idxOf b ↔ s.order.idxOf a < s.order.idxOf b := by
  obtain ⟨a0, b0, h0, hlt0⟩ := hs.orient e he
  have ha0 : a0 ∈ s.order := by
    rw [← List.idxOf_lt_length_iff]
    exact lt_of_lt_of_le hlt0 List.idxOf_le_length
  have key : ∀ u v : V, u ∈ s.order →
      ((s.order ++ [x]).idxOf u < (s.order ++ [x]).idxOf v ↔ s.order.idxOf u < s.order.idxOf v) := by
    intro u v hu
    rw [List.idxOf_append_of_mem hu]
    by_cases hv : v ∈ s.order
    · rw [List.idxOf_append_of_mem hv]
    · rw [List.idxOf_append_of_notMem hv, List.idxOf_of_notMem hv]
      have := (List.idxOf_lt_length_iff (a := u) (l := s.order)).2 hu
      constructor <;> intro _ <;> omega
  rw [h0] at hab
  rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; exact key _ _ ha0
  · subst h1; subst h2
    have hge : s.order.idxOf b0 ≤ (s.order ++ [x]).idxOf b0 := by
      by_cases hv : b0 ∈ s.order
      · rw [List.idxOf_append_of_mem hv]
      · rw [List.idxOf_append_of_notMem hv, List.idxOf_of_notMem hv]; omega
    rw [List.idxOf_append_of_mem ha0]
    constructor <;> intro h <;> omega


theorem pas_select (ends : E → Sym2 V) (s : State V E) (hs : Inv ends s) (x : V) (hx : x ∉ s.order)
    (c : Option V) (e : E) (b : V) :
    PasE ends { s with cur := c, order := s.order ++ [x] } e b ↔ PasE ends s e b := by
  unfold PasE
  simp only
  constructor
  · rintro ⟨h0, a, h1, h2⟩
    exact ⟨h0, a, h1, (lt_stable ends s hs x hx e h0 a b h1).1 h2⟩
  · rintro ⟨h0, a, h1, h2⟩
    exact ⟨h0, a, h1, (lt_stable ends s hs x hx e h0 a b h1).2 h2⟩

theorem inv_select (ends : E → Sym2 V) (s : State V E) (hs : Inv ends s) (x : V)
    (hcur : s.cur = none) (hxd : x ∉ s.done) :
    Inv ends { s with cur := some x, order := s.order ++ [x] } := by
  have hx : x ∉ s.order := by
    rw [hs.mem_iff, hcur]; simp [hxd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.nodup_append, hs.nodup, List.nodup_singleton, true_and, List.mem_singleton]
    intro a ha b hb; rw [hb]; rintro rfl; exact hx ha
  · intro v
    simp only [List.mem_append, List.mem_singleton]
    rw [hs.mem_iff, hcur]
    simp [eq_comm]
  · intro y hy
    simp only [Option.some.injEq] at hy
    subst hy
    refine ⟨hxd, ?_⟩
    intro v hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · rw [List.idxOf_append_of_mem hv, List.idxOf_append_of_notMem hx]
      simp only [List.idxOf_cons_self, add_zero]
      have := (List.idxOf_lt_length_iff (a := v) (l := s.order)).2 hv
      omega
    · exact le_refl _
  · intro v hv e hve; exact hs.done_idx v hv e hve
  · intro e he
    obtain ⟨a, b, h1, h2⟩ := hs.orient e he
    exact ⟨a, b, h1, (lt_stable ends s hs x hx e he a b h1).2 h2⟩
  · intro b hb i
    have hb' : b ∉ s.order := fun h => hb (List.mem_append_left _ h)
    simp only [pas_select ends s hs x hx]
    exact hs.passive b hb' i
  · intro b e h i hi hlt
    rw [pas_select ends s hs x hx] at h
    obtain ⟨e', h', h''⟩ := hs.below b e h i hi hlt
    exact ⟨e', (pas_select ends s hs x hx _ _ _).2 h', h''⟩
  · intro b e e' h h' hh
    rw [pas_select ends s hs x hx] at h h'
    exact hs.uniq b e e' h h' hh
  · intro b e e' a a' h1 h2 h3 h4 h5 h6
    have h5' : s.idx e' ≠ 0 := by simp only at h6; omega
    rw [lt_stable ends s hs x hx e h5 a b h1] at h2
    rw [lt_stable ends s hs x hx e' h5' a' b h3] at h4
    have ha : a ∈ s.order := by
      rw [← List.idxOf_lt_length_iff]; exact lt_of_lt_of_le h2 List.idxOf_le_length
    have ha' : a' ∈ s.order := by
      rw [← List.idxOf_lt_length_iff]; exact lt_of_lt_of_le h4 List.idxOf_le_length
    simp only at h5 h6 ⊢
    rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_mem ha']
    exact hs.mono b e e' a a' h1 h2 h3 h4 h5 h6


theorem inv_scan (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (s s' : State V E)
    (hs : Inv ends s) (x y : V) (e0 : E) (hcur : s.cur = some x) (h0 : s.idx e0 = 0)
    (hend : ends e0 = s(x, y))
    (h1 : s'.idx = Function.update s.idx e0 (s.r y + 1))
    (h2 : s'.r = Function.update
        (Function.update s.r x (if s.r x = s.r y then s.r x + 1 else s.r x)) y (s.r y + 1))
    (h3 : s'.order = s.order) (h4 : s'.done = s.done) (h5 : s'.cur = s.cur) :
    Inv ends s' := by
  have hxy : x ≠ y := fun h => hloop e0 (by rw [hend, Sym2.mk_isDiag_iff]; exact h)
  have hxo : x ∈ s.order := (hs.mem_iff x).2 (Or.inr hcur)
  have hyd : y ∉ s.done := fun h =>
    hs.done_idx y h e0 (by rw [hend]; exact Sym2.mem_mk_right _ _) h0
  have hyo : y ∉ s.order := by
    rw [hs.mem_iff]; rintro (h | h)
    · exact hyd h
    · rw [hcur] at h; exact hxy (Option.some.inj h)
  have hxd := (hs.cur_max x hcur).1
  have hcm := (hs.cur_max x hcur).2
  have hyl : s.order.idxOf y = s.order.length := List.idxOf_of_notMem hyo
  have hxl : s.order.idxOf x < s.order.length := (List.idxOf_lt_length_iff).2 hxo
  have hi0 : s'.idx e0 = s.r y + 1 := by rw [h1]; simp
  have hine : ∀ e, e ≠ e0 → s'.idx e = s.idx e := by
    intro e he; rw [h1]; exact Function.update_of_ne he _ _
  have hry : s'.r y = s.r y + 1 := by rw [h2]; simp
  have hrne : ∀ b, b ≠ y → b ≠ x → s'.r b = s.r b := by
    intro b hby hbx; rw [h2, Function.update_of_ne hby, Function.update_of_ne hbx]
  have hP : ∀ e b, PasE ends s' e b ↔ PasE ends s e b ∨ (e = e0 ∧ b = y) := by
    intro e b
    unfold PasE
    rw [h3]
    by_cases he : e = e0
    · subst he
      rw [hi0, h0]
      constructor
      · rintro ⟨_, a, h, hl⟩
        rw [hend] at h
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · omega
      · rintro (⟨h, _⟩ | ⟨_, rfl⟩)
        · exact absurd rfl h
        · exact ⟨by omega, x, hend, by omega⟩
    · rw [hine e he]
      simp [he]
  have hbound : ∀ b e, b ∉ s.order → PasE ends s e b → 1 ≤ s.idx e ∧ s.idx e ≤ s.r b := by
    intro b e hb h
    exact (hs.passive b hb _).1 ⟨e, h, rfl⟩
  have hPne : ∀ e b, PasE ends s e b → e ≠ e0 := by
    intro e b h he; subst he; exact h.1 h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3]; exact hs.nodup
  · intro v; rw [h3, h4, h5]; exact hs.mem_iff v
  · intro z hz
    rw [h5] at hz
    rw [h3, h4]; exact hs.cur_max z hz
  · intro v hv e hve
    rw [h4] at hv
    by_cases he : e = e0
    · subst he
      exfalso
      rw [hend] at hve
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      · exact hxd hv
      · exact hyd hv
    · rw [hine e he]; exact hs.done_idx v hv e hve
  · intro e he
    rw [h3]
    by_cases he0 : e = e0
    · subst he0; exact ⟨x, y, hend, by omega⟩
    · rw [hine e he0] at he; exact hs.orient e he
  · intro b hb i
    rw [h3] at hb
    simp only [hP]
    constructor
    · rintro ⟨e, he | ⟨rfl, rfl⟩, hi⟩
      · have hee := hPne e b he
        rw [hine e hee] at hi
        have := hbound b e hb he
        by_cases hby : b = y
        · subst hby; rw [hry]; omega
        · have hbx : b ≠ x := fun h => hb (h ▸ hxo)
          rw [hrne b hby hbx]; omega
      · rw [hi0] at hi; rw [hry]; omega
    · rintro ⟨hi1, hi2⟩
      by_cases hby : b = y
      · subst hby
        rw [hry] at hi2
        by_cases hlast : i = s.r b + 1
        · exact ⟨e0, Or.inr ⟨rfl, rfl⟩, by rw [hi0, hlast]⟩
        · obtain ⟨e, he, hei⟩ := (hs.passive b hb i).2 ⟨hi1, by omega⟩
          exact ⟨e, Or.inl he, by rw [hine e (hPne e b he)]; exact hei⟩
      · have hbx : b ≠ x := fun h => hb (h ▸ hxo)
        rw [hrne b hby hbx] at hi2
        obtain ⟨e, he, hei⟩ := (hs.passive b hb i).2 ⟨hi1, hi2⟩
        exact ⟨e, Or.inl he, by rw [hine e (hPne e b he)]; exact hei⟩
  · intro b e he i hi hlt
    rw [hP] at he
    rcases he with he | ⟨rfl, rfl⟩
    · have hee := hPne e b he
      rw [hine e hee] at hlt
      obtain ⟨e', h', h''⟩ := hs.below b e he i hi hlt
      exact ⟨e', (hP _ _).2 (Or.inl h'), by rw [hine e' (hPne e' b h')]; exact h''⟩
    · rw [hi0] at hlt
      obtain ⟨e', h', h''⟩ := (hs.passive b hyo i).2 ⟨hi, by omega⟩
      exact ⟨e', (hP _ _).2 (Or.inl h'), by rw [hine e' (hPne e' b h')]; exact h''⟩
  · intro b e e' he he' hh
    rw [hP] at he he'
    rcases he with he | ⟨h1', h2'⟩ <;> rcases he' with he' | ⟨h3', h4'⟩
    · rw [hine e (hPne e b he), hine e' (hPne e' b he')] at hh
      exact hs.uniq b e e' he he' hh
    · exfalso
      rw [hine e (hPne e b he), h3', hi0] at hh
      have := hbound b e (by rw [h4']; exact hyo) he
      rw [h4'] at this
      omega
    · exfalso
      rw [hine e' (hPne e' b he'), h1', hi0] at hh
      have := hbound b e' (by rw [h2']; exact hyo) he'
      rw [h2'] at this
      omega
    · rw [h1', h3']
  · intro b e e' a a' g1 g2 g3 g4 g5 g6
    rw [h3] at g2 g4 ⊢
    -- a, a' in order
    have ha : a ∈ s.order := by
      rw [← List.idxOf_lt_length_iff]; exact lt_of_lt_of_le g2 List.idxOf_le_length
    have ha' : a' ∈ s.order := by
      rw [← List.idxOf_lt_length_iff]; exact lt_of_lt_of_le g4 List.idxOf_le_length
    by_cases he' : e' = e0
    · subst he'
      rw [hend] at g3
      rcases Sym2.eq_iff.1 g3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcm a ha
      · omega
    · by_cases he : e = e0
      · subst he
        rw [hend] at g1
        rcases Sym2.eq_iff.1 g1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · -- b = y, e' passive at y with class > r y + 1
          exfalso
          rw [hi0, hine e' he'] at g6
          have := hbound _ e' hyo ⟨by omega, a', g3, g4⟩
          omega
        · omega
      · rw [hine e he] at g5 g6
        rw [hine e' he'] at g6
        exact hs.mono b e e' a a' g1 g2 g3 g4 g5 g6


theorem inv_run (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (σ : ℕ → State V E) (K : ℕ)
    (hrun : IsRun ends σ K) : ∀ k, k ≤ K → Inv ends (σ k) := by
  intro k
  induction k with
  | zero => intro _; rw [hrun.1]; exact inv_init ends
  | succ k ih =>
    intro hk
    have hs := ih (by omega)
    have hst := hrun.2 k (by omega)
    rcases hst with ⟨x, hc, hxd, _, ht⟩ | ⟨x, y, e, hc, h0, hend, ht⟩ | ⟨x, hc, hall, ht⟩
    · rw [ht]; exact inv_select ends _ hs x hc hxd
    · exact inv_scan ends hloop (σ k) (σ (k+1)) hs x y e hc h0 hend (by rw [ht]) (by rw [ht])
        (by rw [ht]) (by rw [ht]) (by rw [ht])
    · rw [ht]; exact inv_finish ends _ hs x hc hall

theorem adj_cls (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (s : State V E) (i : ℕ)
    (u v : V) :
    (edgeGraph ends (cls s i)).Adj u v ↔ ∃ e, s.idx e = i ∧ ends e = s(u, v) := by
  unfold edgeGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, h⟩, _⟩
    refine ⟨e, ?_, h⟩
    simpa [cls] using he
  · rintro ⟨e, he, h⟩
    refine ⟨⟨e, ?_, h⟩, ?_⟩
    · simpa [cls] using he
    · intro huv
      apply hloop e
      rw [h, huv]; exact Sym2.mk_isDiag_iff.2 rfl

theorem final_facts (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hsimple : Function.Injective ends) (σ : ℕ → State V E) (K : ℕ)
    (hrun : IsCompletedRun ends σ K) :
    Function.Injective (fun v => (σ K).order.idxOf v) ∧
    (∀ i, 1 ≤ i → ∀ a a' b, (edgeGraph ends (cls (σ K) i)).Adj a b →
      (σ K).order.idxOf a < (σ K).order.idxOf b → (edgeGraph ends (cls (σ K) i)).Adj a' b →
      (σ K).order.idxOf a' < (σ K).order.idxOf b → a = a') ∧
    (∀ i j, 1 ≤ i → i < j → ∀ a b, (edgeGraph ends (cls (σ K) j)).Adj a b →
      (σ K).order.idxOf a < (σ K).order.idxOf b →
      ∃ c, (edgeGraph ends (cls (σ K) i)).Adj c b ∧ (σ K).order.idxOf c < (σ K).order.idxOf a) := by
  have hs := inv_run ends hloop σ K hrun.1 K le_rfl
  have hfull : ∀ v, v ∈ (σ K).order := by
    intro v; rw [hs.mem_iff]; left; rw [hrun.2]; exact Finset.mem_univ v
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    exact (List.idxOf_inj (hfull u)).1 huv
  · intro i hi a a' b hab hlt hab' hlt'
    rw [adj_cls ends hloop] at hab hab'
    obtain ⟨e, he, h⟩ := hab
    obtain ⟨e', he', h'⟩ := hab'
    have hee : e = e' := hs.uniq b e e' ⟨by omega, a, h, hlt⟩ ⟨by omega, a', h', hlt'⟩ (by rw [he, he'])
    subst hee
    rw [h] at h'
    exact (Sym2.congr_left.1 h')
  · intro i j hi hij a b hab hlt
    rw [adj_cls ends hloop] at hab
    obtain ⟨e, he, h⟩ := hab
    have hpe : PasE ends (σ K) e b := ⟨by omega, a, h, hlt⟩
    obtain ⟨e', ⟨hne', c, hc, hclt⟩, he'⟩ := hs.below b e hpe i hi (by omega)
    have hle := hs.mono b e' e c a hc hclt h hlt hne' (by omega)
    refine ⟨c, (adj_cls ends hloop _ _ _ _).2 ⟨e', he', hc⟩, ?_⟩
    have hca : c ≠ a := by
      rintro rfl
      have := hsimple (hc.trans h.symm)
      subst this; omega
    have : (σ K).order.idxOf c ≠ (σ K).order.idxOf a := fun h => hca ((List.idxOf_inj (hfull c)).1 h)
    omega

end inv

section abs
variable {V : Type*}

def Rp (H : SimpleGraph V) (τ : V → ℕ) (b c : V) : Prop := H.Adj c b ∧ τ c < τ b

theorem tau_lt_of_tg (H : SimpleGraph V) (τ : V → ℕ) {b w : V}
    (h : Relation.TransGen (Rp H τ) b w) : τ w < τ b := by
  induction h with
  | single h => exact h.2
  | tail _ h ih => exact lt_trans h.2 ih

theorem tau_le_of_rtg (H : SimpleGraph V) (τ : V → ℕ) {b w : V}
    (h : Relation.ReflTransGen (Rp H τ) b w) : τ w ≤ τ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact le_trans (le_of_lt h.2) ih

theorem contra_anc (H : SimpleGraph V) (τ : V → ℕ)
    (hFU : ∀ a a' b, H.Adj a b → τ a < τ b → H.Adj a' b → τ a' < τ b → a = a')
    (b w m c : V) (hanc : Relation.TransGen (Rp H τ) b w) (hc : H.Adj c b) (hcm : τ c < τ m)
    (hm : τ m ≤ τ w) : False := by
  have h1 := tau_lt_of_tg H τ hanc
  obtain ⟨c', hc', hr⟩ := Relation.TransGen.head'_iff.1 hanc
  have : c = c' := hFU c c' b hc (by omega) hc'.1 hc'.2
  subst this
  have := tau_le_of_rtg H τ hr
  omega

theorem desc_chain (H : SimpleGraph V) (τ : V → ℕ) (hτ : Function.Injective τ)
    (hFU : ∀ a a' b, H.Adj a b → τ a < τ b → H.Adj a' b → τ a' < τ b → a = a')
    (w v1 x : V) (hwv : H.Adj w v1) (hlt : τ w < τ v1) :
    ∀ {u : V} (t : H.Walk u x), w ∉ t.support →
      Relation.ReflTransGen (Rp H τ) u v1 → Relation.ReflTransGen (Rp H τ) x v1 := by
  intro u t
  induction t with
  | nil => intro _ h; exact h
  | @cons u u' x' h' t' ih =>
    intro hw hr
    have hw' : w ∉ t'.support := fun h => hw (by simp [h])
    have hwu' : w ≠ u' := fun h => hw (by rw [SimpleGraph.Walk.support_cons]; right; rw [h]; exact t'.start_mem_support)
    apply ih hw'
    by_cases hlu : τ u' < τ u
    · rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c, hc, hrc⟩
      · exfalso
        exact hwu' (hFU w u' u hwv hlt h'.symm hlu)
      · have : c = u' := hFU c u' u hc.1 hc.2 h'.symm hlu
        subst this; exact hrc
    · have hne : τ u ≠ τ u' := fun h => h'.ne (hτ h)
      have : τ u < τ u' := by omega
      exact Relation.ReflTransGen.head ⟨h', this⟩ hr

theorem path_start (H : SimpleGraph V) (τ : V → ℕ) (hτ : Function.Injective τ)
    (hFU : ∀ a a' b, H.Adj a b → τ a < τ b → H.Adj a' b → τ a' < τ b → a = a')
    (w x : V) (q : H.Walk w x) (hq : q.IsPath) (hwx : w ≠ x) :
    (∃ v, v ∈ q.support ∧ v ≠ w ∧ H.Adj v w ∧ τ v < τ w) ∨
      Relation.TransGen (Rp H τ) x w := by
  cases q with
  | nil => exact absurd rfl hwx
  | @cons _ v1 _ h t =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    by_cases hl : τ v1 < τ w
    · left
      exact ⟨v1, by rw [SimpleGraph.Walk.support_cons]; right; exact t.start_mem_support,
        h.ne.symm, h.symm, hl⟩
    · right
      have hne : τ w ≠ τ v1 := fun e => h.ne (hτ e)
      have hlt : τ w < τ v1 := by omega
      have := desc_chain H τ hτ hFU w v1 x h hlt t hq.2 Relation.ReflTransGen.refl
      exact Relation.TransGen.tail' this ⟨h, hlt⟩

theorem abs_main (τ : V → ℕ) (hτ : Function.Injective τ) (G : ℕ → SimpleGraph V)
    (hFU : ∀ i, 1 ≤ i → ∀ a a' b, (G i).Adj a b → τ a < τ b → (G i).Adj a' b → τ a' < τ b → a = a')
    (hFE : ∀ i j, 1 ≤ i → i < j → ∀ a b, (G j).Adj a b → τ a < τ b →
      ∃ c, (G i).Adj c b ∧ τ c < τ a)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (x y w u : V)
    (hxu : (G j).Adj x u) (hu : τ u ≤ τ w) (hwy : (G j).Adj w y)
    (hwx : w ≠ x) (hwy' : w ≠ y)
    (q : (G i).Walk w x) (hq : q.IsPath) (q' : (G i).Walk w y) (hq' : q'.IsPath) :
    ∃ z, z ≠ w ∧ z ∈ q.support ∧ z ∈ q'.support := by
  have hFUi := hFU i hi
  rcases path_start (G i) τ hτ hFUi w y q' hq' hwy' with ⟨v', hv'q, hv'w, hadj', hlt'⟩ | hancy
  · rcases path_start (G i) τ hτ hFUi w x q hq hwx with ⟨v, hvq, hvw, hadj, hlt⟩ | hancx
    · have : v = v' := hFUi v v' w hadj hlt hadj' hlt'
      subst this
      exact ⟨v, hvw, hvq, hv'q⟩
    · exfalso
      have h1 := tau_lt_of_tg (G i) τ hancx
      obtain ⟨c, hc, hcl⟩ := hFE i j hi hij u x hxu.symm (by omega)
      exact contra_anc (G i) τ hFUi x w u c hancx hc hcl hu
  · exfalso
    have hne : τ w ≠ τ y := fun e => hwy'  (hτ e)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hcl⟩ := hFE i j hi hij w y hwy hlt
      exact contra_anc (G i) τ hFUi y w w c hancy hc hcl le_rfl
    · have := tau_lt_of_tg (G i) τ hancy
      omega
end abs

theorem support_mapLe' {V : Type*} {G G' : SimpleGraph V} (h : G ≤ G') {u v : V} (p : G.Walk u v) :
    (p.mapLe h).support = p.support := by
  induction p with
  | nil => simp [SimpleGraph.Walk.mapLe]
  | cons h' p ih => simp [SimpleGraph.Walk.mapLe] at ih ⊢

section glue
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem idx_mono (ends : E → Sym2 V) (σ : ℕ → State V E) (K : ℕ) (hrun : IsRun ends σ K) :
    ∀ d k, k + d ≤ K → ∀ e, (σ k).idx e ≠ 0 → (σ (k + d)).idx e = (σ k).idx e := by
  intro d
  induction d with
  | zero => intro k _ e _; rfl
  | succ d ih =>
    intro k hk e he
    have h1 := ih k (by omega) e he
    have hst := hrun.2 (k + d) (by omega)
    have : (σ (k + (d + 1))).idx e = (σ (k + d)).idx e := by
      rcases hst with ⟨x, _, _, _, ht⟩ | ⟨x, y, e0, hc, h0, hend, ht⟩ | ⟨x, _, _, ht⟩
      · rw [show k + (d + 1) = k + d + 1 from rfl, ht]
      · rw [show k + (d + 1) = k + d + 1 from rfl, ht]
        have hne : e ≠ e0 := by
          rintro rfl; rw [h1] at h0; exact he h0
        simp only [Function.update_of_ne hne]
      · rw [show k + (d + 1) = k + d + 1 from rfl, ht]
    rw [this, h1]

theorem main_K (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hsimple : Function.Injective ends)
    (σ : ℕ → State V E) (K : ℕ) (hrun : IsCompletedRun ends σ K)
    (n : ℕ) (hn : n ≤ K) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (x y w : V) (us : List V) (hus : us ≠ []) (hw : us.getLast hus = w)
    (p : (edgeGraph ends (cls (σ n) j)).Walk x y) (hp : p.IsPath)
    (hps : p.support = x :: us ++ [y])
    (hord : us.length = 1 ∨ scanBefore (σ K) (us.head hus) w)
    (q : (edgeGraph ends (cls (σ n) i)).Walk w x) (hq : q.IsPath)
    (q' : (edgeGraph ends (cls (σ n) i)).Walk w y) (hq' : q'.IsPath) :
    ∃ z : V, z ≠ w ∧ z ∈ q.support ∧ z ∈ q'.support := by
  obtain ⟨hτ, hFU, hFE⟩ := final_facts ends hloop hsimple σ K hrun
  have hmono : ∀ l, 1 ≤ l → edgeGraph ends (cls (σ n) l) ≤ edgeGraph ends (cls (σ K) l) := by
    intro l hl u v huv
    rw [adj_cls ends hloop] at huv ⊢
    obtain ⟨e, he, h⟩ := huv
    refine ⟨e, ?_, h⟩
    have := idx_mono ends σ K hrun.1 (K - n) n (by omega) e (by omega)
    rw [show n + (K - n) = K by omega] at this
    rw [this]; exact he
  have hpK := hp.mapLe (hmono j (by omega))
  have hqK := hq.mapLe (hmono i hi)
  have hq'K := hq'.mapLe (hmono i hi)
  have hpsK : (p.mapLe (hmono j (by omega))).support = x :: us ++ [y] := by
    rw [support_mapLe', hps]
  set pK := p.mapLe (hmono j (by omega)) with hpK_def
  have hnd := hpK.support_nodup
  rw [hpsK] at hnd
  obtain ⟨u1, rest, rfl⟩ := List.exists_cons_of_ne_nil hus
  have hchain := pK.isChain_adj_support
  rw [hpsK] at hchain
  have hc2 : List.IsChain (edgeGraph ends (cls (σ K) j)).Adj ((x :: u1 :: rest) ++ [y]) := by
    simpa using hchain
  have hxu : (edgeGraph ends (cls (σ K) j)).Adj x u1 := by
    have := hchain
    simp only [List.cons_append, List.isChain_cons_cons] at this
    exact this.1
  have hwy : (edgeGraph ends (cls (σ K) j)).Adj w y := by
    obtain ⟨_, _, hl⟩ := List.isChain_append.1 hc2
    apply hl w _ y (by simp)
    rw [← hw]
    simp [List.getLast?_cons]
    rcases List.eq_nil_or_concat rest with rfl | ⟨L, b, rfl⟩ <;> simp
  have hwmem : w ∈ u1 :: rest := by rw [← hw]; exact List.getLast_mem _
  have hwx : w ≠ x := by
    rintro rfl
    exact (List.nodup_cons.1 hnd).1 (List.mem_append_left _ hwmem)
  have hwy' : w ≠ y := by
    rintro rfl
    have := hnd
    rw [List.cons_append, List.nodup_cons, List.nodup_append] at this
    exact this.2.2.2 w hwmem w (by simp) rfl
  have hu : (σ K).order.idxOf u1 ≤ (σ K).order.idxOf w := by
    rcases hord with h | h
    · have : rest = [] := by simpa using h
      subst this
      simp at hw; rw [hw]
    · exact le_of_lt h
  obtain ⟨z, hz, hz1, hz2⟩ := abs_main (fun v => (σ K).order.idxOf v) hτ
    (fun l => edgeGraph ends (cls (σ K) l)) hFU hFE i j hi hij x y w u1 hxu hu hwy hwx hwy'
    (q.mapLe (hmono i hi)) hqK (q'.mapLe (hmono i hi)) hq'K
  rw [support_mapLe'] at hz1 hz2
  exact ⟨z, hz, hz1, hz2⟩

end glue
theorem main
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hV : 2 ≤ Fintype.card V)
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hsimple : Function.Injective ends)
    (σ : ℕ → State V E) (K : ℕ) (hrun : IsCompletedRun ends σ K)
    (n : ℕ) (hn : n ≤ K) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ Fintype.card E)
    (x y w : V) (us : List V) (hus : us ≠ []) (hw : us.getLast hus = w)
    (p : (edgeGraph ends (cls (σ n) j)).Walk x y) (hp : p.IsPath)
    (hps : p.support = x :: us ++ [y])
    (hord : us.length = 1 ∨ scanBefore (σ K) (us.head hus) w)
    (q : (edgeGraph ends (cls (σ n) i)).Walk w x) (hq : q.IsPath)
    (q' : (edgeGraph ends (cls (σ n) i)).Walk w y) (hq' : q'.IsPath) :
    ∃ z : V, z ≠ w ∧ z ∈ q.support ∧ z ∈ q'.support :=
  main_K ends hloop hsimple σ K hrun n hn i j hi hij x y w us hus hw p hp hps hord q hq q' hq'

end NagamochiIbaraki.NodeConn

theorem solution
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hV : 2 ≤ Fintype.card V)
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hsimple : Function.Injective ends)
    (σ : ℕ → NagamochiIbaraki.NodeConn.State V E) (K : ℕ)
    (hrun : NagamochiIbaraki.NodeConn.IsCompletedRun ends σ K)
    (n : ℕ) (hn : n ≤ K) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ Fintype.card E)
    (x y w : V) (us : List V) (hus : us ≠ []) (hw : us.getLast hus = w)
    (p : (NagamochiIbaraki.NodeConn.edgeGraph ends
      (NagamochiIbaraki.NodeConn.cls (σ n) j)).Walk x y) (hp : p.IsPath)
    (hps : p.support = x :: us ++ [y])
    (hord : us.length = 1 ∨ NagamochiIbaraki.NodeConn.scanBefore (σ K) (us.head hus) w)
    (q : (NagamochiIbaraki.NodeConn.edgeGraph ends
      (NagamochiIbaraki.NodeConn.cls (σ n) i)).Walk w x) (hq : q.IsPath)
    (q' : (NagamochiIbaraki.NodeConn.edgeGraph ends
      (NagamochiIbaraki.NodeConn.cls (σ n) i)).Walk w y) (hq' : q'.IsPath) :
    ∃ z : V, z ≠ w ∧ z ∈ q.support ∧ z ∈ q'.support :=
  NagamochiIbaraki.NodeConn.main hV ends hloop hsimple σ K hrun n hn i j hi hij hj x y w us hus hw
    p hp hps hord q hq q' hq'
