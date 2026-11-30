-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.Recursion.lemma_9_tree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:15:23.393046+00:00
-- url     : https://prove2.me/submissions/3a1b254f-6fbc-4e1c-b2cc-97583a23f206

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets
import Theorems.hex_61.hex_17.Thm_TarskiQuasiFPT_UpperBound_lemma_7
import Theorems.hex_42.hex_3d.Thm_TarskiQuasiFPT_UpperBound_lemma_8

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound
namespace D1

/-! ## Decision-tree combinators -/

def dsim {ι ι' κ κ' α α' : Type*} (φ : ι' → ι) (ψ : ι' → κ → κ') (ω : α' → α) :
    DecisionTree ι' κ' α' → DecisionTree ι κ α
  | .leaf a => .leaf (ω a)
  | .node i next => .node (φ i) (fun r => dsim φ ψ ω (next (ψ i r)))

theorem dsim_eval {ι ι' κ κ' α α' : Type*} (φ : ι' → ι) (ψ : ι' → κ → κ') (ω : α' → α)
    (T : DecisionTree ι' κ' α') (f : ι → κ) :
    (dsim φ ψ ω T).eval f = ω (T.eval (fun z => ψ z (f (φ z)))) := by
  induction T with
  | leaf a => rfl
  | node i next ih => simp only [dsim, DecisionTree.eval]; exact ih _

theorem dsim_queries {ι ι' κ κ' α α' : Type*} (φ : ι' → ι) (ψ : ι' → κ → κ') (ω : α' → α)
    (T : DecisionTree ι' κ' α') (f : ι → κ) :
    (dsim φ ψ ω T).queries f = T.queries (fun z => ψ z (f (φ z))) := by
  induction T with
  | leaf a => rfl
  | node i next ih => simp only [dsim, DecisionTree.queries]; rw [ih]

def dbind {ι κ α β : Type*} (k : α → DecisionTree ι κ β) :
    DecisionTree ι κ α → DecisionTree ι κ β
  | .leaf a => k a
  | .node i next => .node i (fun r => dbind k (next r))

theorem dbind_eval {ι κ α β : Type*} (k : α → DecisionTree ι κ β) (T : DecisionTree ι κ α)
    (f : ι → κ) : (dbind k T).eval f = (k (T.eval f)).eval f := by
  induction T with
  | leaf a => rfl
  | node i next ih => simp only [dbind, DecisionTree.eval]; exact ih _

theorem dbind_queries {ι κ α β : Type*} (k : α → DecisionTree ι κ β) (T : DecisionTree ι κ α)
    (f : ι → κ) : (dbind k T).queries f = T.queries f + (k (T.eval f)).queries f := by
  induction T with
  | leaf a => simp [dbind, DecisionTree.queries, DecisionTree.eval]
  | node i next ih =>
    simp only [dbind, DecisionTree.queries, DecisionTree.eval]; rw [ih]; omega

theorem label_le_iff (a b : Label) : a ≤ b ↔ (a = Label.neg ∨ b = Label.pos) := by
  cases a <;> cases b <;> decide

/-! ## Padding -/

section Pad
variable {n d m : ℕ}

def restr (hdm : d ≤ m) (x : Point n m) : Point n d := fun i => x (Fin.castLE hdm i)

def pad (a : Fin n) (z : Point n d) : Point n m :=
  fun i => if h : (i : ℕ) < d then z ⟨i, h⟩ else a

theorem pad_castLE (hdm : d ≤ m) (a : Fin n) (z : Point n d) (i : Fin d) :
    (pad a z : Point n m) (Fin.castLE hdm i) = z i := by
  simp [pad, i.isLt]

theorem restr_pad (hdm : d ≤ m) (a : Fin n) (z : Point n d) :
    restr hdm (pad a z : Point n m) = z := by
  funext i; exact pad_castLE hdm a z i

theorem restr_mono (hdm : d ≤ m) {x y : Point n m} (h : x ≤ y) : restr hdm x ≤ restr hdm y :=
  fun i => h _

theorem pad_mono (a : Fin n) {z z' : Point n d} (h : z ≤ z') :
    (pad a z : Point n m) ≤ pad a z' := by
  intro i; simp only [pad]; split_ifs
  · exact h _
  · exact le_rfl

def padF (hdm : d ≤ m) (a : Fin n) (g : Point n d → Point n d × Label) :
    Point n m → Point n m × Label :=
  fun x => (pad a (g (restr hdm x)).1, (g (restr hdm x)).2)

theorem padF_safe (hdm : d ≤ m) (a : Fin n) (g : Point n d → Point n d × Label)
    (hg : IsSafe g) : IsSafe (padF hdm a g) := by
  constructor
  · intro x y hxy
    have := hg.1 (restr_mono hdm hxy)
    exact ⟨pad_mono a this.1, this.2⟩
  · intro s
    let s' : Slice n d := fun i => s (Fin.castLE hdm i)
    obtain ⟨z, ⟨hz1, hz2⟩, hzu⟩ := hg.2 s'
    let x : Point n m := fun i => if h : (i : ℕ) < d then z ⟨i, h⟩ else (s i).getD a
    have hrx : restr hdm x = z := by
      funext i; simp [x, restr, i.isLt]
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro i b hb
      simp only [x]
      split_ifs with h
      · exact hz1 ⟨i, h⟩ b (by simpa [s'] using hb)
      · simp [hb]
    · intro i hi
      simp only [padF, hrx]
      simp only [pad, x]
      split_ifs with h
      · exact hz2 ⟨i, h⟩ (by simpa [s'] using hi)
      · simp [hi]
    · rintro x' ⟨h1, h2⟩
      have hr : restr hdm x' = z := by
        refine hzu _ ⟨fun i b hb => h1 _ b hb, fun i hi => ?_⟩
        have := h2 (Fin.castLE hdm i) hi
        simp only [padF, pad_castLE] at this
        exact this
      funext i
      by_cases h : (i : ℕ) < d
      · have : x' i = restr hdm x' ⟨i, h⟩ := rfl
        rw [this, hr]; simp [x, h]
      · cases hs : s i with
        | none =>
          have := h2 i hs
          simp only [padF, pad, h, dite_false] at this
          simp [x, h, hs, this]
        | some b =>
          simp [x, h, hs, h1 i b hs]

theorem padF_sol (hdm : d ≤ m) (a : Fin n) (g : Point n d → Point n d × Label)
    (x : Point n m) (hx : IsSolution (padF hdm a g) x) : IsSolution g (restr hdm x) := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, h2⟩
    have := restr_mono hdm h1
    simp only [padF, restr_pad] at this
    exact this
  · right
    refine ⟨?_, h2⟩
    have := restr_mono hdm h1
    simp only [padF, restr_pad] at this
    exact this

theorem safe_pad' (hd : 1 ≤ d) (hdm : d ≤ m) (B : ℕ)
    (hU : ∃ U : DecisionTree (Point n m) (Point n m × Label) (Point n m),
      ∀ g : Point n m → Point n m × Label, IsSafe g → IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ U : DecisionTree (Point n d) (Point n d × Label) (Point n d),
      ∀ g : Point n d → Point n d × Label, IsSafe g → IsSolution g (U.eval g) ∧ U.queries g ≤ B := by
  obtain ⟨U, hU⟩ := hU
  have ha : Nonempty (Fin n) := by
    cases U with
    | leaf p => exact ⟨p ⟨0, by omega⟩⟩
    | node p _ => exact ⟨p ⟨0, by omega⟩⟩
  obtain ⟨a⟩ := ha
  refine ⟨dsim (restr hdm) (fun _ r => ((pad a r.1 : Point n m), r.2)) (restr hdm) U,
    fun g hg => ?_⟩
  have h := hU (padF hdm a g) (padF_safe hdm a g hg)
  rw [dsim_eval, dsim_queries]
  exact ⟨padF_sol hdm a g _ h.1, h.2⟩

end Pad

/-! ## Slicing the last coordinate -/

section Slice
variable {n m : ℕ}

def ext (z : Point n m) (t : Fin n) : Point n (m + 1) := Fin.snoc (α := fun _ => Fin n) z t

@[simp] theorem ext_last (z : Point n m) (t : Fin n) : ext z t (Fin.last m) = t :=
  Fin.snoc_last (α := fun _ => Fin n) _ _

@[simp] theorem ext_cs (z : Point n m) (t : Fin n) (i : Fin m) : ext z t i.castSucc = z i :=
  Fin.snoc_castSucc (α := fun _ => Fin n) _ _ _

theorem ext_le_iff (z z' : Point n m) (t t' : Fin n) : ext z t ≤ ext z' t' ↔ z ≤ z' ∧ t ≤ t' := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last m)⟩
  · rintro ⟨h1, h2⟩ i
    induction i using Fin.lastCases with
    | last => simpa using h2
    | cast j => simpa using h1 j

theorem ext_init (x : Point n (m + 1)) : ext (Fin.init x) (x (Fin.last m)) = x :=
  Fin.snoc_init_self (α := fun _ => Fin n) x

theorem init_ext (z : Point n m) (t : Fin n) : Fin.init (ext z t) = z :=
  Fin.init_snoc (α := fun _ => Fin n) _ _

def lab (t : Fin n) (r : Point n (m + 1)) (l : Label) : Label :=
  if t < r (Fin.last m) ∨ (r (Fin.last m) = t ∧ l = Label.pos) then Label.pos else Label.neg

def sliceF (g : Point n (m + 1) → Point n (m + 1) × Label) (t : Fin n) :
    Point n m → Point n m × Label :=
  fun z => (Fin.init (g (ext z t)).1, lab t (g (ext z t)).1 (g (ext z t)).2)

theorem sliceF_safe (g : Point n (m + 1) → Point n (m + 1) × Label) (hg : IsSafe g)
    (t : Fin n) : IsSafe (sliceF g t) := by
  constructor
  · intro z z' hzz
    have hy : ext z t ≤ ext z' t := (ext_le_iff _ _ _ _).2 ⟨hzz, le_rfl⟩
    have hgy := hg.1 hy
    refine ⟨fun i => hgy.1 i.castSucc, ?_⟩
    have hl := hgy.2
    have hlast := hgy.1 (Fin.last m)
    simp only [sliceF, lab]
    rw [label_le_iff] at hl ⊢
    split_ifs with h1 h2 h2
    · right; rfl
    · exfalso; apply h2
      rcases h1 with h1 | ⟨h1, h1'⟩
      · exact Or.inl (lt_of_lt_of_le h1 hlast)
      · rcases lt_or_eq_of_le hlast with h3 | h3
        · exact Or.inl (lt_of_eq_of_lt h1.symm h3)
        · rcases hl with hl | hl
          · rw [h1'] at hl; exact absurd hl (by decide)
          · exact Or.inr ⟨h3.symm.trans h1, hl⟩
    · left; rfl
    · left; rfl
  · intro s'
    let s : Slice n (m + 1) := Fin.snoc (α := fun _ => Option (Fin n)) s' (some t)
    have hs_last : s (Fin.last m) = some t := Fin.snoc_last (α := fun _ => Option (Fin n)) _ _
    have hs_cs : ∀ i : Fin m, s i.castSucc = s' i :=
      fun i => Fin.snoc_castSucc (α := fun _ => Option (Fin n)) _ _ _
    -- correspondence
    have hcorr : ∀ z : Point n m, (InSlice s' z ∧ IsSliceFixed (sliceF g t) s' z) →
        (InSlice s (ext z t) ∧ IsSliceFixed g s (ext z t)) := by
      rintro z ⟨h1, h2⟩
      refine ⟨fun i b hb => ?_, fun i hi => ?_⟩
      · induction i using Fin.lastCases with
        | last => rw [hs_last] at hb; cases hb; simp
        | cast j => rw [hs_cs] at hb; simpa using h1 j b hb
      · induction i using Fin.lastCases with
        | last => rw [hs_last] at hi; cases hi
        | cast j =>
          rw [hs_cs] at hi
          have := h2 j hi
          simp only [sliceF, Fin.init] at this
          simpa using this
    obtain ⟨x, ⟨hx1, hx2⟩, hxu⟩ := hg.2 s
    have hxl : x (Fin.last m) = t := hx1 _ _ hs_last
    have hx : ext (Fin.init x) t = x := by rw [← hxl]; exact ext_init x
    refine ⟨Fin.init x, ⟨fun i b hb => ?_, fun i hi => ?_⟩, fun z hz => ?_⟩
    · exact hx1 i.castSucc b (by rw [hs_cs]; exact hb)
    · have := hx2 i.castSucc (by rw [hs_cs]; exact hi)
      simp only [sliceF, hx]
      exact this
    · have := hxu _ (hcorr z hz)
      rw [← this, init_ext]

end Slice

/-! ## Lemma 9 -/

section L9
variable {n m : ℕ} [NeZero n]

noncomputable def out (Q : QASet n (m + 1)) (t : Fin n) (z : Point n m)
    (r : Point n (m + 1) × Label) : Point n (m + 1) :=
  if t < r.1 (Fin.last m) then J (Function.update Q (ext z t) (some r))
  else if r.1 (Fin.last m) < t then M (Function.update Q (ext z t) (some r))
  else ext z t

theorem key (Q : QASet n (m + 1)) (hQ : IsSafeQA Q) (t : Fin n)
    (ht : ∀ x ∈ FixMinus Q, x (Fin.last m) ≤ t) (ht' : ∀ y ∈ FixPlus Q, t ≤ y (Fin.last m))
    (g : Point n (m + 1) → Point n (m + 1) × Label) (hg : IsSafe g) (hgQ : Consistent g Q)
    (z : Point n m) (hz : IsSolution (sliceF g t) z) :
    IsSolution g (out Q t z (g (ext z t))) := by
  classical
  set y := ext z t with hy
  set r := g y with hr
  set Q'' := Function.update Q y (some r) with hQ''
  have hcons : Consistent g Q'' := by
    intro x r' hx
    by_cases hxy : x = y
    · subst hxy; rw [hQ'', Function.update_self] at hx; cases hx; rfl
    · rw [hQ'', Function.update_of_ne hxy] at hx; exact hgQ x r' hx
  have hsafe : IsSafeQA Q'' := ⟨g, hg, hcons⟩
  have hsub : QASubset Q Q'' := by
    intro x r' hx
    by_cases hxy : x = y
    · subst hxy; rw [hQ'', Function.update_self, ← hgQ _ _ hx]
    · rw [hQ'', Function.update_of_ne hxy]; exact hx
  have L7 := lemma_7 Q Q'' hQ hsafe hsub
  have hQy : Q'' y = some r := by rw [hQ'', Function.update_self]
  have hstar : ∀ x : Point n (m + 1), InSlice allStar x := fun x i a h => by
    simp [allStar] at h
  have hfixJ : ∀ x ∈ Fix Q'', J Q'' ≤ x := by
    intro x hx; unfold Fix at hx
    exact ((Finset.mem_filter.1 hx).2 allStar (hstar x)).1
  have hfixM : ∀ x ∈ Fix Q'', x ≤ M Q'' := by
    intro x hx; unfold Fix at hx
    exact ((Finset.mem_filter.1 hx).2 allStar (hstar x)).2
  have hsz : sliceF g t z = (Fin.init r.1, lab t r.1 r.2) := rfl
  unfold IsSolution IsPosSolution IsNegSolution at hz
  rw [hsz] at hz
  rcases lt_trichotomy t (r.1 (Fin.last m)) with h | h | h
  · -- Case 1.1
    have hout : out Q t z r = J Q'' := by simp [out, h, hQ'', hy]
    rw [hout]
    have hlab : lab t r.1 r.2 = Label.pos := if_pos (Or.inl h)
    have hzle : z ≤ Fin.init r.1 := by
      rcases hz with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · rw [hlab] at h2; cases h2
    left
    refine (lemma_8 Q'' hsafe).1 ?_ g hg hcons
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hx1 := ht x (L7.2.1 hx)
    have hxF : x ∈ Fix Q'' := by (first | unfold FixMinus at hx | unfold FixPlus at hx); exact (Finset.mem_filter.1 hx).1
    set y' := ext z (r.1 (Fin.last m)) with hy'
    have hyy' : y ≤ y' := (ext_le_iff _ _ _ _).2 ⟨le_rfl, h.le⟩
    have hpost : IsPostfixed Q'' allStar y' := by
      refine ⟨hstar _, fun hh hhm hhc i _ => ?_⟩
      have hhy : hh y = r := hhc y r hQy
      have := (hhm hyy').1
      rw [hhy] at this
      induction i using Fin.lastCases with
      | last => simpa [hy'] using this (Fin.last m)
      | cast j =>
        have h2 := this j.castSucc
        simp only [hy', ext_cs]
        exact le_trans (hzle j) h2
    have hy'J : y' ≤ J Q'' := by
      unfold J Js
      exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpost⟩)
    have := (hy'J.trans (hfixJ x hxF)) (Fin.last m)
    simp only [hy', ext_last] at this
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans this hx1) h)
  · -- Case 1.2 / 2.2
    have hout : out Q t z r = y := by
      simp [out, h, hy]
    rw [hout]
    cases hl : r.2 with
    | pos =>
      have hlab : lab t r.1 r.2 = Label.pos := if_pos (Or.inr ⟨h.symm, hl⟩)
      have hzle : z ≤ Fin.init r.1 := by
        rcases hz with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · rw [hlab] at h2; cases h2
      left
      refine ⟨?_, hl⟩
      intro i
      induction i using Fin.lastCases with
      | last => show ext z t (Fin.last m) ≤ r.1 (Fin.last m); rw [ext_last]; exact h.le
      | cast j => show ext z t j.castSucc ≤ r.1 j.castSucc; rw [ext_cs]; exact hzle j
    | neg =>
      have hlab : lab t r.1 r.2 = Label.neg := by
        unfold lab; rw [if_neg]; rintro (h1 | ⟨_, h2⟩)
        · exact lt_irrefl _ (h ▸ h1)
        · rw [hl] at h2; cases h2
      have hzle : Fin.init r.1 ≤ z := by
        rcases hz with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [hlab] at h2; cases h2
        · exact h1
      right
      refine ⟨?_, hl⟩
      intro i
      induction i using Fin.lastCases with
      | last => show r.1 (Fin.last m) ≤ ext z t (Fin.last m); rw [ext_last]; exact h.ge
      | cast j => show r.1 j.castSucc ≤ ext z t j.castSucc; rw [ext_cs]; exact hzle j
  · -- Case 2.1
    have hout : out Q t z r = M Q'' := by
      simp [out, h, not_lt.2 h.le, hQ'', hy]
    rw [hout]
    have hlab : lab t r.1 r.2 = Label.neg := by
      unfold lab; rw [if_neg]; rintro (h1 | ⟨h1, _⟩)
      · exact lt_asymm h h1
      · exact lt_irrefl _ (h1 ▸ h)
    have hzle : Fin.init r.1 ≤ z := by
      rcases hz with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [hlab] at h2; cases h2
      · exact h1
    right
    refine (lemma_8 Q'' hsafe).2 ?_ g hg hcons
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hx1 := ht' x (L7.2.2 hx)
    have hxF : x ∈ Fix Q'' := by (first | unfold FixMinus at hx | unfold FixPlus at hx); exact (Finset.mem_filter.1 hx).1
    set y' := ext z (r.1 (Fin.last m)) with hy'
    have hyy' : y' ≤ y := (ext_le_iff _ _ _ _).2 ⟨le_rfl, h.le⟩
    have hpre : IsPrefixed Q'' allStar y' := by
      refine ⟨hstar _, fun hh hhm hhc i _ => ?_⟩
      have hhy : hh y = r := hhc y r hQy
      have := (hhm hyy').1
      rw [hhy] at this
      induction i using Fin.lastCases with
      | last => simpa [hy'] using this (Fin.last m)
      | cast j =>
        have h2 := this j.castSucc
        simp only [hy', ext_cs]
        exact le_trans h2 (hzle j)
    have hy'M : M Q'' ≤ y' := by
      unfold M Ms
      exact Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpre⟩)
    have := ((hfixM x hxF).trans hy'M) (Fin.last m)
    simp only [hy', ext_last] at this
    exact lt_irrefl _ (lt_of_lt_of_le h (le_trans hx1 this))

theorem lemma9_m (Q : QASet n (m + 1)) (hQ : IsSafeQA Q)
    (hsep : CoordSeparable (Fin.last m) (FixMinus Q) (FixPlus Q)) (B : ℕ)
    (hB : ∃ U : DecisionTree (Point n m) (Point n m × Label) (Point n m),
      ∀ g : Point n m → Point n m × Label, IsSafe g →
        IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ T : DecisionTree (Point n (m + 1)) (Point n (m + 1) × Label) (Point n (m + 1)),
      ∀ g : Point n (m + 1) → Point n (m + 1) × Label, IsSafe g → Consistent g Q →
        IsSolution g (T.eval g) ∧ T.queries g ≤ B + 1 := by
  classical
  by_cases hFM : FixMinus Q = ∅
  · refine ⟨.leaf (J Q), fun g hg hgQ => ⟨Or.inl ((lemma_8 Q hQ).1 hFM g hg hgQ), ?_⟩⟩
    simp [DecisionTree.queries]
  obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image (FixMinus Q) (fun x => x (Fin.last m))
    (Finset.nonempty_iff_ne_empty.2 hFM)
  set t := x0 (Fin.last m)
  obtain ⟨U, hU⟩ := hB
  refine ⟨dbind (fun z => DecisionTree.node (ext z t) (fun r => DecisionTree.leaf (out Q t z r)))
    (dsim (fun z => ext z t) (fun _ r => (Fin.init r.1, lab t r.1 r.2)) id U),
    fun g hg hgQ => ?_⟩
  have hS := hU (sliceF g t) (sliceF_safe g hg t)
  rw [dbind_eval, dbind_queries, dsim_eval, dsim_queries]
  simp only [DecisionTree.eval, DecisionTree.queries, id]
  refine ⟨key Q hQ t hmax (fun y hy => hsep x0 hx0 y hy) g hg hgQ _ hS.1, ?_⟩
  have := hS.2
  change U.queries (sliceF g t) + (1 + 0) ≤ B + 1
  omega

end L9
end D1
end TarskiQuasiFPT.UpperBound

open TarskiQuasiFPT.UpperBound in
theorem solution {n k : ℕ} [NeZero n] (c : Fin k) (hc : (c : ℕ) + 1 = k)
    (Q : QASet n k) (hQ : IsSafeQA Q)
    (hsep : CoordSeparable c (FixMinus Q) (FixPlus Q)) (B : ℕ)
    (hB : ∃ U : DecisionTree (Point n (k - 1)) (Point n (k - 1) × Label) (Point n (k - 1)),
      ∀ g : Point n (k - 1) → Point n (k - 1) × Label, IsSafe g →
        IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ T : DecisionTree (Point n k) (Point n k × Label) (Point n k),
      ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        IsSolution g (T.eval g) ∧ T.queries g ≤ B + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := c.isLt; omega⟩
  obtain rfl : c = Fin.last m := Fin.ext (by simp; omega)
  exact D1.lemma9_m Q hQ hsep B hB
