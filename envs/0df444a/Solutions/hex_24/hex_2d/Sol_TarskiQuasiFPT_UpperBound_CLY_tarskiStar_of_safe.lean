-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.CLY.tarskiStar_of_safe
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:35:34.767054+00:00
-- url     : https://prove2.me/submissions/8c187ec4-59bc-4260-87fc-a10e284ed2b6

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound.CLY

inductive Sym where
  | neg | zero | pos | le | ge | none
  deriving DecidableEq, Repr

namespace Sym

def Holds : Sym → ℤ → Prop
  | neg, d => d = -1
  | zero, d => d = 0
  | pos, d => d = 1
  | le, d => d ≤ 0
  | ge, d => 0 ≤ d
  | none, _ => True

def Dom (a b : Sym) : Prop := ∀ d : ℤ, -1 ≤ d → d ≤ 1 → a.Holds d → b.Holds d

def IsExact (a : Sym) : Prop := a = neg ∨ a = zero ∨ a = pos

instance (a : Sym) : Decidable a.IsExact := by unfold IsExact; infer_instance

def IsUp (a : Sym) : Prop := a = pos ∨ a = zero ∨ a = ge

def IsDown (a : Sym) : Prop := a = neg ∨ a = zero ∨ a = le

instance (a : Sym) : Decidable a.IsUp := by unfold IsUp; infer_instance
instance (a : Sym) : Decidable a.IsDown := by unfold IsDown; infer_instance

def capGe : Sym → Sym
  | none => ge | ge => ge | le => zero | zero => zero | pos => pos | neg => neg

def capLe : Sym → Sym
  | none => le | le => le | ge => zero | zero => zero | neg => neg | pos => pos

def capPlus (a b : Sym) : Sym :=
  match b with
  | pos => pos
  | ge => a.capGe
  | _ => a

def capMinus (a b : Sym) : Sym :=
  match b with
  | neg => neg
  | le => a.capLe
  | _ => a

def ofSign (d : ℤ) : Sym := if d < 0 then neg else if d = 0 then zero else pos

def val : Sym → ℤ
  | neg => -1 | pos => 1 | _ => 0

end Sym

variable {n k : ℕ}

abbrev PI (n k : ℕ) := Point n k → Fin k → Sym

def Dominates (p p' : PI n k) : Prop := ∀ x i, (p x i).Dom (p' x i)

def IsSucc (i : Fin k) (y y' : Point n k) : Prop :=
  (y' i : ℕ) = (y i : ℕ) + 1 ∧ ∀ j, j ≠ i → y' j = y j

def IsMonotonePI (p : PI n k) : Prop :=
  (∀ x i, p x i = .pos → ∀ y, x ≤ y → y i = x i →
      p y i = .pos ∧ ∀ y', IsSucc i y y' → (p y' i).IsUp) ∧
  (∀ x i, p x i = .neg → ∀ y, y ≤ x → y i = x i →
      p y i = .neg ∧ ∀ y', IsSucc i y' y → (p y' i).IsDown) ∧
  (∀ x i, p x i = .zero →
      (∀ y, y ≤ x → y i = x i → (p y i).IsDown) ∧ (∀ y, x ≤ y → y i = x i → (p y i).IsUp)) ∧
  (∀ x i, p x i = .le → ∀ y, y ≤ x → y i = x i → p y i = .neg ∨ p y i = .le) ∧
  (∀ x i, p x i = .ge → ∀ y, x ≤ y → y i = x i → p y i = .pos ∨ p y i = .ge) ∧
  (∀ x i, (x i : ℕ) = 0 → (p x i).IsUp) ∧
  (∀ x i, (x i : ℕ) + 1 = n → (p x i).IsDown)

def IsPost (p : PI n k) (s : Slice n k) (x : Point n k) : Prop :=
  InSlice s x ∧ ∀ i, s i = none → (p x i).IsUp

def IsPre (p : PI n k) (s : Slice n k) (x : Point n k) : Prop :=
  InSlice s x ∧ ∀ i, s i = none → (p x i).IsDown

open Classical in

noncomputable def JsP [NeZero n] (p : PI n k) (s : Slice n k) : Point n k :=
  (Finset.univ.filter fun x => IsPost p s x).sup id

open Classical in

noncomputable def MsP [NeZero n] (p : PI n k) (s : Slice n k) : Point n k :=
  (Finset.univ.filter fun x => IsPre p s x).inf id

def IsSafePI [NeZero n] (p : PI n k) : Prop :=
  ∀ s : Slice n k,
    (∀ x, InSlice s x → x < JsP p s →
        (∀ i, s i = none → x i < JsP p s i → (p x i).IsExact) ∧
        ∃ i, s i = none ∧ x i < JsP p s i ∧ p x i = .pos) ∧
    (∀ x, InSlice s x → MsP p s < x →
        (∀ i, s i = none → MsP p s i < x i → (p x i).IsExact) ∧
        ∃ i, s i = none ∧ MsP p s i < x i ∧ p x i = .neg)

def sgnOf (r : Point n k × Label) (x : Point n k) (i : Fin k) : ℤ :=
  Int.sign ((r.1 i : ℤ) - (x i : ℤ))

def sgnAt (f : Point n k → Point n k × Label) (x : Point n k) (i : Fin k) : ℤ := sgnOf (f x) x i

def restrictSignR (p : PI n k) (r : Point n k × Label) (x : Point n k) (i : Fin k) : ℤ :=
  match p x i with
  | .neg => -1
  | .zero => 0
  | .pos => 1
  | .ge => max (sgnOf r x i) 0
  | .le => min (sgnOf r x i) 0
  | .none => sgnOf r x i

def restrictSign (p : PI n k) (f : Point n k → Point n k × Label) (x : Point n k) (i : Fin k) :
    ℤ := restrictSignR p (f x) x i

def stepPt [NeZero n] (x : Point n k) (d : Fin k → ℤ) : Point n k :=
  fun i => ⟨min (n - 1) (((x i : ℤ) + d i).toNat),
    lt_of_le_of_lt (min_le_left _ _) (by have := NeZero.pos n; omega)⟩

def Respects (p : PI n k) (f : Point n k → Point n k × Label) : Prop :=
  ∀ x, (∀ i, p x i ≠ .pos ∧ p x i ≠ .neg) → ∀ i, (p x i).Holds (sgnAt f x i)

open Classical in

noncomputable def plusStage1 (p : PI n k) (q : Point n k) (ℓ : Fin k) : PI n k := fun z i =>
  if i = ℓ ∧ q ≤ z ∧ z ℓ = q ℓ then .pos
  else if i = ℓ ∧ ∃ x, q ≤ x ∧ x ℓ = q ℓ ∧ IsSucc ℓ x z then (p z i).capGe
  else p z i

def plusCond (p' : PI n k) (x : Point n k) (i : Fin k) : Prop :=
  ∃ y, x ≤ y ∧ x i < y i ∧ ∀ j, ¬ (p' y j).IsUp → x j = y j

open Classical in

noncomputable def plusStage2 (p' : PI n k) : PI n k := fun z i =>
  if plusCond p' z i ∧ (p' z i = .pos ∨ p' z i = .ge ∨ p' z i = .none) then .pos
  else if (plusCond p' z i ∧ (p' z i = .zero ∨ p' z i = .le)) ∨
      (∃ x, IsSucc i x z ∧ plusCond p' x i ∧ (p' x i = .pos ∨ p' x i = .ge ∨ p' x i = .none))
    then .ge
  else .none

noncomputable def genPlus (p : PI n k) (q : Point n k) (ℓ : Fin k) : PI n k := fun z i =>
  Sym.capPlus (plusStage1 p q ℓ z i) (plusStage2 (plusStage1 p q ℓ) z i)

open Classical in

noncomputable def minusStage1 (p : PI n k) (q : Point n k) (ℓ : Fin k) : PI n k := fun z i =>
  if i = ℓ ∧ z ≤ q ∧ z ℓ = q ℓ then .neg
  else if i = ℓ ∧ ∃ x, x ≤ q ∧ x ℓ = q ℓ ∧ IsSucc ℓ z x then (p z i).capLe
  else p z i

def minusCond (p' : PI n k) (x : Point n k) (i : Fin k) : Prop :=
  ∃ y, y ≤ x ∧ y i < x i ∧ ∀ j, ¬ (p' y j).IsDown → x j = y j

open Classical in

noncomputable def minusStage2 (p' : PI n k) : PI n k := fun z i =>
  if minusCond p' z i ∧ (p' z i = .neg ∨ p' z i = .le ∨ p' z i = .none) then .neg
  else if (minusCond p' z i ∧ (p' z i = .zero ∨ p' z i = .ge)) ∨
      (∃ x, IsSucc i z x ∧ minusCond p' x i ∧ (p' x i = .neg ∨ p' x i = .le ∨ p' x i = .none))
    then .le
  else .none

noncomputable def genMinus (p : PI n k) (q : Point n k) (ℓ : Fin k) : PI n k := fun z i =>
  Sym.capMinus (minusStage1 p q ℓ z i) (minusStage2 (minusStage1 p q ℓ) z i)

def downAt (q : Point n k) (ℓ : Fin k) : Point n k :=
  Function.update q ℓ ⟨(q ℓ : ℕ) - 1, by have := (q ℓ).isLt; omega⟩

def upAt [NeZero n] (q : Point n k) (ℓ : Fin k) : Point n k :=
  Function.update q ℓ ⟨min ((q ℓ : ℕ) + 1) (n - 1),
    lt_of_le_of_lt (min_le_right _ _) (by have := NeZero.pos n; omega)⟩

noncomputable def genZero [NeZero n] (p : PI n k) (q : Point n k) (ℓ : Fin k) : PI n k :=
  let p1 := if 0 < (q ℓ : ℕ) ∧ p (downAt q ℓ) ℓ ≠ .pos then genPlus p (downAt q ℓ) ℓ else p
  if (q ℓ : ℕ) + 1 < n ∧ p (upAt q ℓ) ℓ ≠ .neg then genMinus p1 (upAt q ℓ) ℓ else p1

noncomputable def gen [NeZero n] (p : PI n k) (q : Point n k) (ℓ : Fin k) (b : ℤ) : PI n k :=
  if b = 1 then genPlus p q ℓ else if b = -1 then genMinus p q ℓ else genZero p q ℓ

noncomputable def updateCoords [NeZero n] (r : Point n k × Label) (q : Point n k) :
    PI n k → List (Fin k) → PI n k
  | p, [] => p
  | p, i :: is =>
      updateCoords r q (if (p q i).IsExact then p else gen p q i (restrictSignR p r q i)) is

noncomputable def update [NeZero n] (r : Point n k × Label) (p : PI n k) (q : Point n k) :
    PI n k :=
  updateCoords r q p (List.finRange k)

def p0 : PI n k := fun x i =>
  if (x i : ℕ) = 0 then (if (x i : ℕ) + 1 = n then .zero else .ge)
  else if (x i : ℕ) + 1 = n then .le else .none

open Classical in

noncomputable def labOf (S : List (Point n k × Label)) (x : Point n k) : Label :=
  if ∃ y ∈ S, y.1 ≤ x ∧ y.2 = Label.pos then Label.pos else Label.neg

noncomputable def answer [NeZero n] (p : PI n k) (q : Point n k) (lab : Label) :
    Point n k × Label :=
  (stepPt q (fun i => (p q i).val), lab)

open Classical in

noncomputable def pick [NeZero n] (p : PI n k) (S : List (Point n k × Label)) : Point n k :=
  if ∃ y ∈ S, y.1 ≤ JsP p allStar ∧ y.2 = Label.pos then JsP p allStar else MsP p allStar

noncomputable def sim [NeZero n] :
    DecisionTree (Point n k) (Point n k × Label) (Point n k) → PI n k →
      List (Point n k × Label) → DecisionTree (Point n k) (Point n k × Label) (Point n k)
  | .leaf x, p, S => .node x (fun r => .leaf (pick (update r p x) ((x, r.2) :: S)))
  | .node q next, p, S => .node q (fun r =>
      sim (next (answer (update r p q) q r.2)) (update r p q) ((q, r.2) :: S))

end TarskiQuasiFPT.UpperBound.CLY

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound.CLY

variable {n k : ℕ}

theorem Sym.dom_refl (a : Sym) : a.Dom a := fun _ _ _ h => h

theorem Sym.dom_trans {a b c : Sym} (h1 : a.Dom b) (h2 : b.Dom c) : a.Dom c :=
  fun d hd1 hd2 h => h2 d hd1 hd2 (h1 d hd1 hd2 h)

theorem Sym.eq_of_dom_exact {a b : Sym} (h : a.Dom b) (hb : b.IsExact) : a = b := by
  have hm := h (-1) (by norm_num) (by norm_num)
  have h0 := h 0 (by norm_num) (by norm_num)
  have hp := h 1 (by norm_num) (by norm_num)
  rcases hb with rfl | rfl | rfl <;> cases a <;> simp [Sym.Holds] at hm h0 hp ⊢

theorem dominates_refl (p : PI n k) : Dominates p p := fun x i => Sym.dom_refl _

theorem dominates_trans {p p' p'' : PI n k} (h1 : Dominates p p') (h2 : Dominates p' p'') :
    Dominates p p'' := fun x i => Sym.dom_trans (h1 x i) (h2 x i)

theorem A1_up_mono {p : PI n k} (hp : IsMonotonePI p) {x y : Point n k} {i : Fin k}
    (h : (p x i).IsUp) (hxy : x ≤ y) (hi : y i = x i) : (p y i).IsUp := by
  obtain ⟨h1, -, h3, -, h5, -, -⟩ := hp
  rcases h with h | h | h
  · exact Or.inl (h1 x i h y hxy hi).1
  · exact (h3 x i h).2 y hxy hi
  · rcases h5 x i h y hxy hi with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

theorem A1_down_mono {p : PI n k} (hp : IsMonotonePI p) {x y : Point n k} {i : Fin k}
    (h : (p x i).IsDown) (hxy : y ≤ x) (hi : y i = x i) : (p y i).IsDown := by
  obtain ⟨-, h2, h3, h4, -, -, -⟩ := hp
  rcases h with h | h | h
  · exact Or.inl (h2 x i h y hxy hi).1
  · exact (h3 x i h).1 y hxy hi
  · rcases h4 x i h y hxy hi with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

theorem A1_isPost_sup {p : PI n k} (hp : IsMonotonePI p) {s : Slice n k} {a b : Point n k}
    (ha : IsPost p s a) (hb : IsPost p s b) : IsPost p s (a ⊔ b) := by
  refine ⟨fun i c hc => ?_, fun i hi => ?_⟩
  · simp [Pi.sup_apply, ha.1 i c hc, hb.1 i c hc]
  · rcases le_total (a i) (b i) with h | h
    · exact A1_up_mono hp (hb.2 i hi) le_sup_right (by simp [Pi.sup_apply, h])
    · exact A1_up_mono hp (ha.2 i hi) le_sup_left (by simp [Pi.sup_apply, h])

theorem A1_isPre_inf {p : PI n k} (hp : IsMonotonePI p) {s : Slice n k} {a b : Point n k}
    (ha : IsPre p s a) (hb : IsPre p s b) : IsPre p s (a ⊓ b) := by
  refine ⟨fun i c hc => ?_, fun i hi => ?_⟩
  · simp [Pi.inf_apply, ha.1 i c hc, hb.1 i c hc]
  · rcases le_total (a i) (b i) with h | h
    · exact A1_down_mono hp (ha.2 i hi) inf_le_left (by simp [Pi.inf_apply, h])
    · exact A1_down_mono hp (hb.2 i hi) inf_le_right (by simp [Pi.inf_apply, h])

def A1_lo [NeZero n] (s : Slice n k) : Point n k := fun i => (s i).getD 0

def A1_hi [NeZero n] (s : Slice n k) : Point n k := fun i => (s i).getD (Fin.last' n)
  where Fin.last' (n : ℕ) [NeZero n] : Fin n := ⟨n - 1, by have := NeZero.pos n; omega⟩

theorem A1_lo_post [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (s : Slice n k) :
    IsPost p s (A1_lo s) := by
  refine ⟨fun i c hc => by simp [A1_lo, hc], fun i hi => ?_⟩
  exact hp.2.2.2.2.2.1 _ i (by simp [A1_lo, hi])

theorem A1_hi_pre [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (s : Slice n k) :
    IsPre p s (A1_hi s) := by
  refine ⟨fun i c hc => by simp [A1_hi, hc], fun i hi => ?_⟩
  refine hp.2.2.2.2.2.2 _ i ?_
  simp [A1_hi, hi, A1_hi.Fin.last']
  have := NeZero.pos n; omega

theorem isPost_JsP [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (s : Slice n k) :
    IsPost p s (JsP p s) := by
  classical
  unfold JsP
  have hsc : SupClosed {x | IsPost p s x} := fun a ha b hb => A1_isPost_sup hp ha hb
  refine hsc.finsetSup_mem ⟨A1_lo s, by simp [A1_lo_post hp s]⟩ ?_
  intro x hx
  simpa using hx

theorem isPre_MsP [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (s : Slice n k) :
    IsPre p s (MsP p s) := by
  classical
  unfold MsP
  have hsc : InfClosed {x | IsPre p s x} := fun a ha b hb => A1_isPre_inf hp ha hb
  refine hsc.finsetInf_mem ⟨A1_hi s, by simp [A1_hi_pre hp s]⟩ ?_
  intro x hx
  simpa using hx

theorem le_JsP [NeZero n] {p : PI n k} {s : Slice n k} {x : Point n k} (h : IsPost p s x) :
    x ≤ JsP p s := by
  classical
  unfold JsP
  exact Finset.le_sup (f := id) (by simp [h])

theorem MsP_le [NeZero n] {p : PI n k} {s : Slice n k} {x : Point n k} (h : IsPre p s x) :
    MsP p s ≤ x := by
  classical
  unfold MsP
  exact Finset.inf_le (f := id) (by simp [h])

def A1_succ (y : Point n k) (i : Fin k) (h : (y i : ℕ) + 1 < n) : Point n k :=
  Function.update y i ⟨(y i : ℕ) + 1, h⟩

theorem A1_succ_isSucc (y : Point n k) (i : Fin k) (h : (y i : ℕ) + 1 < n) :
    IsSucc i y (A1_succ y i h) := by
  refine ⟨by simp [A1_succ], fun j hj => by simp [A1_succ, hj]⟩

theorem A1_le_succ (y : Point n k) (i : Fin k) (h : (y i : ℕ) + 1 < n) : y ≤ A1_succ y i h := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [A1_succ, Fin.le_def]
  · simp [A1_succ, hj]

def A1_pred (y : Point n k) (i : Fin k) (h : 0 < (y i : ℕ)) : Point n k :=
  Function.update y i ⟨(y i : ℕ) - 1, by have := (y i).isLt; omega⟩

theorem A1_pred_isSucc (y : Point n k) (i : Fin k) (h : 0 < (y i : ℕ)) :
    IsSucc i (A1_pred y i h) y := by
  refine ⟨by simp [A1_pred]; omega, fun j hj => by simp [A1_pred, hj]⟩

theorem A1_pred_le (y : Point n k) (i : Fin k) (h : 0 < (y i : ℕ)) : A1_pred y i h ≤ y := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [A1_pred, Fin.le_def]
  · simp [A1_pred, hj]

theorem JsP_sym [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (s : Slice n k) (i : Fin k)
    (hi : s i = none) : p (JsP p s) i = .zero ∨ p (JsP p s) i = .ge := by
  have hJ := isPost_JsP hp s
  rcases hJ.2 i hi with h | h | h
  · exfalso
    set J := JsP p s
    have hlt : (J i : ℕ) + 1 < n := by
      by_contra hc
      have h7 := hp.2.2.2.2.2.2 J i (by have := (J i).isLt; omega)
      rw [h] at h7; rcases h7 with h7 | h7 | h7 <;> cases h7
    set J' := A1_succ J i hlt
    have hpost : IsPost p s J' := by
      refine ⟨fun j c hc => ?_, fun j hj => ?_⟩
      · have hji : j ≠ i := by intro e; subst e; rw [hi] at hc; cases hc
        simp [J', A1_succ, hji, hJ.1 j c hc]
      · by_cases hji : j = i
        · subst hji
          exact (hp.1 J j h J le_rfl rfl).2 J' (A1_succ_isSucc J j hlt)
        · exact A1_up_mono hp (hJ.2 j hj) (A1_le_succ J i hlt) (by simp [J', A1_succ, hji])
    have := le_JsP hpost i
    simp [J', A1_succ, Fin.le_def] at this
    exact lt_irrefl _ this
  · exact Or.inl h
  · exact Or.inr h

theorem MsP_sym [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (s : Slice n k) (i : Fin k)
    (hi : s i = none) : p (MsP p s) i = .zero ∨ p (MsP p s) i = .le := by
  have hM := isPre_MsP hp s
  rcases hM.2 i hi with h | h | h
  · exfalso
    set M := MsP p s
    have hlt : 0 < (M i : ℕ) := by
      by_contra hc
      have h6 := hp.2.2.2.2.2.1 M i (by omega)
      rw [h] at h6; rcases h6 with h6 | h6 | h6 <;> cases h6
    set M' := A1_pred M i hlt
    have hpre : IsPre p s M' := by
      refine ⟨fun j c hc => ?_, fun j hj => ?_⟩
      · have hji : j ≠ i := by intro e; subst e; rw [hi] at hc; cases hc
        simp [M', A1_pred, hji, hM.1 j c hc]
      · by_cases hji : j = i
        · subst hji
          exact (hp.2.1 M j h M le_rfl rfl).2 M' (A1_pred_isSucc M j hlt)
        · exact A1_down_mono hp (hM.2 j hj) (A1_pred_le M i hlt) (by simp [M', A1_pred, hji])
    have := MsP_le hpre i
    simp [M', A1_pred, Fin.le_def] at this
    have hMM : (M i : ℕ) = (MsP p s i : ℕ) := rfl
    omega
  · exact Or.inl h
  · exact Or.inr h

theorem A1_claim18b [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p)
    {s : Slice n k} {x : Point n k} (hx : InSlice s x) (hnot : ¬ JsP p s ≤ x) :
    ∃ i, s i = none ∧ p x i = .pos := by
  classical
  set J := JsP p s
  have hJ : IsPost p s J := isPost_JsP hp s
  let s' : Slice n k := fun i => if s i = none then (if J i ≤ x i then some (x i) else none)
    else s i
  have hs'free : ∀ i, s' i = none → s i = none ∧ x i < J i := by
    intro i hi
    by_cases h : s i = none
    · by_cases h2 : J i ≤ x i
      · simp [s', h, h2] at hi
      · exact ⟨h, lt_of_not_ge h2⟩
    · simp [s', h] at hi
  set z := x ⊔ J
  have hxs' : InSlice s' x := by
    intro i c hc
    by_cases h : s i = none
    · by_cases h2 : J i ≤ x i
      · simp [s', h, h2] at hc; exact hc
      · simp [s', h, h2] at hc
    · simp only [s', h, if_false] at hc; exact hx i c hc
  have hzpost : IsPost p s' z := by
    refine ⟨fun i c hc => ?_, fun i hi => ?_⟩
    · by_cases h : s i = none
      · by_cases h2 : J i ≤ x i
        · simp [s', h, h2] at hc; subst hc; simp [z, Pi.sup_apply, h2]
        · simp [s', h, h2] at hc
      · simp only [s', h, if_false] at hc
        simp [z, Pi.sup_apply, hx i c hc, hJ.1 i c hc]
    · obtain ⟨h1, h2⟩ := hs'free i hi
      exact A1_up_mono hp (hJ.2 i h1) le_sup_right (by simp [z, Pi.sup_apply, le_of_lt h2])
  have hz := le_JsP hzpost
  obtain ⟨i0, hi0⟩ : ∃ i, ¬ J i ≤ x i := by
    by_contra hc; push Not at hc; exact hnot hc
  have hi0free : s i0 = none := by
    by_contra hc
    obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.1 hc
    exact hi0 (by rw [hx i0 c hc', hJ.1 i0 c hc'])
  have hs'i0 : s' i0 = none := by simp [s', hi0free, hi0]
  have hlt : x < JsP p s' := by
    rw [lt_iff_le_not_ge]
    refine ⟨le_trans le_sup_left hz, fun hc => ?_⟩
    have h1 := hc i0
    have h2 := hz i0
    simp [z, Pi.sup_apply] at h2
    exact hi0 (le_trans h2.2 h1)
  obtain ⟨i, hi1, -, hi3⟩ := ((hs s').1 x hxs' hlt).2
  exact ⟨i, (hs'free i hi1).1, hi3⟩

theorem A1_claim18a [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p)
    {s : Slice n k} {x : Point n k} (hx : InSlice s x) (hnot : ¬ x ≤ MsP p s) :
    ∃ i, s i = none ∧ p x i = .neg := by
  classical
  set M := MsP p s
  have hM : IsPre p s M := isPre_MsP hp s
  let s' : Slice n k := fun i => if s i = none then (if x i ≤ M i then some (x i) else none)
    else s i
  have hs'free : ∀ i, s' i = none → s i = none ∧ M i < x i := by
    intro i hi
    by_cases h : s i = none
    · by_cases h2 : x i ≤ M i
      · simp [s', h, h2] at hi
      · exact ⟨h, lt_of_not_ge h2⟩
    · simp [s', h] at hi
  set z := x ⊓ M
  have hxs' : InSlice s' x := by
    intro i c hc
    by_cases h : s i = none
    · by_cases h2 : x i ≤ M i
      · simp [s', h, h2] at hc; exact hc
      · simp [s', h, h2] at hc
    · simp only [s', h, if_false] at hc; exact hx i c hc
  have hzpre : IsPre p s' z := by
    refine ⟨fun i c hc => ?_, fun i hi => ?_⟩
    · by_cases h : s i = none
      · by_cases h2 : x i ≤ M i
        · simp [s', h, h2] at hc; subst hc; simp [z, Pi.inf_apply, h2]
        · simp [s', h, h2] at hc
      · simp only [s', h, if_false] at hc
        simp [z, Pi.inf_apply, hx i c hc, hM.1 i c hc]
    · obtain ⟨h1, h2⟩ := hs'free i hi
      exact A1_down_mono hp (hM.2 i h1) inf_le_right (by simp [z, Pi.inf_apply, le_of_lt h2])
  have hz := MsP_le hzpre
  obtain ⟨i0, hi0⟩ : ∃ i, ¬ x i ≤ M i := by
    by_contra hc; push Not at hc; exact hnot hc
  have hi0free : s i0 = none := by
    by_contra hc
    obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.1 hc
    exact hi0 (by rw [hx i0 c hc', hM.1 i0 c hc'])
  have hlt : MsP p s' < x := by
    rw [lt_iff_le_not_ge]
    refine ⟨le_trans hz inf_le_left, fun hc => ?_⟩
    have h1 := hc i0
    have h2 := hz i0
    simp [z, Pi.inf_apply] at h2
    exact hi0 (le_trans h1 h2.2)
  obtain ⟨i, hi1, -, hi3⟩ := ((hs s').2 x hxs' hlt).2
  exact ⟨i, (hs'free i hi1).1, hi3⟩

theorem JsP_le_MsP [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p)
    (s : Slice n k) : JsP p s ≤ MsP p s := by
  by_contra hc
  have hM := isPre_MsP hp s
  obtain ⟨i, hi, hpos⟩ := A1_claim18b hp hs hM.1 hc
  have := hM.2 i hi
  rw [hpos] at this
  rcases this with h | h | h <;> cases h

theorem A1_sign_cases (d : ℤ) :
    (d < 0 ∧ d.sign = -1) ∨ (d = 0 ∧ d.sign = 0) ∨ (0 < d ∧ d.sign = 1) := by
  rcases lt_trichotomy d 0 with h | h | h
  · exact Or.inl ⟨h, Int.sign_eq_neg_one_of_neg h⟩
  · exact Or.inr (Or.inl ⟨h, by simp [h]⟩)
  · exact Or.inr (Or.inr ⟨h, Int.sign_eq_one_of_pos h⟩)

theorem A1_sign_bounds (d : ℤ) : -1 ≤ d.sign ∧ d.sign ≤ 1 := by
  rcases A1_sign_cases d with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> omega

theorem A1_sign_mono {a b : ℤ} (h : a ≤ b) : a.sign ≤ b.sign := by
  rcases A1_sign_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
  rcases A1_sign_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> rw [ha', hb'] <;> omega

theorem A1_p0_up {x : Point n k} {i : Fin k} (h : ((p0 : PI n k) x i).IsUp) : (x i : ℕ) = 0 := by
  simp only [p0] at h
  split_ifs at h with h1 h2 h2 <;> simp_all [Sym.IsUp]

theorem A1_p0_down {x : Point n k} {i : Fin k} (h : ((p0 : PI n k) x i).IsDown) :
    (x i : ℕ) + 1 = n := by
  simp only [p0] at h
  split_ifs at h with h1 h2 h2 <;> simp_all [Sym.IsDown]

theorem p0_monotone [NeZero n] : IsMonotonePI (p0 : PI n k) := by
  have hc : ∀ (x y : Point n k) (i : Fin k), y i = x i → (p0 : PI n k) y i = p0 x i :=
    fun x y i h => by simp only [p0, h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i h; exfalso; simp only [p0] at h; split_ifs at h
  · intro x i h; exfalso; simp only [p0] at h; split_ifs at h
  · intro x i h
    refine ⟨fun y _ hy => ?_, fun y _ hy => ?_⟩ <;> rw [hc x y i hy, h] <;>
      simp [Sym.IsDown, Sym.IsUp]
  · intro x i h y _ hy; rw [hc x y i hy, h]; simp
  · intro x i h y _ hy; rw [hc x y i hy, h]; simp
  · intro x i h; simp only [p0]; split_ifs <;> simp_all [Sym.IsUp]
  · intro x i h; simp only [p0]; split_ifs <;> simp_all [Sym.IsDown]

theorem p0_safe [NeZero n] : IsSafePI (p0 : PI n k) := by
  intro s
  have hp := (p0_monotone : IsMonotonePI (p0 : PI n k))
  constructor
  · intro x hx hlt
    exfalso
    apply not_le_of_gt hlt
    intro i
    have hJ := isPost_JsP hp s
    cases hsi : s i with
    | none => have := A1_p0_up (hJ.2 i hsi); rw [Fin.le_def, this]; exact Nat.zero_le _
    | some c => simp [hJ.1 i c hsi, hx i c hsi]
  · intro x hx hlt
    exfalso
    apply not_le_of_gt hlt
    intro i
    have hM := isPre_MsP hp s
    cases hsi : s i with
    | none =>
      have := A1_p0_down (hM.2 i hsi); rw [Fin.le_def]; have := (x i).isLt; omega
    | some c => simp [hM.1 i c hsi, hx i c hsi]

theorem p0_respects (f : Point n k → Point n k × Label) : Respects (p0 : PI n k) f := by
  intro x _ i
  simp only [p0, sgnAt, sgnOf]
  have h1 := ((f x).1 i).isLt
  have h2 := (x i).isLt
  rcases A1_sign_cases (((f x).1 i : ℤ) - (x i : ℤ)) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rw [hb] <;> split_ifs <;> simp only [Sym.Holds] <;> omega

theorem A1_mid {x y : Point n k} {i : Fin k} (hxy : x ≤ y) (h : (y i : ℕ) = x i + 1) :
    ∃ z : Point n k, x ≤ z ∧ z i = x i ∧ IsSucc i z y := by
  refine ⟨Function.update y i (x i), fun j => ?_, by simp, ⟨by simp [h], fun j hj => by simp [hj]⟩⟩
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, hxy j]

theorem A1_stepPt_mono [NeZero n] {x y : Point n k} {dx dy : Fin k → ℤ}
    (h : ∀ i, (x i : ℤ) + dx i ≤ (y i : ℤ) + dy i) : stepPt x dx ≤ stepPt y dy := by
  intro i
  rw [Fin.le_def]
  exact min_le_min_left _ (Int.toNat_le_toNat (h i))

theorem A1_mono_crit [NeZero n] (τ : Point n k → Fin k → ℤ)
    (hb : ∀ x i, -1 ≤ τ x i ∧ τ x i ≤ 1)
    (hsame : ∀ x y i, x ≤ y → y i = x i → τ x i ≤ τ y i)
    (hsucc : ∀ x y i, x ≤ y → (y i : ℕ) = x i + 1 → τ x i = 1 → τ y i = -1 → False) :
    Monotone (fun x => stepPt x (τ x)) := by
  intro x y hxy
  apply A1_stepPt_mono
  intro i
  have hle : (x i : ℕ) ≤ y i := Fin.le_def.1 (hxy i)
  have hbx := hb x i
  have hby := hb y i
  rcases Nat.lt_or_ge ((x i : ℕ) + 1) (y i) with h | h
  · omega
  · rcases Nat.lt_or_ge (x i : ℕ) (y i) with h' | h'
    · have hy : (y i : ℕ) = x i + 1 := by omega
      by_contra hc
      exact hsucc x y i hxy hy (by omega) (by omega)
    · have hy : y i = x i := Fin.ext (by omega)
      have := hsame x y i hxy hy
      have hy' : (y i : ℕ) = x i := by omega
      omega

def A1_rs : Sym → ℤ → ℤ
  | .neg, _ => -1
  | .zero, _ => 0
  | .pos, _ => 1
  | .ge, σ => max σ 0
  | .le, σ => min σ 0
  | .none, σ => σ

theorem A1_restrictSign_eq (p : PI n k) (f : Point n k → Point n k × Label) (x : Point n k)
    (i : Fin k) : restrictSign p f x i = A1_rs (p x i) (sgnAt f x i) := by
  unfold restrictSign restrictSignR sgnAt
  cases p x i <;> rfl

theorem A1_rs_bounds (a : Sym) {σ : ℤ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1) :
    -1 ≤ A1_rs a σ ∧ A1_rs a σ ≤ 1 := by
  refine ⟨?_, ?_⟩ <;> cases a <;> simp only [A1_rs] <;> omega

theorem A1_rs_mono {a b : Sym} {σ τ : ℤ} (hσ : -1 ≤ σ ∧ σ ≤ 1) (hτ : -1 ≤ τ ∧ τ ≤ 1)
    (hστ : σ ≤ τ) (h1 : a = .pos → b = .pos) (h2 : b = .neg → a = .neg)
    (h3 : a.IsUp → b.IsUp) (h4 : b.IsDown → a.IsDown) : A1_rs a σ ≤ A1_rs b τ := by
  cases a <;> cases b <;> simp_all [A1_rs, Sym.IsUp, Sym.IsDown] <;> omega

theorem A1_rs_up {a : Sym} {σ : ℤ} (h : a.IsUp) (h1 : -1 ≤ σ) : 0 ≤ A1_rs a σ := by
  rcases h with rfl | rfl | rfl <;> simp only [A1_rs] <;> omega

theorem A1_rs_down {a : Sym} {σ : ℤ} (h : a.IsDown) (h1 : σ ≤ 1) : A1_rs a σ ≤ 0 := by
  rcases h with rfl | rfl | rfl <;> simp only [A1_rs] <;> omega

theorem A1_rs_one {a : Sym} {σ : ℤ} (h : A1_rs a σ = 1) (h1 : σ ≤ 1) :
    a = .pos ∨ ((a = .ge ∨ a = .none) ∧ σ = 1) := by
  cases a <;> simp only [A1_rs] at h <;> simp <;> omega

theorem A1_rs_negone {a : Sym} {σ : ℤ} (h : A1_rs a σ = -1) (h1 : -1 ≤ σ) :
    a = .neg ∨ ((a = .le ∨ a = .none) ∧ σ = -1) := by
  cases a <;> simp only [A1_rs] at h <;> simp <;> omega

theorem restrict_monotone [NeZero n] {p : PI n k} (hp : IsMonotonePI p)
    (f : Point n k → Point n k × Label) (hf : Monotone f) :
    Monotone (fun x => stepPt x (fun i => restrictSign p f x i)) := by
  have hsb : ∀ x i, -1 ≤ sgnAt f x i ∧ sgnAt f x i ≤ 1 := fun x i => A1_sign_bounds _
  have hfi : ∀ x y : Point n k, x ≤ y → ∀ i, (((f x).1 i : ℕ) : ℤ) ≤ (((f y).1 i : ℕ) : ℤ) :=
    fun x y hxy i => by
      have := (Prod.le_def.1 (hf hxy)).1 i
      exact_mod_cast Fin.le_def.1 this
  refine A1_mono_crit (fun x i => restrictSign p f x i) (fun x i => ?_)
    (fun x y i hxy hi => ?_) (fun x y i hxy hi h1 h2 => ?_)
  · rw [A1_restrictSign_eq]; exact A1_rs_bounds _ (hsb x i).1 (hsb x i).2
  · simp only [A1_restrictSign_eq]
    refine A1_rs_mono (hsb x i) (hsb y i) ?_ ?_ ?_ ?_ ?_
    · have h := hfi x y hxy i
      simp only [sgnAt, sgnOf, hi]
      exact A1_sign_mono (by omega)
    · intro h; exact (hp.1 x i h y hxy hi).1
    · intro h; exact (hp.2.1 y i h x hxy hi.symm).1
    · intro h; exact A1_up_mono hp h hxy hi
    · intro h; exact A1_down_mono hp h hxy hi.symm
  · simp only [A1_restrictSign_eq] at h1 h2
    obtain ⟨z, hxz, hzi, hsucc⟩ := A1_mid hxy hi
    rcases A1_rs_negone h2 (hsb y i).1 with hn | ⟨-, hs2⟩
    · have hd := (hp.2.1 y i hn y le_rfl rfl).2 z hsucc
      have hdx := A1_down_mono hp hd hxz hzi.symm
      have := A1_rs_down hdx (σ := sgnAt f x i) (hsb x i).2
      omega
    · rcases A1_rs_one h1 (hsb x i).2 with hpos | ⟨-, hs1⟩
      · have hu := (hp.1 x i hpos z hxz hzi).2 y hsucc
        have := A1_rs_up hu (σ := sgnAt f y i) (hsb y i).1
        omega
      · simp only [sgnAt, sgnOf] at hs1 hs2
        have e1 := Int.sign_eq_one_iff_pos.1 hs1
        have e2 := Int.sign_eq_neg_one_iff_neg.1 hs2
        have h := hfi x y hxy i
        omega

def A1_sig : Sym → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1
  | .ge => 1
  | .none => 1
  | .le => 0

theorem A1_sig_mono {a b : Sym} (h2 : b = .neg → a = .neg) (h4 : b.IsDown → a.IsDown) :
    A1_sig a ≤ A1_sig b := by
  cases a <;> cases b <;> simp_all [A1_sig, Sym.IsDown]

theorem A1_sig_negone {a : Sym} (h : A1_sig a = -1) : a = .neg := by
  cases a <;> simp_all [A1_sig]

theorem A1_sig_down {a : Sym} (h : a.IsDown) : A1_sig a ≤ 0 := by
  rcases h with rfl | rfl | rfl <;> simp [A1_sig]

theorem A1_sig_notdown {a : Sym} (h : ¬ a.IsDown) : A1_sig a = 1 := by
  cases a <;> simp_all [A1_sig, Sym.IsDown]

theorem A1_labOf_mono (S : List (Point n k × Label)) : Monotone (labOf S) := by
  intro x y hxy
  unfold labOf
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    obtain ⟨z, hz, hz1, hz2⟩ := h1
    exact h2 ⟨z, hz, le_trans hz1 hxy, hz2⟩
  · exact Label.neg_lt_pos.le
  · exact le_rfl

theorem A1_step_fixed [NeZero n] {x : Point n k} {d : Fin k → ℤ} {i : Fin k}
    (h : stepPt x d i = x i) (h1 : -1 ≤ d i) (h2 : d i ≤ 1) :
    d i = 0 ∨ (d i = 1 ∧ (x i : ℕ) + 1 = n) ∨ (d i = -1 ∧ (x i : ℕ) = 0) := by
  have h' := congrArg Fin.val h
  simp only [stepPt] at h'
  have := (x i).isLt
  omega

theorem A1_step_zero [NeZero n] {x : Point n k} {d : Fin k → ℤ} {i : Fin k} (h : d i = 0) :
    stepPt x d i = x i := by
  apply Fin.ext
  simp only [stepPt, h]
  have := (x i).isLt
  omega

theorem A1_step_val [NeZero n] (x : Point n k) (d : Fin k → ℤ) (i : Fin k)
    (h1 : 0 ≤ ((x i : ℕ) : ℤ) + d i) (h2 : ((x i : ℕ) : ℤ) + d i ≤ (n : ℤ) - 1) :
    (((stepPt x d i : Fin n) : ℕ) : ℤ) = ((x i : ℕ) : ℤ) + d i := by
  simp only [stepPt]
  have e : min (n - 1) (((x i : ℕ) : ℤ) + d i).toNat = (((x i : ℕ) : ℤ) + d i).toNat := by
    omega
  rw [e, Int.toNat_of_nonneg h1]

theorem A1_step_top [NeZero n] {x : Point n k} {d : Fin k → ℤ} {i : Fin k}
    (hx : (x i : ℕ) + 1 = n) (h : d i = 1) : stepPt x d i = x i := by
  apply Fin.ext
  simp only [stepPt, h]
  omega

theorem exists_safe [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p)
    (S : List (Point n k × Label)) (hS : ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 → a.2 ≤ b.2) :
    ∃ g : Point n k → Point n k × Label, IsSafe g ∧
      (∀ x i, (p x i).Holds (((g x).1 i : ℤ) - (x i : ℤ))) ∧ ∀ x, (g x).2 = labOf S x := by
  have hsigb : ∀ a : Sym, -1 ≤ A1_sig a ∧ A1_sig a ≤ 1 := by
    intro a; cases a <;> simp only [A1_sig] <;> omega
  have hstep : Monotone (fun x => stepPt x (fun i => A1_sig (p x i))) := by
    refine A1_mono_crit (fun x i => A1_sig (p x i)) (fun x i => hsigb _)
      (fun x y i hxy hi => ?_) (fun x y i hxy hi h1 h2 => ?_)
    · have h2 : p y i = .neg → p x i = .neg := fun h => (hp.2.1 y i h x hxy hi.symm).1
      have h4 : (p y i).IsDown → (p x i).IsDown := fun h => A1_down_mono hp h hxy hi.symm
      exact A1_sig_mono h2 h4
    · obtain ⟨z, hxz, hzi, hsucc⟩ := A1_mid hxy hi
      have hn : p y i = .neg := A1_sig_negone h2
      have hd := (hp.2.1 y i hn y le_rfl rfl).2 z hsucc
      have hdx := A1_sig_down (A1_down_mono hp hd hxz hzi.symm)
      have h1' : A1_sig (p x i) = 1 := h1
      omega
  refine ⟨fun x => (stepPt x (fun i => A1_sig (p x i)), labOf S x), ⟨?_, ?_⟩, ?_, fun x => rfl⟩
  · intro x y hxy
    exact Prod.mk_le_mk.2 ⟨hstep hxy, A1_labOf_mono S hxy⟩
  · intro s
    refine ⟨MsP p s, ⟨(isPre_MsP hp s).1, fun i hi => ?_⟩, ?_⟩
    · show stepPt (MsP p s) (fun i => A1_sig (p (MsP p s) i)) i = MsP p s i
      apply A1_step_zero
      rcases MsP_sym hp s i hi with h | h <;> simp [h, A1_sig]
    · rintro x ⟨hx, hfix⟩
      have hfx : ∀ i, s i = none → A1_sig (p x i) = 0 ∨ (A1_sig (p x i) = 1 ∧ (x i : ℕ) + 1 = n)
          ∨ (A1_sig (p x i) = -1 ∧ (x i : ℕ) = 0) := fun i hi =>
        A1_step_fixed (d := fun j => A1_sig (p x j)) (hfix i hi) (hsigb _).1 (hsigb _).2
      have hle : x ≤ MsP p s := by
        by_contra hc
        obtain ⟨i, hi, hneg⟩ := A1_claim18a hp hs hx hc
        have h6 := hp.2.2.2.2.2.1 x i
        rw [hneg] at h6
        rcases hfx i hi with h | h | h <;> rw [hneg] at h <;> simp [A1_sig] at h
        simp [h, Sym.IsUp] at h6
      by_contra hne
      have hnotpre : ¬ IsPre p s x := fun hpre => hne (le_antisymm hle (MsP_le hpre))
      obtain ⟨i, hi, hnd⟩ : ∃ i, s i = none ∧ ¬ (p x i).IsDown := by
        by_contra hc; push Not at hc; exact hnotpre ⟨hx, hc⟩
      have h7 := hp.2.2.2.2.2.2 x i
      have h1 := A1_sig_notdown hnd
      rcases hfx i hi with h | h | h
      · omega
      · exact hnd (h7 h.2)
      · omega
  · intro x i
    show (p x i).Holds (((stepPt x (fun i => A1_sig (p x i)) i : ℕ) : ℤ) - (x i : ℤ))
    have h6 := hp.2.2.2.2.2.1 x i
    have h7 := hp.2.2.2.2.2.2 x i
    have hlt := (x i).isLt
    have hn := NeZero.pos n
    cases hpx : p x i with
    | neg =>
      have hx0 : (x i : ℕ) ≠ 0 := fun h => by
        have := h6 h; rw [hpx] at this; simp [Sym.IsUp] at this
      have hd : A1_sig (p x i) = -1 := by simp only [hpx, A1_sig]
      rw [A1_step_val x (fun j => A1_sig (p x j)) i (by rw [hd]; omega) (by rw [hd]; omega), hd]
      simp only [Sym.Holds]; ring
    | zero =>
      have hd : A1_sig (p x i) = 0 := by simp only [hpx, A1_sig]
      rw [A1_step_zero (d := fun j => A1_sig (p x j)) hd]; simp only [Sym.Holds]; ring
    | pos =>
      have hx1 : (x i : ℕ) + 1 ≠ n := fun h => by
        have := h7 h; rw [hpx] at this; simp [Sym.IsDown] at this
      have hd : A1_sig (p x i) = 1 := by simp only [hpx, A1_sig]
      rw [A1_step_val x (fun j => A1_sig (p x j)) i (by rw [hd]; omega) (by rw [hd]; omega), hd]
      simp only [Sym.Holds]; ring
    | le =>
      have hd : A1_sig (p x i) = 0 := by simp only [hpx, A1_sig]
      rw [A1_step_zero (d := fun j => A1_sig (p x j)) hd]; simp only [Sym.Holds]; omega
    | ge =>
      have hd : A1_sig (p x i) = 1 := by simp only [hpx, A1_sig]
      simp only [Sym.Holds]
      by_cases hx1 : (x i : ℕ) + 1 = n
      · rw [A1_step_top (d := fun j => A1_sig (p x j)) hx1 hd]; omega
      · rw [A1_step_val x (fun j => A1_sig (p x j)) i (by rw [hd]; omega) (by rw [hd]; omega), hd]; omega
    | none => trivial

end TarskiQuasiFPT.UpperBound.CLY

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound.CLY

variable {n k : ℕ}

theorem A2_s_capUp (a b : Sym) : a.IsUp → (Sym.capPlus a b).IsUp := by
  cases a <;> cases b <;> decide

theorem A2_s_capDown (a b : Sym) : (b = .pos → ¬ a.IsDown) → a.IsDown →
    (Sym.capPlus a b).IsDown := by
  cases a <;> cases b <;> decide

theorem A2_s_capUpT (a b : Sym) : (b = .pos ∨ b = .ge) → (b = .ge → a ≠ .neg) →
    (Sym.capPlus a b).IsUp := by
  cases a <;> cases b <;> decide

theorem A2_s_pos_iff (a b : Sym) : Sym.capPlus a b = .pos ↔ (b = .pos ∨ a = .pos) := by
  cases a <;> cases b <;> decide

theorem A2_s_neg_iff (a b : Sym) : Sym.capPlus a b = .neg ↔ (a = .neg ∧ b ≠ .pos) := by
  cases a <;> cases b <;> decide

theorem A2_s_zero_imp (a b : Sym) : Sym.capPlus a b = .zero →
    a.IsDown ∧ (b ≠ .ge → a = .zero) := by
  cases a <;> cases b <;> decide

theorem A2_s_le_imp (a b : Sym) : Sym.capPlus a b = .le → a = .le ∧ b ≠ .pos ∧ b ≠ .ge := by
  cases a <;> cases b <;> decide

theorem A2_s_ge_imp (a b : Sym) : Sym.capPlus a b = .ge →
    (b = .ge ∧ ¬ a.IsDown) ∨ (b ≠ .pos ∧ b ≠ .ge ∧ a = .ge) := by
  cases a <;> cases b <;> decide

theorem A2_s_posge_of (a b : Sym) : ¬ a.IsDown → (b = .pos ∨ b = .ge) →
    (Sym.capPlus a b = .pos ∨ Sym.capPlus a b = .ge) := by
  cases a <;> cases b <;> decide

theorem A2_s_posge_of2 (a b : Sym) : (a = .pos ∨ a = .ge) →
    (Sym.capPlus a b = .pos ∨ Sym.capPlus a b = .ge) := by
  cases a <;> cases b <;> decide

theorem A2_s_isDown_iff (a b : Sym) : (b = .pos → ¬ a.IsDown) →
    ((Sym.capPlus a b).IsDown ↔ a.IsDown) := by
  cases a <;> cases b <;> decide

theorem A2_s_exact (a b : Sym) : a.IsDown → (a ≠ .neg → b = .pos ∨ b = .ge) →
    (Sym.capPlus a b).IsExact := by
  cases a <;> cases b <;> decide

theorem A2_notDown_iff (a : Sym) : (a = .pos ∨ a = .ge ∨ a = .none) ↔ ¬ a.IsDown := by
  cases a <;> decide

theorem A2_zl_iff (a : Sym) : (a = .zero ∨ a = .le) ↔ (a.IsDown ∧ a ≠ .neg) := by
  cases a <;> decide

theorem A2_s_dom (a b : Sym) (h : b = .pos → ¬ a.IsDown) : (Sym.capPlus a b).Dom a := by
  intro d h1 h2 h3
  cases a <;> cases b <;> simp_all [Sym.capPlus, Sym.capGe, Sym.Holds, Sym.IsDown]

theorem A2_up_prop {P : PI n k} (hP : IsMonotonePI P) {x y : Point n k} {i : Fin k}
    (hxy : x ≤ y) (hi : y i = x i) (h : (P x i).IsUp) : (P y i).IsUp := by
  obtain ⟨h1, -, h3, -, h5, -, -⟩ := hP
  rcases h with h | h | h
  · exact Or.inl (h1 x i h y hxy hi).1
  · exact (h3 x i h).2 y hxy hi
  · rcases h5 x i h y hxy hi with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

theorem A2_down_prop {P : PI n k} (hP : IsMonotonePI P) {x y : Point n k} {i : Fin k}
    (hxy : y ≤ x) (hi : y i = x i) (h : (P x i).IsDown) : (P y i).IsDown := by
  obtain ⟨-, h2, h3, h4, -, -, -⟩ := hP
  rcases h with h | h | h
  · exact Or.inl (h2 x i h y hxy hi).1
  · exact (h3 x i h).1 y hxy hi
  · rcases h4 x i h y hxy hi with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

theorem A2_notDown_prop {P : PI n k} (hP : IsMonotonePI P) {x y : Point n k} {i : Fin k}
    (hxy : x ≤ y) (hi : y i = x i) (h : ¬ (P x i).IsDown) : ¬ (P y i).IsDown :=
  fun h' => h (A2_down_prop hP hxy hi.symm h')

theorem A2_neg_down {P : PI n k} (hP : IsMonotonePI P) {x y : Point n k} {i : Fin k}
    (h : P y i = .neg) (hxy : x ≤ y) (hi : y i = x i) : P x i = .neg :=
  (hP.2.1 y i h x hxy hi.symm).1

theorem A2_neg_succ {P : PI n k} (hP : IsMonotonePI P) {w z : Point n k} {i : Fin k}
    (h : P z i = .neg) (hs : IsSucc i w z) : (P w i).IsDown :=
  (hP.2.1 z i h z le_rfl rfl).2 w hs

def A2_Weak (P T : PI n k) : Prop :=
  (∀ z i, T z i = .pos ∨ T z i = .ge ∨ T z i = .none) ∧
  (∀ x i, T x i = .pos → ∀ y, x ≤ y → y i = x i →
      T y i = .pos ∧ ∀ y', IsSucc i y y' → (T y' i = .pos ∨ T y' i = .ge)) ∧
  (∀ x i, T x i = .ge → ∀ y, x ≤ y → y i = x i → T y i = .pos ∨ T y i = .ge) ∧
  (∀ z i, T z i = .pos → ¬ (P z i).IsDown) ∧
  (∀ z i, T z i = .ge → P z i ≠ .neg)

theorem A2_cap_monotone {P T : PI n k} (hP : IsMonotonePI P) (hW : A2_Weak P T) :
    IsMonotonePI (fun z i => Sym.capPlus (P z i) (T z i)) := by
  obtain ⟨hW0, hW1, hW5, hD1, hD2⟩ := hW
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hP
  have hUp : ∀ z i, (P z i).IsUp → (Sym.capPlus (P z i) (T z i)).IsUp :=
    fun z i h => A2_s_capUp _ _ h
  have hDown : ∀ z i, (P z i).IsDown → (Sym.capPlus (P z i) (T z i)).IsDown :=
    fun z i h => A2_s_capDown _ _ (hD1 z i) h
  have hUpT : ∀ z i, (T z i = .pos ∨ T z i = .ge) → (Sym.capPlus (P z i) (T z i)).IsUp :=
    fun z i h => A2_s_capUpT _ _ h (fun hg => hD2 z i hg)
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x i hx => hUp x i (h6 x i hx),
    fun x i hx => hDown x i (h7 x i hx)⟩
  · intro x i hx y hxy hyi
    rcases (A2_s_pos_iff _ _).mp hx with hT | hPx
    · obtain ⟨hTy, hTy'⟩ := hW1 x i hT y hxy hyi
      exact ⟨(A2_s_pos_iff _ _).mpr (Or.inl hTy), fun y' hy' => hUpT y' i (hTy' y' hy')⟩
    · obtain ⟨hPy, hPy'⟩ := h1 x i hPx y hxy hyi
      exact ⟨(A2_s_pos_iff _ _).mpr (Or.inr hPy), fun y' hy' => hUp y' i (hPy' y' hy')⟩
  · intro x i hx y hyx hyi
    obtain ⟨hPx, -⟩ := (A2_s_neg_iff _ _).mp hx
    obtain ⟨hPy, hPy'⟩ := h2 x i hPx y hyx hyi
    refine ⟨(A2_s_neg_iff _ _).mpr ⟨hPy, fun hT => hD1 y i hT (by rw [hPy]; exact Or.inl rfl)⟩,
      fun y' hy' => hDown y' i (hPy' y' hy')⟩
  · intro x i hx
    obtain ⟨hPd, hge⟩ := A2_s_zero_imp _ _ hx
    refine ⟨fun y hyx hyi => hDown y i (A2_down_prop ⟨h1, h2, h3, h4, h5, h6, h7⟩ hyx hyi hPd),
      fun y hxy hyi => ?_⟩
    by_cases hT : T x i = .ge
    · exact hUpT y i (hW5 x i hT y hxy hyi)
    · exact hUp y i ((h3 x i (hge hT)).2 y hxy hyi)
  · intro x i hx y hyx hyi
    obtain ⟨hPx, hTx1, hTx2⟩ := A2_s_le_imp _ _ hx
    have hTy : T y i = .none := by
      rcases hW0 y i with h | h | h
      · exact absurd (hW1 y i h x hyx hyi.symm).1 hTx1
      · rcases hW5 y i h x hyx hyi.symm with h' | h'
        · exact absurd h' hTx1
        · exact absurd h' hTx2
      · exact h
    have hPy := h4 x i hPx y hyx hyi
    show Sym.capPlus (P y i) (T y i) = .neg ∨ Sym.capPlus (P y i) (T y i) = .le
    rw [hTy]
    exact hPy
  · intro x i hx y hxy hyi
    rcases A2_s_ge_imp _ _ hx with ⟨hT, hPx⟩ | ⟨-, -, hPx⟩
    · have hPy : ¬ (P y i).IsDown :=
        A2_notDown_prop ⟨h1, h2, h3, h4, h5, h6, h7⟩ hxy hyi hPx
      exact A2_s_posge_of _ _ hPy (hW5 x i hT y hxy hyi)
    · exact A2_s_posge_of2 _ _ (h5 x i hPx y hxy hyi)

theorem A2_cap_dom {P T : PI n k} (hW : A2_Weak P T) :
    Dominates (fun z i => Sym.capPlus (P z i) (T z i)) P :=
  fun z i => A2_s_dom _ _ (hW.2.2.2.1 z i)

open Classical in

noncomputable def A2_T1 (q : Point n k) (ℓ : Fin k) (z : Point n k) (i : Fin k) : Sym :=
  if i = ℓ ∧ q ≤ z ∧ z ℓ = q ℓ then .pos
  else if i = ℓ ∧ ∃ x, q ≤ x ∧ x ℓ = q ℓ ∧ IsSucc ℓ x z then .ge else .none

theorem A2_stage1_apply (p : PI n k) (q : Point n k) (ℓ : Fin k) (z : Point n k) (i : Fin k) :
    plusStage1 p q ℓ z i = Sym.capPlus (p z i) (A2_T1 q ℓ z i) := by
  unfold plusStage1 A2_T1
  split_ifs <;> rfl

theorem A2_stage1_eq (p : PI n k) (q : Point n k) (ℓ : Fin k) :
    plusStage1 p q ℓ = fun z i => Sym.capPlus (p z i) (A2_T1 q ℓ z i) := by
  funext z i; exact A2_stage1_apply p q ℓ z i

theorem A2_T1_vals (q : Point n k) (ℓ : Fin k) (z : Point n k) (i : Fin k) :
    A2_T1 q ℓ z i = .pos ∨ A2_T1 q ℓ z i = .ge ∨ A2_T1 q ℓ z i = .none := by
  unfold A2_T1; split_ifs <;> simp

theorem A2_T1_pos_imp {q : Point n k} {ℓ : Fin k} {z : Point n k} {i : Fin k}
    (h : A2_T1 q ℓ z i = .pos) : i = ℓ ∧ q ≤ z ∧ z ℓ = q ℓ := by
  unfold A2_T1 at h
  by_contra hc
  rw [if_neg hc] at h
  revert h; split_ifs <;> simp

theorem A2_T1_ge_imp {q : Point n k} {ℓ : Fin k} {z : Point n k} {i : Fin k}
    (h : A2_T1 q ℓ z i = .ge) : i = ℓ ∧ ∃ x, q ≤ x ∧ x ℓ = q ℓ ∧ IsSucc ℓ x z := by
  unfold A2_T1 at h
  by_cases h1 : i = ℓ ∧ q ≤ z ∧ z ℓ = q ℓ
  · rw [if_pos h1] at h; exact absurd h (by decide)
  · rw [if_neg h1] at h
    by_contra hc
    rw [if_neg hc] at h
    exact absurd h (by decide)

theorem A2_T1_pos_of {q : Point n k} {ℓ : Fin k} {z : Point n k} {i : Fin k}
    (h : i = ℓ ∧ q ≤ z ∧ z ℓ = q ℓ) : A2_T1 q ℓ z i = .pos := by
  unfold A2_T1; rw [if_pos h]

theorem A2_T1_up_of {q : Point n k} {ℓ : Fin k} {z : Point n k} {i : Fin k}
    (h : i = ℓ ∧ ∃ x, q ≤ x ∧ x ℓ = q ℓ ∧ IsSucc ℓ x z) :
    A2_T1 q ℓ z i = .pos ∨ A2_T1 q ℓ z i = .ge := by
  unfold A2_T1
  by_cases h1 : i = ℓ ∧ q ≤ z ∧ z ℓ = q ℓ
  · left; rw [if_pos h1]
  · right; rw [if_neg h1, if_pos h]

theorem A2_T1_weak {p : PI n k} (hp : IsMonotonePI p) {q : Point n k} {ℓ : Fin k}
    (hq : p q ℓ = .ge ∨ p q ℓ = .none) : A2_Weak p (A2_T1 q ℓ) := by
  have hq' : ¬ (p q ℓ).IsDown := by rcases hq with h | h <;> rw [h] <;> decide
  refine ⟨A2_T1_vals q ℓ, ?_, ?_, ?_, ?_⟩
  · intro x i hx y hxy hyi
    obtain ⟨hil, hqx, hxl⟩ := A2_T1_pos_imp hx
    subst hil
    have hqy : q ≤ y := le_trans hqx hxy
    have hyl : y i = q i := hyi.trans hxl
    exact ⟨A2_T1_pos_of ⟨rfl, hqy, hyl⟩, fun y' hy' => A2_T1_up_of ⟨rfl, y, hqy, hyl, hy'⟩⟩
  · intro x i hx y hxy hyi
    obtain ⟨hil, w, hqw, hwl, hs⟩ := A2_T1_ge_imp hx
    subst hil
    refine A2_T1_up_of ⟨rfl, Function.update y i (w i), ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, hwl]
      · rw [Function.update_of_ne hj]
        exact le_trans (hqw j) (by rw [← hs.2 j hj]; exact hxy j)
    · rw [Function.update_self, hwl]
    · refine ⟨?_, fun j hj => ?_⟩
      · rw [Function.update_self, hyi]; exact hs.1
      · rw [Function.update_of_ne hj]
  · intro z i hz
    obtain ⟨hil, hqz, hzl⟩ := A2_T1_pos_imp hz
    subst hil
    exact A2_notDown_prop hp hqz hzl hq'
  · intro z i hz hn
    obtain ⟨hil, w, hqw, hwl, hs⟩ := A2_T1_ge_imp hz
    subst hil
    exact A2_notDown_prop hp hqw hwl hq' (A2_neg_succ hp hn hs)

theorem A2_stage1_mono {p : PI n k} (hp : IsMonotonePI p) {q : Point n k} {ℓ : Fin k}
    (hq : p q ℓ = .ge ∨ p q ℓ = .none) : IsMonotonePI (plusStage1 p q ℓ) := by
  rw [A2_stage1_eq]; exact A2_cap_monotone hp (A2_T1_weak hp hq)

theorem A2_stage1_dom {p : PI n k} (hp : IsMonotonePI p) {q : Point n k} {ℓ : Fin k}
    (hq : p q ℓ = .ge ∨ p q ℓ = .none) : Dominates (plusStage1 p q ℓ) p := by
  rw [A2_stage1_eq]; exact A2_cap_dom (A2_T1_weak hp hq)

theorem A2_plusCond_mono {P : PI n k} (hP : IsMonotonePI P) {x x' : Point n k} {i : Fin k}
    (h : plusCond P x i) (hxx : x ≤ x') (hi : x' i = x i) : plusCond P x' i := by
  obtain ⟨y, hxy, hlt, hc⟩ := h
  refine ⟨x' ⊔ y, le_sup_left, ?_, ?_⟩
  · rw [hi]; exact lt_of_lt_of_le hlt ((le_sup_right : y ≤ x' ⊔ y) i)
  · intro j hj
    rcases le_total (y j) (x' j) with h | h
    · rw [Pi.sup_apply]; exact (sup_eq_left.mpr h).symm
    · have e : (x' ⊔ y) j = y j := by rw [Pi.sup_apply]; exact sup_eq_right.mpr h
      have hyj : ¬ (P y j).IsUp := fun hu => hj (A2_up_prop hP le_sup_right e hu)
      have := hc j hyj
      rw [e]
      exact le_antisymm h (by rw [← this]; exact hxx j)

open Classical in
theorem A2_T2_def (P : PI n k) (z : Point n k) (i : Fin k) :
    plusStage2 P z i =
      if plusCond P z i ∧ (P z i = .pos ∨ P z i = .ge ∨ P z i = .none) then .pos
      else if (plusCond P z i ∧ (P z i = .zero ∨ P z i = .le)) ∨
          (∃ x, IsSucc i x z ∧ plusCond P x i ∧ (P x i = .pos ∨ P x i = .ge ∨ P x i = .none))
        then .ge
      else .none := rfl

theorem A2_T2_vals (P : PI n k) (z : Point n k) (i : Fin k) :
    plusStage2 P z i = .pos ∨ plusStage2 P z i = .ge ∨ plusStage2 P z i = .none := by
  rw [A2_T2_def]; split_ifs <;> simp

theorem A2_T2_pos_imp {P : PI n k} {z : Point n k} {i : Fin k} (h : plusStage2 P z i = .pos) :
    plusCond P z i ∧ ¬ (P z i).IsDown := by
  rw [A2_T2_def] at h
  by_cases h1 : plusCond P z i ∧ (P z i = .pos ∨ P z i = .ge ∨ P z i = .none)
  · exact ⟨h1.1, (A2_notDown_iff _).mp h1.2⟩
  · rw [if_neg h1] at h
    revert h; split_ifs <;> simp

theorem A2_T2_ge_imp {P : PI n k} {z : Point n k} {i : Fin k} (h : plusStage2 P z i = .ge) :
    (plusCond P z i ∧ (P z i).IsDown ∧ P z i ≠ .neg) ∨
      (∃ w, IsSucc i w z ∧ plusCond P w i ∧ ¬ (P w i).IsDown) := by
  rw [A2_T2_def] at h
  by_cases h1 : plusCond P z i ∧ (P z i = .pos ∨ P z i = .ge ∨ P z i = .none)
  · rw [if_pos h1] at h; exact absurd h (by decide)
  · rw [if_neg h1] at h
    by_cases h2 : (plusCond P z i ∧ (P z i = .zero ∨ P z i = .le)) ∨
        (∃ x, IsSucc i x z ∧ plusCond P x i ∧ (P x i = .pos ∨ P x i = .ge ∨ P x i = .none))
    · rcases h2 with ⟨hc, hzl⟩ | ⟨w, hs, hc, hw⟩
      · exact Or.inl ⟨hc, (A2_zl_iff _).mp hzl⟩
      · exact Or.inr ⟨w, hs, hc, (A2_notDown_iff _).mp hw⟩
    · rw [if_neg h2] at h; exact absurd h (by decide)

theorem A2_T2_pos_of {P : PI n k} {z : Point n k} {i : Fin k} (hc : plusCond P z i)
    (hd : ¬ (P z i).IsDown) : plusStage2 P z i = .pos := by
  rw [A2_T2_def, if_pos ⟨hc, (A2_notDown_iff _).mpr hd⟩]

theorem A2_T2_up_of_cond {P : PI n k} {z : Point n k} {i : Fin k} (hc : plusCond P z i)
    (hn : P z i ≠ .neg) : plusStage2 P z i = .pos ∨ plusStage2 P z i = .ge := by
  by_cases hd : (P z i).IsDown
  · right
    rw [A2_T2_def, if_neg (fun h => (A2_notDown_iff _).mp h.2 hd),
      if_pos (Or.inl ⟨hc, (A2_zl_iff _).mpr ⟨hd, hn⟩⟩)]
  · left; exact A2_T2_pos_of hc hd

theorem A2_T2_up_of_succ {P : PI n k} {w z : Point n k} {i : Fin k} (hs : IsSucc i w z)
    (hc : plusCond P w i) (hd : ¬ (P w i).IsDown) :
    plusStage2 P z i = .pos ∨ plusStage2 P z i = .ge := by
  rw [A2_T2_def]
  by_cases h1 : plusCond P z i ∧ (P z i = .pos ∨ P z i = .ge ∨ P z i = .none)
  · left; rw [if_pos h1]
  · right; rw [if_neg h1, if_pos (Or.inr ⟨w, hs, hc, (A2_notDown_iff _).mpr hd⟩)]

theorem A2_T2_weak {P : PI n k} (hP : IsMonotonePI P) : A2_Weak P (plusStage2 P) := by
  refine ⟨A2_T2_vals P, ?_, ?_, fun z i h => (A2_T2_pos_imp h).2, ?_⟩
  · intro x i hx y hxy hyi
    obtain ⟨hc, hd⟩ := A2_T2_pos_imp hx
    have hcy := A2_plusCond_mono hP hc hxy hyi
    have hdy := A2_notDown_prop hP hxy hyi hd
    exact ⟨A2_T2_pos_of hcy hdy, fun y' hy' => A2_T2_up_of_succ hy' hcy hdy⟩
  · intro x i hx y hxy hyi
    rcases A2_T2_ge_imp hx with ⟨hc, -, hn⟩ | ⟨w, hs, hc, hd⟩
    · exact A2_T2_up_of_cond (A2_plusCond_mono hP hc hxy hyi)
        (fun h => hn (A2_neg_down hP h hxy hyi))
    · have hww : w ≤ Function.update y i (w i) := by
        intro j
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]
        · rw [Function.update_of_ne hj, ← hs.2 j hj]; exact hxy j
      have hwi : Function.update y i (w i) i = w i := Function.update_self _ _ _
      have hsucc : IsSucc i (Function.update y i (w i)) y :=
        ⟨by rw [hwi, hyi]; exact hs.1, fun j hj => by rw [Function.update_of_ne hj]⟩
      exact A2_T2_up_of_succ hsucc (A2_plusCond_mono hP hc hww hwi)
        (A2_notDown_prop hP hww hwi hd)
  · intro z i h hn
    rcases A2_T2_ge_imp h with ⟨-, -, hn'⟩ | ⟨w, hs, -, hd⟩
    · exact hn' hn
    · exact hd (A2_neg_succ hP hn hs)

noncomputable def A2_R (P : PI n k) : PI n k := fun z i => Sym.capPlus (P z i) (plusStage2 P z i)

theorem A2_genPlus_eq (p : PI n k) (q : Point n k) (ℓ : Fin k) :
    genPlus p q ℓ = A2_R (plusStage1 p q ℓ) := rfl

theorem A2_R_mono {P : PI n k} (hP : IsMonotonePI P) : IsMonotonePI (A2_R P) :=
  A2_cap_monotone hP (A2_T2_weak hP)

theorem genPlus_monotone {p : PI n k} (hp : IsMonotonePI p) {q : Point n k} {ℓ : Fin k}
    (hq : p q ℓ = .ge ∨ p q ℓ = .none) : IsMonotonePI (genPlus p q ℓ) :=
  A2_R_mono (A2_stage1_mono hp hq)

theorem genPlus_dom {p : PI n k} (hp : IsMonotonePI p) {q : Point n k} {ℓ : Fin k}
    (hq : p q ℓ = .ge ∨ p q ℓ = .none) : Dominates (genPlus p q ℓ) p :=
  dominates_trans (A2_cap_dom (A2_T2_weak (A2_stage1_mono hp hq))) (A2_stage1_dom hp hq)

theorem genPlus_at {p : PI n k} (hp : IsMonotonePI p) {q : Point n k} {ℓ : Fin k}
    (hq : p q ℓ = .ge ∨ p q ℓ = .none) : genPlus p q ℓ q ℓ = .pos := by
  have h : plusStage1 p q ℓ q ℓ = .pos := by
    rw [A2_stage1_apply, A2_T1_pos_of ⟨rfl, le_rfl, rfl⟩]; rfl
  show Sym.capPlus (plusStage1 p q ℓ q ℓ) (plusStage2 (plusStage1 p q ℓ) q ℓ) = .pos
  rw [h]; exact (A2_s_pos_iff _ _).mpr (Or.inr rfl)

theorem A2_isDown_iff {p : PI n k} (hp : IsMonotonePI p) {q : Point n k} {ℓ : Fin k}
    (hq : p q ℓ = .ge ∨ p q ℓ = .none) (z : Point n k) (i : Fin k) :
    (genPlus p q ℓ z i).IsDown ↔ (p z i).IsDown := by
  show (Sym.capPlus (plusStage1 p q ℓ z i) (plusStage2 (plusStage1 p q ℓ) z i)).IsDown ↔ _
  rw [A2_s_isDown_iff _ _ ((A2_T2_weak (A2_stage1_mono hp hq)).2.2.2.1 z i),
    A2_stage1_apply]
  exact A2_s_isDown_iff _ _ ((A2_T1_weak hp hq).2.2.2.1 z i)

theorem A2_MsP_eq [NeZero n] {p : PI n k} (hp : IsMonotonePI p) {q : Point n k} {ℓ : Fin k}
    (hq : p q ℓ = .ge ∨ p q ℓ = .none) (s : Slice n k) :
    MsP (genPlus p q ℓ) s = MsP p s := by
  classical
  have h : (Finset.univ.filter fun x => IsPre (genPlus p q ℓ) s x) =
      Finset.univ.filter fun x => IsPre p s x :=
    Finset.filter_congr (fun x _ => by simp only [IsPre, A2_isDown_iff hp hq])
  unfold MsP
  convert congrArg (fun S : Finset (Point n k) => S.inf id) h

theorem A2_T2_witness {P : PI n k} {z : Point n k} {m : Fin k}
    (hT : plusStage2 P z m = .pos ∨ plusStage2 P z m = .ge) :
    ∃ y, z ≤ y ∧ (P y m).IsUp ∧ ∀ j, ¬ (P y j).IsUp → y j = z j := by
  have hcond : plusCond P z m → ∃ y, z ≤ y ∧ (P y m).IsUp ∧ ∀ j, ¬ (P y j).IsUp → y j = z j := by
    rintro ⟨y, hzy, hlt, hc⟩
    refine ⟨y, hzy, ?_, fun j hj => (hc j hj).symm⟩
    by_contra h; exact absurd (hc m h) (ne_of_lt hlt)
  rcases hT with hT | hT
  · exact hcond (A2_T2_pos_imp hT).1
  · rcases A2_T2_ge_imp hT with ⟨hc, -⟩ | ⟨w, hs, ⟨y, hwy, hlt, hc⟩, -⟩
    · exact hcond hc
    · have hup : (P y m).IsUp := by
        by_contra h; exact absurd (hc m h) (ne_of_lt hlt)
      refine ⟨y, ?_, hup, fun j hj => ?_⟩
      · intro j
        by_cases hj : j = m
        · subst hj
          rw [Fin.le_iff_val_le_val]
          have h1 := hs.1
          have h2 := Fin.lt_def.mp hlt
          omega
        · rw [hs.2 j hj]; exact hwy j
      · have hne : j ≠ m := fun h => hj (h ▸ hup)
        exact (hc j hj).symm.trans (hs.2 j hne).symm

theorem A2_good_sup {P : PI n k} (hP : IsMonotonePI P) {c y1 y2 : Point n k}
    (h1 : ∀ j, ¬ (P y1 j).IsUp → y1 j ≤ c j) (h2 : ∀ j, ¬ (P y2 j).IsUp → y2 j ≤ c j) :
    ∀ j, ¬ (P (y1 ⊔ y2) j).IsUp → (y1 ⊔ y2) j ≤ c j := by
  intro j hj
  rcases le_total (y2 j) (y1 j) with h | h
  · have e : (y1 ⊔ y2) j = y1 j := by rw [Pi.sup_apply]; exact sup_eq_left.mpr h
    rw [e]; exact h1 j (fun hu => hj (A2_up_prop hP le_sup_left e hu))
  · have e : (y1 ⊔ y2) j = y2 j := by rw [Pi.sup_apply]; exact sup_eq_right.mpr h
    rw [e]; exact h2 j (fun hu => hj (A2_up_prop hP le_sup_right e hu))

theorem A2_cond_below_J [NeZero n] {P : PI n k} (hP : IsMonotonePI P) {s : Slice n k}
    {x : Point n k} (hx : InSlice s x) (hxJ : x ≤ JsP (A2_R P) s) {i : Fin k}
    (hi : x i < JsP (A2_R P) s i) : plusCond P x i := by
  classical
  set J := JsP (A2_R P) s with hJ
  have hpost : IsPost (A2_R P) s J := isPost_JsP (A2_R_mono hP) s
  have hwit : ∀ m, s m = none →
      ∃ y, J ≤ y ∧ (P y m).IsUp ∧ ∀ j, ¬ (P y j).IsUp → y j = J j := by
    intro m hm
    by_cases hJm : (P J m).IsUp
    · exact ⟨J, le_rfl, hJm, fun j _ => rfl⟩
    · have hRm : (Sym.capPlus (P J m) (plusStage2 P J m)).IsUp := hpost.2 m hm
      apply A2_T2_witness
      rcases A2_T2_vals P J m with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; rw [h] at hRm; exact hJm hRm
  let S : Finset (Point n k) :=
    Finset.univ.filter fun y => J ≤ y ∧ ∀ j, ¬ (P y j).IsUp → y j ≤ J j
  have hJS : J ∈ S := by simp [S]
  have hYS : J ≤ S.sup' ⟨J, hJS⟩ id ∧
      ∀ j, ¬ (P (S.sup' ⟨J, hJS⟩ id) j).IsUp → (S.sup' ⟨J, hJS⟩ id) j ≤ J j := by
    refine Finset.sup'_induction (p := fun y => J ≤ y ∧ ∀ j, ¬ (P y j).IsUp → y j ≤ J j)
      ⟨J, hJS⟩ id ?_ ?_
    · intro a ha b hb
      exact ⟨le_trans ha.1 le_sup_left, A2_good_sup hP ha.2 hb.2⟩
    · intro b hb
      simpa [S] using hb
  set Y := S.sup' ⟨J, hJS⟩ id with hY
  have hYfree : ∀ m, s m = none → (P Y m).IsUp := by
    intro m hm
    by_contra hc
    have hYm : Y m = J m := le_antisymm (hYS.2 m hc) (hYS.1 m)
    obtain ⟨y, hy1, hy2, hy3⟩ := hwit m hm
    have hyS : y ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy1, fun j hj => (hy3 j hj).le⟩
    have hyY : y ≤ Y := Finset.le_sup' id hyS
    have hym : Y m = y m := le_antisymm (hYm ▸ hy1 m) (hyY m)
    exact hc (A2_up_prop hP hyY hym hy2)
  refine ⟨Y, le_trans hxJ hYS.1, lt_of_lt_of_le hi (hYS.1 i), fun j hj => ?_⟩
  have hsj : s j ≠ none := fun h => hj (hYfree j h)
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hsj
  have hxj : x j = a := hx j a ha
  have hJj : J j = a := hpost.1 j a ha
  exact le_antisymm (le_trans hxJ hYS.1 j) (by rw [hxj, ← hJj]; exact hYS.2 j hj)

theorem A2_exact_of_cond {P : PI n k} (hP : IsMonotonePI P) {x : Point n k} {i : Fin k}
    (hc : plusCond P x i) : (A2_R P x i).IsExact := by
  show (Sym.capPlus (P x i) (plusStage2 P x i)).IsExact
  by_cases hd : (P x i).IsDown
  · exact A2_s_exact _ _ hd (fun hn => A2_T2_up_of_cond hc hn)
  · rw [A2_T2_pos_of hc hd]; exact Or.inr (Or.inr rfl)

theorem A2_claim18a [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p)
    {s : Slice n k} {x : Point n k} (hx : InSlice s x) (h : ¬ x ≤ MsP p s) :
    ∃ i, s i = none ∧ p x i = .neg := by
  classical
  set M := MsP p s with hMdef
  have hM : IsPre p s M := isPre_MsP hp s
  let s'' : Slice n k := fun i => if s i = none ∧ M i < x i then none else some (x i ⊓ M i)
  have hfree : ∀ i, s'' i = none → s i = none ∧ M i < x i := by
    intro i hi; by_contra hc; simp [s'', hc] at hi
  have hfix : ∀ i a, s'' i = some a → ¬ (s i = none ∧ M i < x i) ∧ x i ⊓ M i = a := by
    intro i a hi
    by_cases hc : s i = none ∧ M i < x i
    · simp [s'', hc] at hi
    · simp only [s'', if_neg hc, Option.some.injEq] at hi
      exact ⟨hc, hi⟩
  have hxM : ∀ i, ¬ (s i = none ∧ M i < x i) → x i ⊓ M i = x i := by
    intro i hc
    by_cases hsi : s i = none
    · exact inf_eq_left.mpr (not_lt.mp (fun hlt => hc ⟨hsi, hlt⟩))
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hsi
      rw [hx i b hb, hM.1 i b hb, inf_idem]
  have hx'' : InSlice s'' x := by
    intro i a ha
    obtain ⟨hc, he⟩ := hfix i a ha
    rw [← he, hxM i hc]
  have hz'' : IsPre p s'' (x ⊓ M) := by
    refine ⟨fun i a ha => ?_, fun i hi => ?_⟩
    · obtain ⟨-, he⟩ := hfix i a ha
      rw [Pi.inf_apply]; exact he
    · obtain ⟨hsi, hlt⟩ := hfree i hi
      have hzi : (x ⊓ M) i = M i := by rw [Pi.inf_apply]; exact inf_eq_right.mpr hlt.le
      exact A2_down_prop hp inf_le_right hzi (hM.2 i hsi)
  have hM'' : MsP p s'' ≤ x ⊓ M := MsP_le hz''
  obtain ⟨j, hj⟩ : ∃ j, M j < x j := by
    by_contra hc
    push Not at hc
    exact h (fun j => hc j)
  have hlt : MsP p s'' < x := by
    refine lt_of_le_of_ne (le_trans hM'' inf_le_left) ?_
    intro he
    have h1 : MsP p s'' j ≤ M j := le_trans (hM'' j) (by rw [Pi.inf_apply]; exact inf_le_right)
    rw [he] at h1
    exact absurd hj (not_lt.mpr h1)
  obtain ⟨-, i, hi, -, hneg⟩ := (hs s'').2 x hx'' hlt
  exact ⟨i, (hfree i hi).1, hneg⟩

theorem genPlus_safe [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p)
    {q : Point n k} {ℓ : Fin k} (hq : p q ℓ = .ge ∨ p q ℓ = .none) :
    IsSafePI (genPlus p q ℓ) := by
  classical
  have hP := A2_stage1_mono hp hq
  have hdom := genPlus_dom hp hq
  have hexact : ∀ (s : Slice n k) (x : Point n k), InSlice s x → x ≤ JsP (genPlus p q ℓ) s →
      ∀ i, x i < JsP (genPlus p q ℓ) s i → (genPlus p q ℓ x i).IsExact :=
    fun s x hx hxJ i hi => A2_exact_of_cond hP (A2_cond_below_J hP hx hxJ hi)
  intro s
  refine ⟨fun x hx hlt => ⟨fun i _ hi => hexact s x hx hlt.le i hi, ?_⟩, fun x hx hlt => ?_⟩
  ·
    set J := JsP (genPlus p q ℓ) s with hJ
    have hpost : IsPost (genPlus p q ℓ) s J := isPost_JsP (genPlus_monotone hp hq) s
    by_contra hc
    push Not at hc
    let s' : Slice n k := fun i => if s i = none ∧ x i < J i then none else some (x i)
    have hfree : ∀ i, s' i = none → s i = none ∧ x i < J i := by
      intro i hi; by_contra hc'; simp [s', hc'] at hi
    have hfix : ∀ i a, s' i = some a → ¬ (s i = none ∧ x i < J i) ∧ x i = a := by
      intro i a hi
      by_cases hc' : s i = none ∧ x i < J i
      · simp [s', hc'] at hi
      · simp only [s', if_neg hc', Option.some.injEq] at hi
        exact ⟨hc', hi⟩
    have hx' : InSlice s' x := fun i a ha => (hfix i a ha).2
    have hJ' : InSlice s' J := by
      intro i a ha
      obtain ⟨hc', he⟩ := hfix i a ha
      rw [← he]
      by_cases hsi : s i = none
      · exact le_antisymm (not_lt.mp (fun h => hc' ⟨hsi, h⟩)) (hlt.le i)
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hsi
        rw [hx i b hb, hpost.1 i b hb]
    have hJM : J ≤ MsP p s' := by
      by_contra hc2
      obtain ⟨i, hi, hneg⟩ := A2_claim18a hp hs hJ' hc2
      have hup := hpost.2 i (hfree i hi).1
      have he : genPlus p q ℓ J i = .neg :=
        (Sym.eq_of_dom_exact (hdom J i) (by rw [hneg]; exact Or.inl rfl)).trans hneg
      rw [he] at hup
      exact absurd hup (by decide)
    have hxpre : IsPre p s' x := by
      refine ⟨hx', fun i hi => ?_⟩
      obtain ⟨hsi, hxi⟩ := hfree i hi
      have hex := hexact s x hx hlt.le i hxi
      have hnp := hc i hsi hxi
      rw [← A2_isDown_iff hp hq]
      rcases hex with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h hnp
    have hJx : J ≤ x := le_trans hJM (MsP_le hxpre)
    exact absurd (lt_of_lt_of_le hlt hJx) (lt_irrefl x)
  ·
    rw [A2_MsP_eq hp hq] at hlt ⊢
    obtain ⟨h1, i, hi, hlt', hneg⟩ := (hs s).2 x hx hlt
    refine ⟨fun j hj hltj => ?_, i, hi, hlt', ?_⟩
    · have hex := h1 j hj hltj
      rw [Sym.eq_of_dom_exact (hdom x j) hex]; exact hex
    · exact (Sym.eq_of_dom_exact (hdom x i) (by rw [hneg]; exact Or.inl rfl)).trans hneg

theorem genPlus_respects [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p)
    {q : Point n k} {ℓ : Fin k} (hq : p q ℓ = .ge ∨ p q ℓ = .none)
    (f : Point n k → Point n k × Label) (hf : Monotone f) (hr : Respects p f)
    (hz : ∀ x z, q ≤ x → x ℓ = q ℓ → IsSucc ℓ x z → 0 ≤ restrictSign p f z ℓ) :
    Respects (genPlus p q ℓ) f := by
  classical
  intro z hz0 i
  have hP := A2_stage1_mono hp hq
  have hdom := genPlus_dom hp hq
  have e : ∀ j, genPlus p q ℓ z j =
      Sym.capPlus (plusStage1 p q ℓ z j) (plusStage2 (plusStage1 p q ℓ) z j) := fun j => rfl
  have hpz : ∀ j, p z j ≠ .pos ∧ p z j ≠ .neg := by
    intro j
    refine ⟨fun h => (hz0 j).1 ?_, fun h => (hz0 j).2 ?_⟩
    · exact (Sym.eq_of_dom_exact (hdom z j) (by rw [h]; exact Or.inr (Or.inr rfl))).trans h
    · exact (Sym.eq_of_dom_exact (hdom z j) (by rw [h]; exact Or.inl rfl)).trans h

  have hRP : genPlus p q ℓ z i = plusStage1 p q ℓ z i := by
    rw [e]
    rcases A2_T2_vals (plusStage1 p q ℓ) z i with hT | hT | hT
    · exfalso; apply (hz0 i).1; rw [e, hT]; rfl
    · obtain ⟨y, hzy, hyup, hyag⟩ := A2_T2_witness (Or.inr hT)
      let s : Slice n k := fun j => if (plusStage1 p q ℓ y j).IsUp then none else some (y j)
      have hzs : InSlice s z := by
        intro j a ha
        by_cases h : (plusStage1 p q ℓ y j).IsUp
        · simp [s, h] at ha
        · simp only [s, if_neg h, Option.some.injEq] at ha
          rw [← ha, hyag j h]
      have hys : IsPost (plusStage1 p q ℓ) s y := by
        refine ⟨fun j a ha => ?_, fun j hj => ?_⟩
        · by_cases h : (plusStage1 p q ℓ y j).IsUp
          · simp [s, h] at ha
          · simpa [s, h] using ha
        · by_contra h; simp [s, h] at hj
      have hyJ : y ≤ JsP (plusStage1 p q ℓ) s := le_JsP hys
      have hJJ : JsP (plusStage1 p q ℓ) s ≤ JsP (genPlus p q ℓ) s := by
        apply le_JsP
        refine ⟨(isPost_JsP hP s).1, fun j hj => ?_⟩
        show (Sym.capPlus _ (plusStage2 (plusStage1 p q ℓ) _ j)).IsUp
        exact A2_s_capUp _ _ ((isPost_JsP hP s).2 j hj)
      have hsi : s i = none := by simp [s, hyup]
      by_cases he : z = JsP (plusStage1 p q ℓ) s
      · rw [hT]
        rcases JsP_sym hP s i hsi with h | h
        · rw [← he] at h; rw [h]; rfl
        · rw [← he] at h; rw [h]; rfl
      · exfalso
        have hlt : z < JsP (genPlus p q ℓ) s :=
          lt_of_lt_of_le (lt_of_le_of_ne (le_trans hzy hyJ) he) hJJ
        obtain ⟨-, j, -, -, hj⟩ := (genPlus_safe hp hs hq s).1 z hzs hlt
        exact (hz0 j).1 hj
    · rw [hT]; rfl
  rw [hRP, A2_stage1_apply]
  rcases A2_T1_vals q ℓ z i with h1 | h1 | h1
  · exfalso; apply (hz0 i).1; rw [hRP, A2_stage1_apply, h1]; rfl
  · obtain ⟨hil, x, hqx, hxl, hsucc⟩ := A2_T1_ge_imp h1
    subst hil
    have h0 := hz x z hqx hxl hsucc
    have hr' := hr z hpz i
    have hp1 := (hpz i).1
    have hp2 := (hpz i).2
    rw [h1]
    unfold restrictSign restrictSignR at h0
    unfold sgnAt at hr' ⊢
    cases hpzl : p z i with
    | neg => exact absurd hpzl hp2
    | pos => exact absurd hpzl hp1
    | zero => rw [hpzl] at hr'; exact hr'
    | le =>
      rw [hpzl] at h0 hr'
      simp only [Sym.capPlus, Sym.capGe, Sym.Holds] at h0 hr' ⊢
      omega
    | ge => rw [hpzl] at hr'; exact hr'
    | none =>
      rw [hpzl] at h0
      simp only [Sym.capPlus, Sym.capGe, Sym.Holds] at h0 ⊢
      omega
  · rw [h1]; exact hr z hpz i

end TarskiQuasiFPT.UpperBound.CLY

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound.CLY

variable {n k : ℕ}

def A3_dsym : Sym → Sym
  | .neg => .pos | .pos => .neg | .le => .ge | .ge => .le | .zero => .zero | .none => .none

@[simp] theorem A3_dsym_dsym (a : Sym) : A3_dsym (A3_dsym a) = a := by cases a <;> rfl
@[simp] theorem A3_dsym_pos {a : Sym} : A3_dsym a = .pos ↔ a = .neg := by cases a <;> decide
@[simp] theorem A3_dsym_neg {a : Sym} : A3_dsym a = .neg ↔ a = .pos := by cases a <;> decide
@[simp] theorem A3_dsym_zero {a : Sym} : A3_dsym a = .zero ↔ a = .zero := by cases a <;> decide
@[simp] theorem A3_dsym_le {a : Sym} : A3_dsym a = .le ↔ a = .ge := by cases a <;> decide
@[simp] theorem A3_dsym_ge {a : Sym} : A3_dsym a = .ge ↔ a = .le := by cases a <;> decide
@[simp] theorem A3_dsym_none {a : Sym} : A3_dsym a = .none ↔ a = .none := by cases a <;> decide
theorem A3_isUp_dsym (a : Sym) : (A3_dsym a).IsUp ↔ a.IsDown := by cases a <;> decide
theorem A3_isDown_dsym (a : Sym) : (A3_dsym a).IsDown ↔ a.IsUp := by cases a <;> decide
theorem A3_isExact_dsym (a : Sym) : (A3_dsym a).IsExact ↔ a.IsExact := by cases a <;> decide
theorem A3_holds_dsym (a : Sym) (d : ℤ) : (A3_dsym a).Holds (-d) ↔ a.Holds d := by
  cases a <;> simp only [A3_dsym, Sym.Holds] <;> constructor <;> intro h <;> first | trivial | omega
theorem A3_dom_dsym {a b : Sym} (h : a.Dom b) : (A3_dsym a).Dom (A3_dsym b) := by
  intro d h1 h2 ha
  have ha' : a.Holds (-d) := by rw [← A3_holds_dsym, neg_neg]; exact ha
  have := h (-d) (by omega) (by omega) ha'
  rw [← A3_holds_dsym, neg_neg] at this; exact this
theorem A3_capGe_dsym (a : Sym) : (A3_dsym a).capGe = A3_dsym a.capLe := by cases a <;> rfl
theorem A3_capMinus_dsym (a b : Sym) :
    Sym.capMinus (A3_dsym a) (A3_dsym b) = A3_dsym (Sym.capPlus a b) := by
  cases a <;> cases b <;> rfl

def A3_rv (x : Point n k) : Point n k := fun i => Fin.rev (x i)

@[simp] theorem A3_rv_apply (x : Point n k) (i : Fin k) : A3_rv x i = Fin.rev (x i) := rfl
@[simp] theorem A3_rv_rv (x : Point n k) : A3_rv (A3_rv x) = x := by funext i; simp
theorem A3_rv_le_rv {x y : Point n k} : A3_rv x ≤ A3_rv y ↔ y ≤ x := by
  simp only [Pi.le_def, A3_rv_apply, Fin.rev_le_rev]
theorem A3_rv_lt_rv {x y : Point n k} : A3_rv x < A3_rv y ↔ y < x := by
  simp only [lt_iff_le_not_ge, A3_rv_le_rv]
theorem A3_rev_lt {a b : Fin n} : Fin.rev a < b ↔ Fin.rev b < a := by
  have := a.isLt; have := b.isLt
  simp only [Fin.lt_def, Fin.val_rev]; omega
theorem A3_lt_rev {a b : Fin n} : a < Fin.rev b ↔ b < Fin.rev a := by
  have := a.isLt; have := b.isLt
  simp only [Fin.lt_def, Fin.val_rev]; omega

theorem A3_succ_rv {i : Fin k} {a b : Point n k} :
    IsSucc i (A3_rv a) (A3_rv b) ↔ IsSucc i b a := by
  unfold IsSucc
  have ha := (a i).isLt; have hb := (b i).isLt
  simp only [A3_rv_apply, Fin.val_rev, Fin.rev_inj]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, fun j hj => (h2 j hj).symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, fun j hj => (h2 j hj).symm⟩

def A3_dp (p : PI n k) : PI n k := fun x i => A3_dsym (p (A3_rv x) i)

@[simp] theorem A3_dp_apply (p : PI n k) (x : Point n k) (i : Fin k) :
    A3_dp p x i = A3_dsym (p (A3_rv x) i) := rfl
@[simp] theorem A3_dp_dp (p : PI n k) : A3_dp (A3_dp p) = p := by funext x i; simp

theorem A3_dp_mono {p : PI n k} (hp : IsMonotonePI p) : IsMonotonePI (A3_dp p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i hx y hxy hyi
    simp only [A3_dp_apply, A3_dsym_pos] at hx ⊢
    obtain ⟨hA, hB⟩ := h2 (A3_rv x) i hx (A3_rv y) (A3_rv_le_rv.2 hxy) (by simp [hyi])
    refine ⟨hA, fun y' hy' => ?_⟩
    rw [A3_isUp_dsym]
    exact hB (A3_rv y') (A3_succ_rv.2 hy')
  · intro x i hx y hyx hyi
    simp only [A3_dp_apply, A3_dsym_neg] at hx ⊢
    obtain ⟨hA, hB⟩ := h1 (A3_rv x) i hx (A3_rv y) (A3_rv_le_rv.2 hyx) (by simp [hyi])
    refine ⟨hA, fun y' hy' => ?_⟩
    rw [A3_isDown_dsym]
    exact hB (A3_rv y') (A3_succ_rv.2 hy')
  · intro x i hx
    simp only [A3_dp_apply, A3_dsym_zero] at hx
    obtain ⟨hA, hB⟩ := h3 (A3_rv x) i hx
    refine ⟨fun y hyx hyi => ?_, fun y hxy hyi => ?_⟩
    · rw [A3_dp_apply, A3_isDown_dsym]
      exact hB (A3_rv y) (A3_rv_le_rv.2 hyx) (by simp [hyi])
    · rw [A3_dp_apply, A3_isUp_dsym]
      exact hA (A3_rv y) (A3_rv_le_rv.2 hxy) (by simp [hyi])
  · intro x i hx y hyx hyi
    simp only [A3_dp_apply, A3_dsym_le, A3_dsym_neg] at hx ⊢
    exact h5 (A3_rv x) i hx (A3_rv y) (A3_rv_le_rv.2 hyx) (by simp [hyi])
  · intro x i hx y hxy hyi
    simp only [A3_dp_apply, A3_dsym_ge, A3_dsym_pos] at hx ⊢
    rcases h4 (A3_rv x) i hx (A3_rv y) (A3_rv_le_rv.2 hxy) (by simp [hyi]) with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro x i hx
    rw [A3_dp_apply, A3_isUp_dsym]
    apply h7
    have := (x i).isLt
    simp only [A3_rv_apply, Fin.val_rev]; omega
  · intro x i hx
    rw [A3_dp_apply, A3_isDown_dsym]
    apply h6
    have := (x i).isLt
    simp only [A3_rv_apply, Fin.val_rev]; omega

def A3_rs (s : Slice n k) : Slice n k := fun i => (s i).map Fin.rev

theorem A3_rs_rs (s : Slice n k) : A3_rs (A3_rs s) = s := by
  funext i; unfold A3_rs; cases s i <;> simp
theorem A3_rs_none {s : Slice n k} {i : Fin k} : A3_rs s i = none ↔ s i = none := by
  simp [A3_rs]
theorem A3_inSlice_rs {s : Slice n k} {x : Point n k} :
    InSlice (A3_rs s) x ↔ InSlice s (A3_rv x) := by
  unfold InSlice A3_rs
  constructor
  · intro h i a hs
    have := h i (Fin.rev a) (by simp [hs])
    simp [this]
  · intro h i a hs
    cases hsi : s i with
    | none => simp [hsi] at hs
    | some b =>
      simp only [hsi, Option.map_some, Option.some.injEq] at hs
      subst hs
      have := h i b hsi
      rw [← this]; simp

theorem A3_isPost_dp {p : PI n k} {s : Slice n k} {x : Point n k} :
    IsPost (A3_dp p) (A3_rs s) x ↔ IsPre p s (A3_rv x) := by
  unfold IsPost IsPre
  simp only [A3_inSlice_rs, A3_rs_none, A3_dp_apply, A3_isUp_dsym]
theorem A3_isPre_dp {p : PI n k} {s : Slice n k} {x : Point n k} :
    IsPre (A3_dp p) (A3_rs s) x ↔ IsPost p s (A3_rv x) := by
  unfold IsPost IsPre
  simp only [A3_inSlice_rs, A3_rs_none, A3_dp_apply, A3_isDown_dsym]

theorem A3_JsP_dp [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (s : Slice n k) :
    JsP (A3_dp p) (A3_rs s) = A3_rv (MsP p s) := by
  apply le_antisymm
  · unfold JsP
    apply Finset.sup_le
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have := MsP_le (A3_isPost_dp.1 hx)
    simpa using A3_rv_le_rv.2 this
  · apply le_JsP
    rw [A3_isPost_dp, A3_rv_rv]; exact isPre_MsP hp s

theorem A3_MsP_dp [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (s : Slice n k) :
    MsP (A3_dp p) (A3_rs s) = A3_rv (JsP p s) := by
  apply le_antisymm
  · apply MsP_le
    rw [A3_isPre_dp, A3_rv_rv]; exact isPost_JsP hp s
  · unfold MsP
    apply Finset.le_inf
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have := le_JsP (A3_isPre_dp.1 hx)
    simpa using A3_rv_le_rv.2 this

theorem A3_dp_safe [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p) :
    IsSafePI (A3_dp p) := by
  intro s
  rw [← A3_rs_rs s, A3_JsP_dp hp, A3_MsP_dp hp]
  obtain ⟨hA, hB⟩ := hs (A3_rs s)
  constructor
  · intro x hx hxJ
    rw [A3_inSlice_rs] at hx
    have hlt : MsP p (A3_rs s) < A3_rv x := by
      simpa using A3_rv_lt_rv.2 hxJ
    obtain ⟨hC, i, hi, hlti, hneg⟩ := hB _ hx hlt
    refine ⟨fun j hj hjlt => ?_, i, A3_rs_none.2 hi, ?_, ?_⟩
    · rw [A3_dp_apply, A3_isExact_dsym]
      apply hC j (A3_rs_none.1 hj)
      simp only [A3_rv_apply] at hjlt ⊢
      exact A3_lt_rev.1 hjlt
    · simp only [A3_rv_apply] at hlti ⊢
      exact A3_lt_rev.2 hlti
    · simp [hneg]
  · intro x hx hxM
    rw [A3_inSlice_rs] at hx
    have hlt : A3_rv x < JsP p (A3_rs s) := by
      simpa using A3_rv_lt_rv.2 hxM
    obtain ⟨hC, i, hi, hlti, hpos⟩ := hA _ hx hlt
    refine ⟨fun j hj hjlt => ?_, i, A3_rs_none.2 hi, ?_, ?_⟩
    · rw [A3_dp_apply, A3_isExact_dsym]
      apply hC j (A3_rs_none.1 hj)
      simp only [A3_rv_apply] at hjlt ⊢
      exact A3_rev_lt.1 hjlt
    · simp only [A3_rv_apply] at hlti ⊢
      exact A3_rev_lt.1 hlti
    · simp [hpos]

theorem A3_dom_dp {P Q : PI n k} (h : Dominates P Q) : Dominates (A3_dp P) (A3_dp Q) :=
  fun x i => A3_dom_dsym (h (A3_rv x) i)

def A3_dl : Label → Label
  | .neg => .pos
  | .pos => .neg

theorem A3_dl_dl (a : Label) : A3_dl (A3_dl a) = a := by cases a <;> rfl
theorem A3_dl_anti {a b : Label} (h : a ≤ b) : A3_dl b ≤ A3_dl a := by
  cases a <;> cases b <;> first | exact le_rfl | exact absurd h (by decide) | decide

def A3_df (f : Point n k → Point n k × Label) : Point n k → Point n k × Label :=
  fun x => (A3_rv (f (A3_rv x)).1, A3_dl (f (A3_rv x)).2)

theorem A3_df_df (f : Point n k → Point n k × Label) : A3_df (A3_df f) = f := by
  funext x; simp [A3_df, A3_dl_dl]

theorem A3_df_mono {f : Point n k → Point n k × Label} (hf : Monotone f) : Monotone (A3_df f) := by
  intro x y hxy
  have h := hf (A3_rv_le_rv.2 hxy)
  exact ⟨A3_rv_le_rv.2 h.1, A3_dl_anti h.2⟩

theorem A3_sgnOf_df (f : Point n k → Point n k × Label) (x : Point n k) (i : Fin k) :
    sgnOf (A3_df f x) x i = - sgnOf (f (A3_rv x)) (A3_rv x) i := by
  unfold sgnOf A3_df
  have h1 := ((f (A3_rv x)).1 i).isLt; have h2 := (x i).isLt
  simp only [A3_rv_apply, Fin.val_rev]
  rw [← Int.sign_neg]; congr 1; omega

theorem A3_resp_dp {p : PI n k} {f : Point n k → Point n k × Label} (hr : Respects p f) :
    Respects (A3_dp p) (A3_df f) := by
  intro x hx i
  have hx' : ∀ j, p (A3_rv x) j ≠ .pos ∧ p (A3_rv x) j ≠ .neg := by
    intro j; have := hx j
    simp only [A3_dp_apply, ne_eq, A3_dsym_pos, A3_dsym_neg] at this
    exact ⟨this.2, this.1⟩
  have := hr (A3_rv x) hx' i
  unfold sgnAt; rw [A3_dp_apply, A3_sgnOf_df, A3_holds_dsym]; exact this

theorem A3_rsign_dp (p : PI n k) (f : Point n k → Point n k × Label) (z : Point n k) (i : Fin k) :
    restrictSign (A3_dp p) (A3_df f) z i = - restrictSign p f (A3_rv z) i := by
  unfold restrictSign restrictSignR
  rw [A3_dp_apply, A3_sgnOf_df]
  cases p (A3_rv z) i <;> simp only [A3_dsym] <;> omega

theorem A3_minusStage1_eq (p : PI n k) (q : Point n k) (ℓ : Fin k) :
    minusStage1 p q ℓ = A3_dp (plusStage1 (A3_dp p) (A3_rv q) ℓ) := by
  funext z i
  have e1 : (A3_rv q ≤ A3_rv z) ↔ z ≤ q := A3_rv_le_rv
  have e2 : (A3_rv z ℓ = A3_rv q ℓ) ↔ z ℓ = q ℓ := by simp [Fin.rev_inj]
  have e3 : (∃ x, A3_rv q ≤ x ∧ x ℓ = A3_rv q ℓ ∧ IsSucc ℓ x (A3_rv z)) ↔
      (∃ x, x ≤ q ∧ x ℓ = q ℓ ∧ IsSucc ℓ z x) := by
    constructor
    · rintro ⟨x, h1, h2, h3⟩
      refine ⟨A3_rv x, ?_, ?_, (A3_succ_rv (a := A3_rv x) (b := z)).1 (by simpa using h3)⟩
      · simpa using A3_rv_le_rv.2 h1
      · simp [h2]
    · rintro ⟨x, h1, h2, h3⟩
      exact ⟨A3_rv x, A3_rv_le_rv.2 h1, by simp [h2], (A3_succ_rv (a := x) (b := z)).2 h3⟩
  simp only [minusStage1, plusStage1, A3_dp_apply, A3_rv_rv]
  have d1 : (i = ℓ ∧ A3_rv q ≤ A3_rv z ∧ A3_rv z ℓ = A3_rv q ℓ) ↔
      (i = ℓ ∧ z ≤ q ∧ z ℓ = q ℓ) := by rw [e1, e2]
  have d2 : (i = ℓ ∧ ∃ x, A3_rv q ≤ x ∧ x ℓ = A3_rv q ℓ ∧ IsSucc ℓ x (A3_rv z)) ↔
      (i = ℓ ∧ ∃ x ≤ q, x ℓ = q ℓ ∧ IsSucc ℓ z x) := by rw [e3]
  by_cases c1 : i = ℓ ∧ z ≤ q ∧ z ℓ = q ℓ
  · rw [if_pos c1, if_pos (d1.2 c1)]; rfl
  · rw [if_neg c1, if_neg (mt d1.1 c1)]
    by_cases c2 : i = ℓ ∧ ∃ x ≤ q, x ℓ = q ℓ ∧ IsSucc ℓ z x
    · rw [if_pos c2, if_pos (d2.2 c2), A3_capGe_dsym, A3_dsym_dsym]
    · rw [if_neg c2, if_neg (mt d2.1 c2), A3_dsym_dsym]

theorem A3_minusCond_iff (p' : PI n k) (x : Point n k) (i : Fin k) :
    minusCond p' x i ↔ plusCond (A3_dp p') (A3_rv x) i := by
  unfold minusCond plusCond
  constructor
  · rintro ⟨y, h1, h2, h3⟩
    refine ⟨A3_rv y, A3_rv_le_rv.2 h1, ?_, fun j hj => ?_⟩
    · simp only [A3_rv_apply, Fin.rev_lt_rev]; exact h2
    · rw [A3_dp_apply, A3_rv_rv, A3_isUp_dsym] at hj
      simp [h3 j hj]
  · rintro ⟨y, h1, h2, h3⟩
    refine ⟨A3_rv y, ?_, ?_, fun j hj => ?_⟩
    · simpa using A3_rv_le_rv.2 h1
    · have := Fin.rev_lt_rev.2 h2
      simpa using this
    · have := h3 j (by rwa [A3_dp_apply, A3_isUp_dsym])
      rw [A3_rv_apply, ← this, A3_rv_apply, Fin.rev_rev]

theorem A3_minusStage2_eq (p' : PI n k) :
    minusStage2 p' = A3_dp (plusStage2 (A3_dp p')) := by
  funext z i
  have e4 : (∃ x, IsSucc i x (A3_rv z) ∧ plusCond (A3_dp p') x i ∧
      (A3_dp p' x i = .pos ∨ A3_dp p' x i = .ge ∨ A3_dp p' x i = .none)) ↔
      (∃ x, IsSucc i z x ∧ minusCond p' x i ∧
        (p' x i = .neg ∨ p' x i = .le ∨ p' x i = .none)) := by
    constructor
    · rintro ⟨x, h1, h2, h3⟩
      refine ⟨A3_rv x, (A3_succ_rv (a := A3_rv x) (b := z)).1 (by simpa using h1), ?_, ?_⟩
      · rw [A3_minusCond_iff, A3_rv_rv]; exact h2
      · simpa using h3
    · rintro ⟨x, h1, h2, h3⟩
      refine ⟨A3_rv x, (A3_succ_rv (a := x) (b := z)).2 h1, ?_, ?_⟩
      · rwa [A3_minusCond_iff] at h2
      · simpa using h3
  rw [A3_dp_apply]
  unfold minusStage2 plusStage2
  have d1 : (plusCond (A3_dp p') (A3_rv z) i ∧
      (A3_dp p' (A3_rv z) i = .pos ∨ A3_dp p' (A3_rv z) i = .ge ∨
        A3_dp p' (A3_rv z) i = .none)) ↔
      (minusCond p' z i ∧ (p' z i = .neg ∨ p' z i = .le ∨ p' z i = .none)) := by
    rw [← A3_minusCond_iff, A3_dp_apply, A3_rv_rv, A3_dsym_pos, A3_dsym_ge, A3_dsym_none]
  have d2 : (plusCond (A3_dp p') (A3_rv z) i ∧
      (A3_dp p' (A3_rv z) i = .zero ∨ A3_dp p' (A3_rv z) i = .le) ∨
      ∃ x, IsSucc i x (A3_rv z) ∧ plusCond (A3_dp p') x i ∧
        (A3_dp p' x i = .pos ∨ A3_dp p' x i = .ge ∨ A3_dp p' x i = .none)) ↔
      (minusCond p' z i ∧ (p' z i = .zero ∨ p' z i = .ge) ∨
        ∃ x, IsSucc i z x ∧ minusCond p' x i ∧
          (p' x i = .neg ∨ p' x i = .le ∨ p' x i = .none)) := by
    rw [← A3_minusCond_iff, A3_dp_apply, A3_rv_rv, A3_dsym_zero, A3_dsym_le, e4]
  by_cases c1 : minusCond p' z i ∧ (p' z i = .neg ∨ p' z i = .le ∨ p' z i = .none)
  · rw [if_pos c1, if_pos (d1.2 c1)]; rfl
  · rw [if_neg c1, if_neg (mt d1.1 c1)]
    by_cases c2 : minusCond p' z i ∧ (p' z i = .zero ∨ p' z i = .ge) ∨
        ∃ x, IsSucc i z x ∧ minusCond p' x i ∧ (p' x i = .neg ∨ p' x i = .le ∨ p' x i = .none)
    · rw [if_pos c2, if_pos (d2.2 c2)]; rfl
    · rw [if_neg c2, if_neg (mt d2.1 c2)]; rfl

theorem A3_genMinus_eq (p : PI n k) (q : Point n k) (ℓ : Fin k) :
    genMinus p q ℓ = A3_dp (genPlus (A3_dp p) (A3_rv q) ℓ) := by
  funext z i
  simp only [genMinus, genPlus, A3_minusStage1_eq, A3_minusStage2_eq, A3_dp_dp, A3_dp_apply,
    A3_capMinus_dsym]

theorem A3_hq_dual {p : PI n k} {q : Point n k} {ℓ : Fin k} (hq : p q ℓ = .le ∨ p q ℓ = .none) :
    A3_dp p (A3_rv q) ℓ = .ge ∨ A3_dp p (A3_rv q) ℓ = .none := by
  simpa using hq

theorem genMinus_monotone {p : PI n k} (hp : IsMonotonePI p) {q : Point n k} {ℓ : Fin k}
    (hq : p q ℓ = .le ∨ p q ℓ = .none) : IsMonotonePI (genMinus p q ℓ) := by
  rw [A3_genMinus_eq]
  exact A3_dp_mono (genPlus_monotone (A3_dp_mono hp) (A3_hq_dual hq))

theorem genMinus_dom {p : PI n k} (hp : IsMonotonePI p) {q : Point n k} {ℓ : Fin k}
    (hq : p q ℓ = .le ∨ p q ℓ = .none) : Dominates (genMinus p q ℓ) p := by
  rw [A3_genMinus_eq]
  have := A3_dom_dp (genPlus_dom (A3_dp_mono hp) (A3_hq_dual hq))
  rwa [A3_dp_dp] at this

theorem genMinus_at {p : PI n k} (hp : IsMonotonePI p) {q : Point n k} {ℓ : Fin k}
    (hq : p q ℓ = .le ∨ p q ℓ = .none) : genMinus p q ℓ q ℓ = .neg := by
  rw [A3_genMinus_eq, A3_dp_apply, genPlus_at (A3_dp_mono hp) (A3_hq_dual hq)]; rfl

theorem genMinus_safe [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p)
    {q : Point n k} {ℓ : Fin k} (hq : p q ℓ = .le ∨ p q ℓ = .none) :
    IsSafePI (genMinus p q ℓ) := by
  rw [A3_genMinus_eq]
  exact A3_dp_safe (genPlus_monotone (A3_dp_mono hp) (A3_hq_dual hq))
    (genPlus_safe (A3_dp_mono hp) (A3_dp_safe hp hs) (A3_hq_dual hq))

theorem genMinus_respects [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p)
    {q : Point n k} {ℓ : Fin k} (hq : p q ℓ = .le ∨ p q ℓ = .none)
    (f : Point n k → Point n k × Label) (hf : Monotone f) (hr : Respects p f)
    (hz : ∀ x z, x ≤ q → x ℓ = q ℓ → IsSucc ℓ z x → restrictSign p f z ℓ ≤ 0) :
    Respects (genMinus p q ℓ) f := by
  rw [A3_genMinus_eq, ← A3_df_df f]
  apply A3_resp_dp
  apply genPlus_respects (A3_dp_mono hp) (A3_dp_safe hp hs) (A3_hq_dual hq) (A3_df f)
    (A3_df_mono hf) (A3_resp_dp hr)
  intro x z hx hxl hxz
  rw [A3_rsign_dp]
  have := hz (A3_rv x) (A3_rv z) (by simpa using A3_rv_le_rv.2 hx) (by simp [hxl])
    ((A3_succ_rv (a := z) (b := x)).2 hxz)
  linarith

def A3_upSlice (q y : Point n k) : Slice n k := fun j => if q j < y j then none else some (q j)

theorem A3_capPlus_capGe (c b : Sym) (hb : b = .pos ∨ b = .ge ∨ b = .none)
    (hbp : b = .pos → c = .pos) : Sym.capPlus c.capGe b = c.capGe := by
  rcases hb with rfl | rfl | rfl
  · rw [hbp rfl]; rfl
  · cases c <;> rfl
  · cases c <;> rfl

theorem A3_plus_at_succ [NeZero n] {p : PI n k} (hs : IsSafePI p) {d q : Point n k} {ℓ : Fin k}
    (h : IsSucc ℓ d q) : genPlus p d ℓ q ℓ = (p q ℓ).capGe := by
  have hS1 : plusStage1 p d ℓ q ℓ = (p q ℓ).capGe := by
    have c1 : ¬ (ℓ = ℓ ∧ d ≤ q ∧ q ℓ = d ℓ) := by
      rintro ⟨-, -, h2⟩; have := congrArg Fin.val h2; have := h.1; omega
    unfold plusStage1
    rw [if_neg c1, if_pos ⟨rfl, d, le_rfl, rfl, h⟩]
  have hS1y : ∀ y : Point n k, q ℓ < y ℓ → ∀ j, plusStage1 p d ℓ y j = p y j := by
    intro y hy j
    have hy' := Fin.lt_def.1 hy
    have c1 : ¬ (j = ℓ ∧ d ≤ y ∧ y ℓ = d ℓ) := by
      rintro ⟨-, -, h2⟩; have := congrArg Fin.val h2; have := h.1; omega
    have c2 : ¬ (j = ℓ ∧ ∃ x, d ≤ x ∧ x ℓ = d ℓ ∧ IsSucc ℓ x y) := by
      rintro ⟨-, x, -, hx, hxy⟩
      have := congrArg Fin.val hx; have := hxy.1; have := h.1; omega
    unfold plusStage1
    rw [if_neg c1, if_neg c2]
  have hnc : ¬ plusCond (plusStage1 p d ℓ) q ℓ ∨ (p q ℓ).IsExact := by
    by_cases hex : (p q ℓ).IsExact
    · exact Or.inr hex
    left
    rintro ⟨y, hqy, hlt, hy⟩
    have hyS : InSlice (A3_upSlice q y) y := by
      intro j a hj
      by_cases hj' : q j < y j
      · simp [A3_upSlice, hj'] at hj
      · simp only [A3_upSlice, hj', if_false, Option.some.injEq] at hj
        rw [← hj]; exact le_antisymm (not_lt.1 hj') (hqy j)
    have hqS : InSlice (A3_upSlice q y) q := by
      intro j a hj
      by_cases hj' : q j < y j
      · simp [A3_upSlice, hj'] at hj
      · simp only [A3_upSlice, hj', if_false, Option.some.injEq] at hj
        exact hj
    have hyP : IsPost p (A3_upSlice q y) y := by
      refine ⟨hyS, fun j hj => ?_⟩
      have hj' : q j < y j := by
        by_contra hc; simp [A3_upSlice, hc] at hj
      by_contra hnu
      have := hy j (by rwa [hS1y y hlt j])
      rw [this] at hj'; exact lt_irrefl _ hj'
    have hyJ := le_JsP hyP
    have hqy' : q < y := lt_of_le_of_ne hqy (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt)
    have hqJ : q < JsP p (A3_upSlice q y) := lt_of_lt_of_le hqy' hyJ
    exact hex (((hs (A3_upSlice q y)).1 q hqS hqJ).1 ℓ (by simp [A3_upSlice, hlt])
      (lt_of_lt_of_le hlt (hyJ ℓ)))
  have hb3 : plusStage2 (plusStage1 p d ℓ) q ℓ = .pos ∨ plusStage2 (plusStage1 p d ℓ) q ℓ = .ge ∨
      plusStage2 (plusStage1 p d ℓ) q ℓ = .none := by
    unfold plusStage2; split_ifs <;> simp
  have hbp : plusStage2 (plusStage1 p d ℓ) q ℓ = .pos → p q ℓ = .pos := by
    unfold plusStage2; intro hb
    split_ifs at hb with H
    · rcases hnc with hnc | hex
      · exact absurd H.1 hnc
      · rw [hS1] at H
        rcases hex with e | e | e <;> rw [e] at H ⊢ <;> simp [Sym.capGe] at H
  show Sym.capPlus (plusStage1 p d ℓ q ℓ) (plusStage2 (plusStage1 p d ℓ) q ℓ) = _
  rw [hS1]
  exact A3_capPlus_capGe _ _ hb3 hbp

theorem A3_minus_at_pred [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p)
    {q u : Point n k} {ℓ : Fin k} (h : IsSucc ℓ q u) : genMinus p u ℓ q ℓ = (p q ℓ).capLe := by
  rw [A3_genMinus_eq, A3_dp_apply,
    A3_plus_at_succ (A3_dp_safe hp hs) ((A3_succ_rv (a := u) (b := q)).2 h),
    A3_dp_apply, A3_rv_rv, A3_capGe_dsym, A3_dsym_dsym]

def A3_line (q : Point n k) (ℓ : Fin k) : Slice n k := fun j => if j = ℓ then none else some (q j)

theorem A3_line_free {q : Point n k} {ℓ j : Fin k} : A3_line q ℓ j = none ↔ j = ℓ := by
  by_cases h : j = ℓ <;> simp [A3_line, h]

theorem A3_line_in {q x : Point n k} {ℓ : Fin k} (hx : ∀ j, j ≠ ℓ → x j = q j) :
    InSlice (A3_line q ℓ) x := by
  intro j a h
  by_cases hj : j = ℓ
  · simp [A3_line, hj] at h
  · simp only [A3_line, hj, if_false, Option.some.injEq] at h
    rw [hx j hj, h]

theorem A3_line_on {q x : Point n k} {ℓ : Fin k} (h : InSlice (A3_line q ℓ) x) :
    ∀ j, j ≠ ℓ → x j = q j :=
  fun j hj => h j (q j) (by simp [A3_line, hj])

theorem A3_onLine_le {q x y : Point n k} {ℓ : Fin k} (hx : ∀ j, j ≠ ℓ → x j = q j)
    (hy : ∀ j, j ≠ ℓ → y j = q j) (h : x ℓ ≤ y ℓ) : x ≤ y := by
  intro j
  by_cases hj : j = ℓ
  · subst hj; exact h
  · rw [hx j hj, hy j hj]

theorem A3_onLine_eq {q x y : Point n k} {ℓ : Fin k} (hx : ∀ j, j ≠ ℓ → x j = q j)
    (hy : ∀ j, j ≠ ℓ → y j = q j) (h : x ℓ = y ℓ) : x = y :=
  le_antisymm (A3_onLine_le hx hy h.le) (A3_onLine_le hy hx h.ge)

section Line
variable [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p) {q x : Point n k}
  {ℓ : Fin k} (hx : ∀ j, j ≠ ℓ → x j = q j)
include hp hx

omit hp in
theorem A3_L_up (h : (p x ℓ).IsUp) : x ℓ ≤ JsP p (A3_line q ℓ) ℓ :=
  le_JsP ⟨A3_line_in hx, fun j hj => by rw [A3_line_free] at hj; subst hj; exact h⟩ ℓ

omit hp in
theorem A3_L_down (h : (p x ℓ).IsDown) : MsP p (A3_line q ℓ) ℓ ≤ x ℓ :=
  MsP_le ⟨A3_line_in hx, fun j hj => by rw [A3_line_free] at hj; subst hj; exact h⟩ ℓ

include hs in
theorem A3_L_lt (h : x ℓ < JsP p (A3_line q ℓ) ℓ) : p x ℓ = .pos := by
  have hJ := A3_line_on (isPost_JsP hp (A3_line q ℓ)).1
  have hxJ : x < JsP p (A3_line q ℓ) :=
    lt_of_le_of_ne (A3_onLine_le hx hJ h.le) (fun e => by rw [e] at h; exact lt_irrefl _ h)
  obtain ⟨i, hi, -, hpos⟩ := ((hs (A3_line q ℓ)).1 x (A3_line_in hx) hxJ).2
  rw [A3_line_free] at hi; subst hi; exact hpos

include hs in
theorem A3_L_gt (h : MsP p (A3_line q ℓ) ℓ < x ℓ) : p x ℓ = .neg := by
  have hM := A3_line_on (isPre_MsP hp (A3_line q ℓ)).1
  have hxM : MsP p (A3_line q ℓ) < x :=
    lt_of_le_of_ne (A3_onLine_le hM hx h.le) (fun e => by rw [e] at h; exact lt_irrefl _ h)
  obtain ⟨i, hi, -, hneg⟩ := ((hs (A3_line q ℓ)).2 x (A3_line_in hx) hxM).2
  rw [A3_line_free] at hi; subst hi; exact hneg

theorem A3_L_atJ (h : x ℓ = JsP p (A3_line q ℓ) ℓ) : p x ℓ = .zero ∨ p x ℓ = .ge := by
  rw [A3_onLine_eq hx (A3_line_on (isPost_JsP hp (A3_line q ℓ)).1) h]
  exact JsP_sym hp _ ℓ (A3_line_free.2 rfl)

theorem A3_L_atM (h : x ℓ = MsP p (A3_line q ℓ) ℓ) : p x ℓ = .zero ∨ p x ℓ = .le := by
  rw [A3_onLine_eq hx (A3_line_on (isPre_MsP hp (A3_line q ℓ)).1) h]
  exact MsP_sym hp _ ℓ (A3_line_free.2 rfl)

theorem A3_L_mid1 (h1 : JsP p (A3_line q ℓ) ℓ < x ℓ) (h2 : x ℓ ≤ MsP p (A3_line q ℓ) ℓ) :
    p x ℓ = .le ∨ p x ℓ = .none := by
  cases hpx : p x ℓ
  · have := A3_L_down (p := p) hx (by rw [hpx]; decide)
    rcases A3_L_atM hp hx (le_antisymm h2 this) with e | e <;> rw [hpx] at e <;> cases e
  · exact absurd (A3_L_up (p := p) hx (by rw [hpx]; decide)) (not_le.2 h1)
  · exact absurd (A3_L_up (p := p) hx (by rw [hpx]; decide)) (not_le.2 h1)
  · exact Or.inl rfl
  · exact absurd (A3_L_up (p := p) hx (by rw [hpx]; decide)) (not_le.2 h1)
  · exact Or.inr rfl

theorem A3_L_mid2 (h1 : JsP p (A3_line q ℓ) ℓ ≤ x ℓ) (h2 : x ℓ < MsP p (A3_line q ℓ) ℓ) :
    p x ℓ = .ge ∨ p x ℓ = .none := by
  cases hpx : p x ℓ
  · exact absurd (A3_L_down (p := p) hx (by rw [hpx]; decide)) (not_le.2 h2)
  · exact absurd (A3_L_down (p := p) hx (by rw [hpx]; decide)) (not_le.2 h2)
  · have := A3_L_up (p := p) hx (by rw [hpx]; decide)
    rcases A3_L_atJ hp hx (le_antisymm this h1) with e | e <;> rw [hpx] at e <;> cases e
  · exact absurd (A3_L_down (p := p) hx (by rw [hpx]; decide)) (not_le.2 h2)
  · exact Or.inl rfl
  · exact Or.inr rfl

include hs in
theorem A3_L_ge (h : p x ℓ = .ge) :
    x ℓ = JsP p (A3_line q ℓ) ℓ ∧ JsP p (A3_line q ℓ) ℓ < MsP p (A3_line q ℓ) ℓ := by
  have hu := A3_L_up (p := p) hx (by rw [h]; decide)
  have heq : x ℓ = JsP p (A3_line q ℓ) ℓ := by
    rcases lt_or_eq_of_le hu with hlt | he
    · have := A3_L_lt hp hs hx hlt; rw [h] at this; cases this
    · exact he
  refine ⟨heq, lt_of_le_of_ne (JsP_le_MsP hp hs _ ℓ) (fun e => ?_)⟩
  have := A3_L_atM hp hx (heq.trans e)
  rw [h] at this; rcases this with e | e <;> cases e

include hs in
theorem A3_L_le (h : p x ℓ = .le) :
    x ℓ = MsP p (A3_line q ℓ) ℓ ∧ JsP p (A3_line q ℓ) ℓ < MsP p (A3_line q ℓ) ℓ := by
  have hu := A3_L_down (p := p) hx (by rw [h]; decide)
  have heq : x ℓ = MsP p (A3_line q ℓ) ℓ := by
    rcases lt_or_eq_of_le hu with hlt | he
    · have := A3_L_gt hp hs hx hlt; rw [h] at this; cases this
    · exact he.symm
  refine ⟨heq, lt_of_le_of_ne (JsP_le_MsP hp hs _ ℓ) (fun e => ?_)⟩
  have := A3_L_atJ hp hx (heq.trans e.symm)
  rw [h] at this; rcases this with e | e <;> cases e

include hs in
theorem A3_L_none (h : p x ℓ = .none) :
    JsP p (A3_line q ℓ) ℓ < x ℓ ∧ x ℓ < MsP p (A3_line q ℓ) ℓ := by
  constructor
  · rcases lt_trichotomy (JsP p (A3_line q ℓ) ℓ) (x ℓ) with h1 | h1 | h1
    · exact h1
    · rcases A3_L_atJ hp hx h1.symm with e | e <;> rw [h] at e <;> cases e
    · have := A3_L_lt hp hs hx h1; rw [h] at this; cases this
  · rcases lt_trichotomy (x ℓ) (MsP p (A3_line q ℓ) ℓ) with h1 | h1 | h1
    · exact h1
    · rcases A3_L_atM hp hx h1 with e | e <;> rw [h] at e <;> cases e
    · have := A3_L_gt hp hs hx h1; rw [h] at this; cases this

end Line

theorem A3_sign_range (a : ℤ) : -1 ≤ a.sign ∧ a.sign ≤ 1 := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · subst h; simp
  · rw [Int.sign_eq_one_of_pos h]; omega

theorem A3_rs_range (p : PI n k) (f : Point n k → Point n k × Label) (x : Point n k) (i : Fin k) :
    -1 ≤ restrictSign p f x i ∧ restrictSign p f x i ≤ 1 := by
  have h := A3_sign_range (((f x).1 i : ℤ) - (x i : ℤ))
  unfold restrictSign restrictSignR sgnOf
  cases p x i <;> simp only [] <;> omega

theorem A3_stepPt_val [NeZero n] (x : Point n k) (d : Fin k → ℤ) (i : Fin k) :
    (stepPt x d i : ℕ) = min (n - 1) (((x i : ℤ) + d i).toNat) := rfl

theorem A3_rs_nonneg [NeZero n] {P : PI n k} (hP : IsMonotonePI P)
    {f : Point n k → Point n k × Label} (hf : Monotone f) {q z : Point n k} {ℓ : Fin k}
    (hqz : q ≤ z) (hv : (z ℓ : ℤ) = (q ℓ : ℤ) + restrictSign P f q ℓ) (hz0 : 0 < (z ℓ : ℕ)) :
    0 ≤ restrictSign P f z ℓ := by
  have h1 : stepPt q (fun i => restrictSign P f q i) ℓ ≤ stepPt z (fun i => restrictSign P f z i) ℓ :=
    restrict_monotone hP f hf hqz ℓ
  rw [Fin.le_def, A3_stepPt_val, A3_stepPt_val] at h1
  have := A3_rs_range P f z ℓ
  have := (z ℓ).isLt
  omega

theorem A3_rs_nonpos [NeZero n] {P : PI n k} (hP : IsMonotonePI P)
    {f : Point n k → Point n k × Label} (hf : Monotone f) {q z : Point n k} {ℓ : Fin k}
    (hzq : z ≤ q) (hv : (z ℓ : ℤ) = (q ℓ : ℤ) + restrictSign P f q ℓ) (hz1 : (z ℓ : ℕ) + 1 < n) :
    restrictSign P f z ℓ ≤ 0 := by
  have h1 : stepPt z (fun i => restrictSign P f z i) ℓ ≤ stepPt q (fun i => restrictSign P f q i) ℓ :=
    restrict_monotone hP f hf hzq ℓ
  rw [Fin.le_def, A3_stepPt_val, A3_stepPt_val] at h1
  have := A3_rs_range P f z ℓ
  omega

theorem A3_le_of_succ {q x z : Point n k} {ℓ : Fin k} (hqx : q ≤ x) (hxz : IsSucc ℓ x z) :
    q ≤ z := by
  intro j
  by_cases hj : j = ℓ
  · subst hj; have := hqx j; rw [Fin.le_def] at this ⊢; have := hxz.1; omega
  · rw [hxz.2 j hj]; exact hqx j

theorem A3_le_of_succ' {q x z : Point n k} {ℓ : Fin k} (hxq : x ≤ q) (hzx : IsSucc ℓ z x) :
    z ≤ q := by
  intro j
  by_cases hj : j = ℓ
  · subst hj; have := hxq j; rw [Fin.le_def] at this ⊢; have := hzx.1; omega
  · rw [← hzx.2 j hj]; exact hxq j

theorem A3_down_val {q : Point n k} {ℓ : Fin k} : (downAt q ℓ ℓ : ℕ) = (q ℓ : ℕ) - 1 := by
  simp [downAt]

theorem A3_up_val [NeZero n] {q : Point n k} {ℓ : Fin k} :
    (upAt q ℓ ℓ : ℕ) = min ((q ℓ : ℕ) + 1) (n - 1) := by
  simp [upAt]

theorem A3_down_on {q : Point n k} {ℓ : Fin k} : ∀ j, j ≠ ℓ → downAt q ℓ j = q j := by
  intro j hj; simp [downAt, hj]

theorem A3_up_on [NeZero n] {q : Point n k} {ℓ : Fin k} : ∀ j, j ≠ ℓ → upAt q ℓ j = q j := by
  intro j hj; simp [upAt, hj]

theorem A3_down_succ {q : Point n k} {ℓ : Fin k} (h : 0 < (q ℓ : ℕ)) : IsSucc ℓ (downAt q ℓ) q :=
  ⟨by rw [A3_down_val]; omega, fun j hj => (A3_down_on j hj).symm⟩

theorem A3_up_succ [NeZero n] {q : Point n k} {ℓ : Fin k} (h : (q ℓ : ℕ) + 1 < n) :
    IsSucc ℓ q (upAt q ℓ) :=
  ⟨by rw [A3_up_val]; omega, fun j hj => A3_up_on j hj⟩

theorem A3_hz_plus [NeZero n] {P : PI n k} (hP : IsMonotonePI P)
    {f : Point n k → Point n k × Label} (hf : Monotone f) {q : Point n k} {ℓ : Fin k}
    (hrq : restrictSign P f q ℓ = 0) (h0 : 0 < (q ℓ : ℕ)) :
    ∀ x z, downAt q ℓ ≤ x → x ℓ = downAt q ℓ ℓ → IsSucc ℓ x z → 0 ≤ restrictSign P f z ℓ := by
  intro x z hx hxl hxz
  have hzl : (z ℓ : ℕ) = q ℓ := by
    have := hxz.1; have := congrArg Fin.val hxl; rw [A3_down_val] at this; omega
  apply A3_rs_nonneg hP hf (q := q)
  · intro j
    by_cases hj : j = ℓ
    · subst hj; rw [Fin.le_def]; omega
    · rw [hxz.2 j hj, ← A3_down_on (q := q) j hj]; exact hx j
  · rw [hrq]; omega
  · omega

theorem A3_hz_minus [NeZero n] {P : PI n k} (hP : IsMonotonePI P)
    {f : Point n k → Point n k × Label} (hf : Monotone f) {q : Point n k} {ℓ : Fin k}
    (hrq : restrictSign P f q ℓ = 0) (hn : (q ℓ : ℕ) + 1 < n) :
    ∀ x z, x ≤ upAt q ℓ → x ℓ = upAt q ℓ ℓ → IsSucc ℓ z x → restrictSign P f z ℓ ≤ 0 := by
  intro x z hx hxl hzx
  have hzl : (z ℓ : ℕ) = q ℓ := by
    have := hzx.1; have := congrArg Fin.val hxl; rw [A3_up_val] at this; omega
  apply A3_rs_nonpos hP hf (q := q)
  · intro j
    by_cases hj : j = ℓ
    · subst hj; rw [Fin.le_def]; omega
    · rw [← hzx.2 j hj, ← A3_up_on (q := q) j hj]; exact hx j
  · rw [hrq]; omega
  · omega

theorem gen_spec [NeZero n] {p : PI n k} (hp : IsMonotonePI p) (hs : IsSafePI p)
    (f : Point n k → Point n k × Label) (hf : Monotone f) (hr : Respects p f)
    (q : Point n k) (ℓ : Fin k) (hq : ¬ (p q ℓ).IsExact) :
    IsMonotonePI (gen p q ℓ (restrictSign p f q ℓ)) ∧
    IsSafePI (gen p q ℓ (restrictSign p f q ℓ)) ∧
    Dominates (gen p q ℓ (restrictSign p f q ℓ)) p ∧
    gen p q ℓ (restrictSign p f q ℓ) q ℓ = Sym.ofSign (restrictSign p f q ℓ) ∧
    Respects (gen p q ℓ (restrictSign p f q ℓ)) f := by
  have hrange := A3_rs_range p f q ℓ
  have hq3 : p q ℓ = .le ∨ p q ℓ = .ge ∨ p q ℓ = .none := by
    cases h : p q ℓ <;> simp_all [Sym.IsExact]
  have hrs_le : p q ℓ = .le → restrictSign p f q ℓ ≤ 0 := by
    intro h; simp only [restrictSign, restrictSignR, h]; omega
  have hrs_ge : p q ℓ = .ge → 0 ≤ restrictSign p f q ℓ := by
    intro h; simp only [restrictSign, restrictSignR, h]; omega
  have hrs_none : p q ℓ = .none → restrictSign p f q ℓ = sgnOf (f q) q ℓ := by
    intro h; simp only [restrictSign, restrictSignR, h]
  have hq_on : ∀ j, j ≠ ℓ → q j = q j := fun _ _ => rfl
  obtain hb | hb | hb : restrictSign p f q ℓ = 1 ∨ restrictSign p f q ℓ = -1 ∨
      restrictSign p f q ℓ = 0 := by omega
  ·
    have hq' : p q ℓ = .ge ∨ p q ℓ = .none := by
      rcases hq3 with e | e | e
      · have := hrs_le e; omega
      · exact Or.inl e
      · exact Or.inr e
    have hgen : gen p q ℓ 1 = genPlus p q ℓ := by simp [gen]
    rw [hb, hgen]
    refine ⟨genPlus_monotone hp hq', genPlus_safe hp hs hq', genPlus_dom hp hq', ?_, ?_⟩
    · rw [genPlus_at hp hq']; simp [Sym.ofSign]
    · apply genPlus_respects hp hs hq' f hf hr
      intro x z hqx hxl hxz
      have h1 := hxz.1; have h2 := congrArg Fin.val hxl
      apply A3_rs_nonneg hp hf (A3_le_of_succ hqx hxz)
      · rw [hb]; omega
      · omega
  ·
    have hq' : p q ℓ = .le ∨ p q ℓ = .none := by
      rcases hq3 with e | e | e
      · exact Or.inl e
      · have := hrs_ge e; omega
      · exact Or.inr e
    have hgen : gen p q ℓ (-1) = genMinus p q ℓ := by simp [gen]
    rw [hb, hgen]
    refine ⟨genMinus_monotone hp hq', genMinus_safe hp hs hq', genMinus_dom hp hq', ?_, ?_⟩
    · rw [genMinus_at hp hq']; simp [Sym.ofSign]
    · apply genMinus_respects hp hs hq' f hf hr
      intro x z hxq hxl hzx
      have h1 := hzx.1; have h2 := congrArg Fin.val hxl; have := (q ℓ).isLt
      apply A3_rs_nonpos hp hf (A3_le_of_succ' hxq hzx)
      · rw [hb]; omega
      · omega
  ·
    have hgen : gen p q ℓ 0 = genZero p q ℓ := by simp [gen]
    have hof : Sym.ofSign 0 = .zero := by simp [Sym.ofSign]
    rw [hb, hgen, hof]
    have hdon := A3_down_on (q := q) (ℓ := ℓ)
    have huon := A3_up_on (q := q) (ℓ := ℓ)
    have hdv := A3_down_val (q := q) (ℓ := ℓ)
    have huv := A3_up_val (q := q) (ℓ := ℓ)
    have hMlt := (MsP p (A3_line q ℓ) ℓ).isLt
    rcases hq3 with e | e | e
    ·
      obtain ⟨hqM, hJM⟩ := A3_L_le hp hs hq_on e
      rw [Fin.ext_iff] at hqM; rw [Fin.lt_def] at hJM
      have h0 : 0 < (q ℓ : ℕ) := by omega
      have hd : p (downAt q ℓ) ℓ = .ge ∨ p (downAt q ℓ) ℓ = .none :=
        A3_L_mid2 hp hdon (by rw [Fin.le_def]; omega) (by rw [Fin.lt_def]; omega)
      have c1 : 0 < (q ℓ : ℕ) ∧ p (downAt q ℓ) ℓ ≠ .pos :=
        ⟨h0, by rcases hd with h | h <;> rw [h] <;> decide⟩
      have c2 : ¬ ((q ℓ : ℕ) + 1 < n ∧ p (upAt q ℓ) ℓ ≠ .neg) := by
        rintro ⟨hn, hne⟩
        exact hne (A3_L_gt hp hs huon (by rw [Fin.lt_def]; omega))
      have hZ : genZero p q ℓ = genPlus p (downAt q ℓ) ℓ := by
        simp only [genZero, if_pos c1, if_neg c2]
      rw [hZ]
      refine ⟨genPlus_monotone hp hd, genPlus_safe hp hs hd, genPlus_dom hp hd, ?_, ?_⟩
      · rw [A3_plus_at_succ hs (A3_down_succ h0), e]; rfl
      · exact genPlus_respects hp hs hd f hf hr (A3_hz_plus hp hf hb h0)
    ·
      obtain ⟨hqJ, hJM⟩ := A3_L_ge hp hs hq_on e
      rw [Fin.ext_iff] at hqJ; rw [Fin.lt_def] at hJM
      have hn : (q ℓ : ℕ) + 1 < n := by omega
      have c1 : ¬ (0 < (q ℓ : ℕ) ∧ p (downAt q ℓ) ℓ ≠ .pos) := by
        rintro ⟨h0, hne⟩
        exact hne (A3_L_lt hp hs hdon (by rw [Fin.lt_def]; omega))
      have hu : p (upAt q ℓ) ℓ = .le ∨ p (upAt q ℓ) ℓ = .none :=
        A3_L_mid1 hp huon (by rw [Fin.lt_def]; omega) (by rw [Fin.le_def]; omega)
      have c2 : (q ℓ : ℕ) + 1 < n ∧ p (upAt q ℓ) ℓ ≠ .neg :=
        ⟨hn, by rcases hu with h | h <;> rw [h] <;> decide⟩
      have hZ : genZero p q ℓ = genMinus p (upAt q ℓ) ℓ := by
        simp only [genZero, if_neg c1, if_pos c2]
      rw [hZ]
      refine ⟨genMinus_monotone hp hu, genMinus_safe hp hs hu, genMinus_dom hp hu, ?_, ?_⟩
      · rw [A3_minus_at_pred hp hs (A3_up_succ hn), e]; rfl
      · exact genMinus_respects hp hs hu f hf hr (A3_hz_minus hp hf hb hn)
    ·
      obtain ⟨hJq, hqM⟩ := A3_L_none hp hs hq_on e
      rw [Fin.lt_def] at hJq hqM
      have h0 : 0 < (q ℓ : ℕ) := by omega
      have hn : (q ℓ : ℕ) + 1 < n := by omega
      have hd : p (downAt q ℓ) ℓ = .ge ∨ p (downAt q ℓ) ℓ = .none :=
        A3_L_mid2 hp hdon (by rw [Fin.le_def]; omega) (by rw [Fin.lt_def]; omega)
      have hu : p (upAt q ℓ) ℓ = .le ∨ p (upAt q ℓ) ℓ = .none :=
        A3_L_mid1 hp huon (by rw [Fin.lt_def]; omega) (by rw [Fin.le_def]; omega)
      have c1 : 0 < (q ℓ : ℕ) ∧ p (downAt q ℓ) ℓ ≠ .pos :=
        ⟨h0, by rcases hd with h | h <;> rw [h] <;> decide⟩
      have c2 : (q ℓ : ℕ) + 1 < n ∧ p (upAt q ℓ) ℓ ≠ .neg :=
        ⟨hn, by rcases hu with h | h <;> rw [h] <;> decide⟩
      have hZ : genZero p q ℓ = genMinus (genPlus p (downAt q ℓ) ℓ) (upAt q ℓ) ℓ := by
        simp only [genZero, if_pos c1, if_pos c2]
      rw [hZ]
      have hp1 : IsMonotonePI (genPlus p (downAt q ℓ) ℓ) := genPlus_monotone hp hd
      have hs1 : IsSafePI (genPlus p (downAt q ℓ) ℓ) := genPlus_safe hp hs hd
      have hr1 : Respects (genPlus p (downAt q ℓ) ℓ) f :=
        genPlus_respects hp hs hd f hf hr (A3_hz_plus hp hf hb h0)
      have hp1q : genPlus p (downAt q ℓ) ℓ q ℓ = .ge := by
        rw [A3_plus_at_succ hs (A3_down_succ h0), e]; rfl
      obtain ⟨hqJ1, hJM1⟩ := A3_L_ge hp1 hs1 hq_on hp1q
      rw [Fin.ext_iff] at hqJ1; rw [Fin.lt_def] at hJM1
      have hMlt1 := (MsP (genPlus p (downAt q ℓ) ℓ) (A3_line q ℓ) ℓ).isLt
      have hu1 : genPlus p (downAt q ℓ) ℓ (upAt q ℓ) ℓ = .le ∨
          genPlus p (downAt q ℓ) ℓ (upAt q ℓ) ℓ = .none :=
        A3_L_mid1 hp1 huon (by rw [Fin.lt_def]; omega) (by rw [Fin.le_def]; omega)
      have hrq1 : restrictSign (genPlus p (downAt q ℓ) ℓ) f q ℓ = 0 := by
        have := hrs_none e; rw [hb] at this
        simp only [restrictSign, restrictSignR, hp1q]; omega
      refine ⟨genMinus_monotone hp1 hu1, genMinus_safe hp1 hs1 hu1,
        dominates_trans (genMinus_dom hp1 hu1) (genPlus_dom hp hd), ?_, ?_⟩
      · rw [A3_minus_at_pred hp1 hs1 (A3_up_succ hn), hp1q]; rfl
      · exact genMinus_respects hp1 hs1 hu1 f hf hr1 (A3_hz_minus hp1 hf hrq1 hn)

end TarskiQuasiFPT.UpperBound.CLY

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound.CLY

variable {n k : ℕ}

theorem A4_holds_of_dom {a b : Sym} {d : ℤ} (h : a.Dom b) (hd : a.Holds d) : b.Holds d := by
  have h1 := h 1 (by norm_num) (by norm_num)
  have h0 := h 0 (by norm_num) (by norm_num)
  have hm := h (-1) (by norm_num) (by norm_num)
  cases a <;> cases b <;> simp_all [Sym.Holds]

theorem A4_ofSign_exact (d : ℤ) : (Sym.ofSign d).IsExact := by
  unfold Sym.ofSign Sym.IsExact
  split_ifs <;> simp

theorem A4_up_of {a : Sym} {d : ℤ} (he : a.IsExact) (hh : a.Holds d) (hd : 0 ≤ d) : a.IsUp := by
  rcases he with rfl | rfl | rfl <;> simp only [Sym.Holds] at hh <;>
    first | omega | simp [Sym.IsUp]

theorem A4_down_of {a : Sym} {d : ℤ} (he : a.IsExact) (hh : a.Holds d) (hd : d ≤ 0) :
    a.IsDown := by
  rcases he with rfl | rfl | rfl <;> simp only [Sym.Holds] at hh <;>
    first | omega | simp [Sym.IsDown]

theorem A4_label_pos {l : Label} (h : Label.pos ≤ l) : l = Label.pos := by
  cases l
  · exact absurd h (not_le.mpr Label.neg_lt_pos)
  · rfl

theorem A4_label_neg {l : Label} (h : l ≤ Label.neg) : l = Label.neg := by
  cases l
  · rfl
  · exact absurd h (not_le.mpr Label.neg_lt_pos)

theorem A4_updateCoords [NeZero n] (f : Point n k → Point n k × Label) (hf : Monotone f)
    (q : Point n k) (is : List (Fin k)) :
    ∀ p : PI n k, IsMonotonePI p → IsSafePI p → Respects p f →
      IsMonotonePI (updateCoords (f q) q p is) ∧ IsSafePI (updateCoords (f q) q p is) ∧
      Dominates (updateCoords (f q) q p is) p ∧ Respects (updateCoords (f q) q p is) f ∧
      ∀ i, (i ∈ is ∨ (p q i).IsExact) → (updateCoords (f q) q p is q i).IsExact := by
  induction is with
  | nil =>
    intro p hp hs hr
    refine ⟨hp, hs, dominates_refl p, hr, ?_⟩
    intro i hi
    rcases hi with hi | hi
    · simp at hi
    · exact hi
  | cons j is ih =>
    intro p hp hs hr

    have key : ∃ p1 : PI n k, updateCoords (f q) q p (j :: is) = updateCoords (f q) q p1 is ∧
        IsMonotonePI p1 ∧ IsSafePI p1 ∧ Dominates p1 p ∧ Respects p1 f ∧ (p1 q j).IsExact := by
      by_cases hj : (p q j).IsExact
      · refine ⟨p, ?_, hp, hs, dominates_refl p, hr, hj⟩
        simp [updateCoords, hj]
      · obtain ⟨h1, h2, h3, h4, h5⟩ := gen_spec hp hs f hf hr q j hj
        refine ⟨gen p q j (restrictSign p f q j), ?_, h1, h2, h3, h5, ?_⟩
        · simp [updateCoords, hj, restrictSign]
        · rw [h4]; exact A4_ofSign_exact _
    obtain ⟨p1, heq, hp1, hs1, hd1, hr1, hx1⟩ := key
    rw [heq]
    obtain ⟨a, b, c, d, e⟩ := ih p1 hp1 hs1 hr1
    refine ⟨a, b, dominates_trans c hd1, d, ?_⟩
    intro i hi
    apply e
    rcases hi with hi | hi
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inr hx1
      · exact Or.inl hi
    · right
      rw [Sym.eq_of_dom_exact (hd1 q i) hi]
      exact hi

theorem A4_update [NeZero n] (f : Point n k → Point n k × Label) (hf : Monotone f)
    (q : Point n k) (p : PI n k) (hp : IsMonotonePI p) (hs : IsSafePI p) (hr : Respects p f) :
    IsMonotonePI (update (f q) p q) ∧ IsSafePI (update (f q) p q) ∧
      Dominates (update (f q) p q) p ∧ Respects (update (f q) p q) f ∧
      ∀ i, (update (f q) p q q i).IsExact := by
  obtain ⟨a, b, c, d, e⟩ := A4_updateCoords f hf q (List.finRange k) p hp hs hr
  exact ⟨a, b, c, d, fun i => e i (Or.inl (List.mem_finRange i))⟩

theorem A4_answer [NeZero n] (p : PI n k) (q : Point n k) (g : Point n k → Point n k × Label)
    (hex : ∀ i, (p q i).IsExact) (hg : ∀ i, (p q i).Holds (((g q).1 i : ℤ) - (q i : ℤ)))
    (lab : Label) (hl : (g q).2 = lab) : answer p q lab = g q := by
  unfold answer
  refine Prod.ext ?_ (by simp [hl])
  funext i
  apply Fin.ext
  have hlt := ((g q).1 i).isLt
  simp only [stepPt]
  have h := hg i
  rcases hex i with he | he | he <;> rw [he] at h ⊢ <;> simp only [Sym.Holds, Sym.val] at h ⊢ <;>
    omega

theorem A4_labOf_mem (S : List (Point n k × Label))
    (hS : ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 → a.2 ≤ b.2) (y : Point n k × Label) (hy : y ∈ S) :
    labOf S y.1 = y.2 := by
  unfold labOf
  split_ifs with h
  · obtain ⟨z, hz, hz1, hz2⟩ := h
    have := hS z hz y hy hz1
    rw [hz2] at this
    exact (A4_label_pos this).symm
  · push Not at h
    cases hy2 : y.2
    · rfl
    · exact absurd hy2 (h y hy le_rfl)

theorem A4_labmono (f : Point n k → Point n k × Label) (hf : Monotone f)
    (S : List (Point n k × Label)) (hSf : ∀ y ∈ S, y.2 = (f y.1).2) :
    ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 → a.2 ≤ b.2 := by
  intro a ha b hb hab
  rw [hSf a ha, hSf b hb]
  exact (hf hab).2

def A4_Hyp (U : DecisionTree (Point n k) (Point n k × Label) (Point n k)) (p : PI n k)
    (S : List (Point n k × Label)) (B : ℕ) : Prop :=
  ∀ g : Point n k → Point n k × Label, IsSafe g →
    (∀ x i, (p x i).Holds (((g x).1 i : ℤ) - (x i : ℤ))) → (∀ y ∈ S, (g y.1).2 = y.2) →
      IsSolution g (U.eval g) ∧ U.queries g ≤ B

theorem A4_consistent_of_dom {p p' : PI n k} (hd : Dominates p' p)
    (g : Point n k → Point n k × Label) (hg : ∀ x i, (p' x i).Holds (((g x).1 i : ℤ) - (x i : ℤ))) :
    ∀ x i, (p x i).Holds (((g x).1 i : ℤ) - (x i : ℤ)) :=
  fun x i => A4_holds_of_dom (hd x i) (hg x i)

theorem A4_pick [NeZero n] (f : Point n k → Point n k × Label) (hf : Monotone f)
    (p : PI n k) (hp : IsMonotonePI p) (hr : Respects p f)
    (S : List (Point n k × Label)) (hSf : ∀ y ∈ S, y.2 = (f y.1).2)
    (x : Point n k) (hxS : (x, (f x).2) ∈ S) (hex : ∀ i, (p x i).IsExact)
    (g : Point n k → Point n k × Label)
    (hg : ∀ x i, (p x i).Holds (((g x).1 i : ℤ) - (x i : ℤ))) (hgl : ∀ y ∈ S, (g y.1).2 = y.2)
    (hsol : IsSolution g x) : IsSolution f (pick p S) := by
  classical
  unfold pick
  split_ifs with hc
  ·
    left
    obtain ⟨y, hy, hyJ, hyl⟩ := hc
    have hnz : ∀ i, p (JsP p allStar) i ≠ .pos ∧ p (JsP p allStar) i ≠ .neg := by
      intro i
      rcases JsP_sym hp allStar i rfl with h | h <;> rw [h] <;> simp
    refine ⟨fun i => ?_, ?_⟩
    · have h := hr _ hnz i
      have hs : 0 ≤ sgnAt f (JsP p allStar) i := by
        rcases JsP_sym hp allStar i rfl with h' | h' <;> rw [h'] at h <;>
          simp only [Sym.Holds] at h <;> omega
      unfold sgnAt sgnOf at hs
      rw [Int.sign_nonneg_iff] at hs
      rw [Fin.le_def]; omega
    · have h1 := (hf hyJ).2
      rw [← hSf y hy, hyl] at h1
      exact A4_label_pos h1
  · rcases hsol with hpos | hneg
    · exfalso
      apply hc
      have hpost : IsPost p allStar x := by
        refine ⟨fun i a h => by simp [allStar] at h, fun i _ => ?_⟩
        apply A4_up_of (hex i) (hg x i)
        have := hpos.1 i
        rw [Fin.le_def] at this
        omega
      have hxJ := le_JsP hpost
      have hl := hgl _ hxS
      simp only at hl
      have hfx : (f x).2 = Label.pos := by rw [← hl]; exact hpos.2
      exact ⟨(x, (f x).2), hxS, hxJ, hfx⟩
    · right
      have hpre : IsPre p allStar x := by
        refine ⟨fun i a h => by simp [allStar] at h, fun i _ => ?_⟩
        apply A4_down_of (hex i) (hg x i)
        have := hneg.1 i
        rw [Fin.le_def] at this
        omega
      have hMx := MsP_le hpre
      have hnz : ∀ i, p (MsP p allStar) i ≠ .pos ∧ p (MsP p allStar) i ≠ .neg := by
        intro i
        rcases MsP_sym hp allStar i rfl with h | h <;> rw [h] <;> simp
      refine ⟨fun i => ?_, ?_⟩
      · have h := hr _ hnz i
        have hs : sgnAt f (MsP p allStar) i ≤ 0 := by
          rcases MsP_sym hp allStar i rfl with h' | h' <;> rw [h'] at h <;>
            simp only [Sym.Holds] at h <;> omega
        unfold sgnAt sgnOf at hs
        rw [Int.sign_nonpos_iff] at hs
        rw [Fin.le_def]; omega
      · have hl := hgl _ hxS
        simp only at hl
        have hfx : (f x).2 = Label.neg := by rw [← hl]; exact hneg.2
        have h1 := (hf hMx).2
        rw [hfx] at h1
        exact A4_label_neg h1

theorem A4_main [NeZero n] (f : Point n k → Point n k × Label) (hf : Monotone f) :
    ∀ (U : DecisionTree (Point n k) (Point n k × Label) (Point n k)) (p : PI n k)
      (S : List (Point n k × Label)) (B : ℕ),
      IsMonotonePI p → IsSafePI p → Respects p f → (∀ y ∈ S, y.2 = (f y.1).2) →
      A4_Hyp U p S B →
      IsSolution f ((sim U p S).eval f) ∧ (sim U p S).queries f ≤ B + 1 := by
  intro U
  induction U with
  | leaf x =>
    intro p S B hp hs hr hSf hH
    obtain ⟨hp', hs', hd', hr', hex'⟩ := A4_update f hf x p hp hs hr
    set p' := update (f x) p x with hp'def
    set S' := (x, (f x).2) :: S with hS'def
    have hSf' : ∀ y ∈ S', y.2 = (f y.1).2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact hSf y hy
    have hmono := A4_labmono f hf S' hSf'
    obtain ⟨g, hgs, hgh, hgl⟩ := exists_safe hp' hs' S' hmono
    have hgl' : ∀ y ∈ S', (g y.1).2 = y.2 := fun y hy => by rw [hgl]; exact A4_labOf_mem S' hmono y hy
    have hsol : IsSolution g x := by
      have := (hH g hgs (A4_consistent_of_dom hd' g hgh)
        (fun y hy => hgl' y (List.mem_cons_of_mem _ hy))).1
      simpa [DecisionTree.eval] using this
    refine ⟨?_, ?_⟩
    · show IsSolution f (pick p' S')
      exact A4_pick f hf p' hp' hr' S' hSf' x List.mem_cons_self hex' g hgh hgl' hsol
    · show 1 + 0 ≤ B + 1
      omega
  | node q next ih =>
    intro p S B hp hs hr hSf hH
    obtain ⟨hp', hs', hd', hr', hex'⟩ := A4_update f hf q p hp hs hr
    set p' := update (f q) p q with hp'def
    set S' := (q, (f q).2) :: S with hS'def
    have hSf' : ∀ y ∈ S', y.2 = (f y.1).2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact hSf y hy
    have hmono := A4_labmono f hf S' hSf'
    set a := answer p' q (f q).2 with hadef

    have hcons : ∀ g : Point n k → Point n k × Label, IsSafe g →
        (∀ x i, (p' x i).Holds (((g x).1 i : ℤ) - (x i : ℤ))) → (∀ y ∈ S', (g y.1).2 = y.2) →
        g q = a ∧ IsSolution g ((next a).eval g) ∧ (next a).queries g + 1 ≤ B := by
      intro g hg hgh hgl
      have hq : g q = a := by
        rw [hadef]
        exact (A4_answer p' q g hex' (hgh q) (f q).2 (hgl _ List.mem_cons_self)).symm
      have := hH g hg (A4_consistent_of_dom hd' g hgh)
        (fun y hy => hgl y (List.mem_cons_of_mem _ hy))
      simp only [DecisionTree.eval, DecisionTree.queries, hq] at this
      exact ⟨hq, this.1, by omega⟩
    obtain ⟨g0, hg0s, hg0h, hg0l⟩ := exists_safe hp' hs' S' hmono
    have hg0l' : ∀ y ∈ S', (g0 y.1).2 = y.2 := fun y hy => by
      rw [hg0l]; exact A4_labOf_mem S' hmono y hy
    have hB : 1 ≤ B := by
      have := (hcons g0 hg0s hg0h hg0l').2.2
      omega
    have hH' : A4_Hyp (next a) p' S' (B - 1) := by
      intro g hg hgh hgl
      obtain ⟨-, h1, h2⟩ := hcons g hg hgh hgl
      exact ⟨h1, by omega⟩
    have := ih a p' S' (B - 1) hp' hs' hr' hSf' hH'
    refine ⟨?_, ?_⟩
    · show IsSolution f ((sim (next (answer (update (f q) p q) q (f q).2)) (update (f q) p q)
        ((q, (f q).2) :: S)).eval f)
      exact this.1
    · have h2 : (sim (next a) p' S').queries f ≤ B - 1 + 1 := this.2
      show 1 + (sim (next a) p' S').queries f ≤ B + 1
      omega

theorem A4_triv_sol (hsub : ∀ a b : Point n k, a = b) (f : Point n k → Point n k × Label)
    (x : Point n k) : IsSolution f x := by
  have h := hsub (f x).1 x
  cases hl : (f x).2
  · exact Or.inr ⟨le_of_eq h, hl⟩
  · exact Or.inl ⟨le_of_eq h.symm, hl⟩

theorem tarskiStar_of_safe_main {n k : ℕ} (B : ℕ)
    (hU : ∃ U : DecisionTree (Point n k) (Point n k × Label) (Point n k),
      ∀ g : Point n k → Point n k × Label, IsSafe g → IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ T : DecisionTree (Point n k) (Point n k × Label) (Point n k),
      ∀ f : Point n k → Point n k × Label, Monotone f →
        IsSolution f (T.eval f) ∧ T.queries f ≤ B + 1 := by
  obtain ⟨U, hU⟩ := hU

  have x0 : Point n k := by
    cases U with
    | leaf x => exact x
    | node x _ => exact x
  by_cases hsub : ∀ a b : Point n k, a = b
  · refine ⟨.leaf x0, fun f _ => ⟨A4_triv_sol hsub f x0, by simp [DecisionTree.queries]⟩⟩
  · have hn : 2 ≤ n := by
      by_contra hlt
      apply hsub
      intro a b
      funext i
      have := (x0 i).isLt
      have h1 := (a i).isLt
      have h2 := (b i).isLt
      apply Fin.ext
      omega
    have : NeZero n := ⟨by omega⟩
    refine ⟨sim U p0 [], fun f hf => ?_⟩
    apply A4_main f hf U p0 [] B p0_monotone p0_safe (p0_respects f) (by simp)
    intro g hg _ _
    exact hU g hg

end TarskiQuasiFPT.UpperBound.CLY

open QAlgorithms TarskiQuasiFPT.UpperBound in
theorem solution {n k : ℕ} (B : ℕ)
    (hU : ∃ U : DecisionTree (Point n k) (Point n k × Label) (Point n k),
      ∀ g : Point n k → Point n k × Label, IsSafe g → IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ T : DecisionTree (Point n k) (Point n k × Label) (Point n k),
      ∀ f : Point n k → Point n k × Label, Monotone f →
        IsSolution f (T.eval f) ∧ T.queries f ≤ B + 1 :=
  TarskiQuasiFPT.UpperBound.CLY.tarskiStar_of_safe_main B hU
