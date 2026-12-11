-- Prove2me | Definitions.hex_03.hex_0e.Def_SQChunk039
-- name    : SQChunk039
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:33:21.119656+00:00
-- url     : https://prove2.me/theorems/030e0745-1c20-5465-87fc-f8b48c3cf70e
-- title:
--   SquareExp chunk 039
-- statement:
--   SquareExp chunk 039, the next block in the tensor-spectrum multiplicative theory: price-space, routing, spectrum-extension and spectral-placement constructions with their comparison estimates, following the established staged handoff under handoffs/squareexp. Formalization note: staged handoff, sandbox lake build OK wall 30.7s; the chunk imports its declared predecessors Def_SQChunk003/009/015/016/034/035/037/038.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_39.lean (gate run119).

import Definitions.hex_7a.hex_b2.Def_SQChunk003
import Definitions.hex_05.hex_a4.Def_SQChunk009
import Definitions.hex_a4.hex_b5.Def_SQChunk015
import Definitions.hex_89.hex_6b.Def_SQChunk016
import Definitions.hex_1c.hex_60.Def_SQChunk034
import Definitions.hex_42.hex_73.Def_SQChunk035
import Definitions.hex_27.hex_68.Def_SQChunk037
import Definitions.hex_a2.hex_bb.Def_SQChunk038
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.GroupAction.Basic

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Prices.Finite -/
/-!
# Price determination at geodesic sites

An extension adds duplicate sites with upper bounds on every evaluation.
The prescribed endpoint inequalities and Busemann convexity identify
these duplicates up to distance zero.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S T U V : Type} [Field K]
  [Fintype S] [Fintype T] [Fintype U] [Fintype V]
  [DecidableEq S] [DecidableEq T] [DecidableEq U] [DecidableEq V]

private theorem place_prod {I : Type*} (f : S → T) (X : I → Tensor K S) (w : List I) :
    place f (w.map X).prod = (w.map (fun i => place f (X i))).prod := by
  induction w with
  | nil => exact place_one f
  | cons i w ih => rw [List.map_cons, List.prod_cons, place_mul, ih]; rfl

variable [Nonempty S]

/-- Additional old sites do not change closure tests on the marked ones. -/
theorem enlarge_base {I : Type*} (f : Tensor K (S ⊕ V) →+* ℝ) (hf : Monotone f)
    (X : I → Tensor K (S ⊕ U)) (p : I → ℝ)
    (ht : ∀ w : List I, ∀ B, pad U B ≤ (w.map X).prod → f (pad V B) ≤ (w.map p).prod) :
    ∃ g : Tensor K ((S ⊕ V) ⊕ U) →+* ℝ, Monotone g ∧
      (∀ B, g (pad U B) = f B) ∧ ∀ i, g (place (Sum.map Sum.inl id) (X i)) ≤ p i := by
  apply (extension_iff f hf (fun i => place (Sum.map Sum.inl id) (X i)) p).mpr
  intro w B hB
  rw [← place_prod] at hB
  obtain ⟨C, hC, hX⟩ := close_extra hB
  exact (hf hC).trans (ht w C hX)

theorem place_sum_inl (x : S → T) (z : U → T) (A : Tensor K S) :
    place (Sum.elim x z) (pad U A) = place x A := by
  rw [← place_inl, ← place_comp]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! # Geodesic determination on finite placements -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S T U V : Type} [Field K]
  [Fintype S] [Fintype T] [Fintype U] [Fintype V]
  [DecidableEq S] [DecidableEq T] [DecidableEq U] [DecidableEq V]
  [Nonempty S] [Nonempty T] [Nonempty V]

/-- Compare possibly repeated finite markings by their prices. -/
def Agree (P : Tensor K V → ℝ) (Q : Tensor K T → ℝ) (x : S → V) (y : S → T) : Prop :=
  ∀ A, P (place x A) = Q (place y A)

def gap (P : Tensor K S → ℝ) (a b : S) : ℝ := P (wire K a b 2)

def AtFraction (P : Tensor K S → ℝ) (a x b : S) (t : ℝ) : Prop :=
  gap P a x = t * gap P a b ∧ gap P x b = (1 - t) * gap P a b

omit [Nonempty S] [Nonempty T] [Nonempty V] in
theorem Agree.gap {P : Tensor K V → ℝ} {Q : Tensor K T → ℝ} {x : S → V} {y : S → T}
    (h : Agree P Q x y) (a b : S) : gap P (x a) (x b) = gap Q (y a) (y b) := by
  simpa only [Tensor.gap, place_wire] using h (wire K a b 2)

omit [Nonempty S] [Nonempty T] [Nonempty V] in
theorem Agree.comp {P : Tensor K V → ℝ} {Q : Tensor K T → ℝ} {x : S → V} {y : S → T}
    (h : Agree P Q x y) (e : U → S) : Agree P Q (x ∘ e) (y ∘ e) := by
  intro A
  rw [place_comp, place_comp, h]

/-- An upper bound on prices stable under products and restrictions. -/
structure Cap (P : Tensor K S → ℝ) : Prop where
  unit : P 1 = 0
  nonneg : ∀ A, 0 ≤ P A
  mono : Monotone P
  sub : ∀ A B, P (A * B) ≤ P A + P B

omit [DecidableEq S] in
theorem cap_ordinary {P : Tensor K S → ℝ} {D : ℝ} (h : P ∈ ordinary K S D) : Cap P := by
  obtain ⟨d, hd, f, hf, rfl⟩ := h
  have hi := values_nonneg hd.1 hf
  have hz : values d f 0 = 0 := by simp [values]
  refine ⟨by simp [values], hi, ?_, ?_⟩
  · intro A B h
    by_cases ha : A = 0
    · rw [ha, hz]
      exact hi B
    have hl := Real.log_le_log (zero_lt_one.trans_le (value_one_le hf ha)) (hf h)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (Real.log_nonneg (by norm_num))) hd.1
  · intro A B
    by_cases ha : A = 0
    · rw [ha, zero_mul, hz, zero_add]; exact hi _
    by_cases hb : B = 0
    · rw [hb, mul_zero, hz, add_zero]; exact hi _
    unfold values
    rw [map_mul, Real.log_mul (zero_lt_one.trans_le (value_one_le hf ha)).ne'
      (zero_lt_one.trans_le (value_one_le hf hb)).ne', add_div, mul_add]

omit [Nonempty S] [Nonempty T] in
theorem Cap.place {P : Tensor K T → ℝ} (h : Cap P) (x : S → T) : Cap (P ∘ Tensor.place x) where
  unit := by rw [Function.comp_apply, place_one, h.unit]
  nonneg _ := h.nonneg _
  mono := h.mono.comp (place_mono x)
  sub A B := by simp only [Function.comp_apply, place_mul]; exact h.sub _ _

omit [DecidableEq S] [Nonempty S] in
theorem Cap.weighted {J : Type*} [Fintype J] {P : J → Tensor K S → ℝ}
    (h : ∀ j, Cap (P j)) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    Cap (fun A => ∑ j, w j * P j A) where
  unit := by simp [(h _).unit]
  nonneg A := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) ((h j).nonneg A)
  mono := fun _ _ hab => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((h j).mono hab) (hw j)
  sub A B := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left ((h j).sub A B) (hw j)).trans_eq
      (mul_add _ _ _)

omit [DecidableEq S] in
private theorem values_le {d : ℝ} (hd : 0 < d) {f : Tensor K S →+* ℝ} (hf : Monotone f)
    (A : Tensor K S) {r : ℝ} (hr : 0 ≤ r) : values d f A ≤ r ↔ f A ≤ (2 : ℝ) ^ (r / d) := by
  by_cases h : A = 0
  · simp [values, h, hr, Real.rpow_nonneg]
  have hp := zero_lt_one.trans_le (value_one_le hf h)
  have ht : 0 < (2 : ℝ) := by norm_num
  rw [values, mul_comm d, ← le_div_iff₀ hd, div_le_iff₀ (Real.log_pos (by norm_num)),
    ← Real.log_rpow ht, Real.log_le_log_iff hp (Real.rpow_pos_of_pos ht _)]

/-- A submean inequality propagates whenever the two endpoint wire
bounds force the prescribed positions on their geodesics. -/
theorem Cap.geodesic_le {D : ℝ} {P : Tensor K V → ℝ} (hP : P ∈ ordinary K V D)
    {Q : Tensor K (S ⊕ U) → ℝ} (hQ : Cap Q) (x : S → V) (p : U → V)
    (h : ∀ A, P (Tensor.place x A) ≤ Q (pad U A))
    (he : ∀ u, ∃ a b t, AtFraction P (x a) (p u) (x b) t ∧
      gap Q (.inl a) (.inr u) ≤ gap P (x a) (p u) ∧
      gap Q (.inr u) (.inl b) ≤ gap P (p u) (x b)) :
    ∀ A, P (Tensor.place (Sum.elim x p) A) ≤ Q A := by
  obtain ⟨d, hd, f, hf, rfl⟩ := hP
  rcases hd.1.eq_or_lt with rfl | hd
  · exact fun A => by simpa [values] using hQ.nonneg A
  let e := Sum.elim x id
  have es : Function.Surjective e := fun v => ⟨.inr v, rfl⟩
  let f' := f.comp (group e es)
  have hf' : Monotone f' := hf.comp (group_mono e es)
  let v (A : Tensor K (S ⊕ U)) := (2 : ℝ) ^ (Q A / d)
  have prod (w : List (Tensor K (S ⊕ U))) : v w.prod ≤ (w.map v).prod := by
    induction w with
    | nil => simp [v, hQ.unit]
    | cons A w ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (show 0 ≤ v A by unfold v; positivity))
      unfold v
      rw [← Real.rpow_add (by norm_num), ← add_div]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (hQ.sub _ _) hd.le)
  obtain ⟨k, hk, ek, hkp⟩ := enlarge_base f' hf' id v (fun w A ha => by
    rw [List.map_id] at ha
    change f (Tensor.place (Sum.elim x id) (pad V A)) ≤ _
    rw [place_sum_inl]
    exact ((values_le hd hf _ (hQ.nonneg _)).mp ((h A).trans (hQ.mono ha))).trans (prod w))
  let L : S ⊕ U → (S ⊕ V) ⊕ U := Sum.inl ∘ Sum.map id p
  let R : S ⊕ U → (S ⊕ V) ⊕ U := Sum.map Sum.inl id
  have left (A : Tensor K (S ⊕ U)) : k (Tensor.place L A) = f (Tensor.place (Sum.elim x p) A) := by
    rw [show L = Sum.inl ∘ Sum.map id p from rfl, place_comp, place_inl, ek]
    change f (Tensor.place e (Tensor.place (Sum.map id p) A)) = _
    rw [← place_comp, show e ∘ Sum.map id p = Sum.elim x p by funext i; cases i <;> rfl]
  have dl (i j) : dist k (L i) (L j) = dist f (Sum.elim x p i) (Sum.elim x p j) := by
    unfold dist
    rw [← place_wire L, left, place_wire]
  have right (A : Tensor K (S ⊕ U)) : values d k (Tensor.place R A) ≤ Q A :=
    (values_le hd hk _ (hQ.nonneg _)).mpr (hkp A)
  have dr (i j) : d * dist k (R i) (R j) ≤ gap Q i j := by
    have H := right (wire K i j 2)
    rw [place_wire] at H
    exact H
  have same : ∀ i, dist k (L i) (R i) = 0 := by
    rintro (s | u)
    · exact dist_self _ _
    obtain ⟨a, b, t, hp, hq, hq'⟩ := he u
    have key {z w u : ℝ} (h : d * z = u * (d * w)) : z = u * w := by
      rw [mul_left_comm u] at h
      exact mul_left_cancel₀ hd.ne' h
    have hm : Between f (x a) (p u) (x b) t := ⟨key hp.1, key hp.2⟩
    have hx : Between k (L (.inl a)) (L (.inr u)) (L (.inl b)) t := by
      simpa only [Between, dl, Sum.elim_inl, Sum.elim_inr] using hm
    have hy : Between k (L (.inl a)) (R (.inr u)) (L (.inl b)) t := by
      apply between_of_le k hk
      · rw [dl]
        have hh : d * _ ≤ d * dist f (x a) (p u) := (dr (.inl a) (.inr u)).trans hq
        exact (le_of_mul_le_mul_left hh hd).trans_eq hm.1
      · rw [dl]
        have hh : d * _ ≤ d * dist f (p u) (x b) := (dr (.inr u) (.inl b)).trans hq'
        exact (le_of_mul_le_mul_left hh hd).trans_eq hm.2
    have H := busemann k hk hx.1 hx.2 hy.1 hy.2
    rw [dist_self, dist_self, mul_zero, mul_zero, add_zero] at H
    exact le_antisymm H (dist_nonneg _ hk _ _)
  intro A
  unfold values
  rw [← left, price_place_eq k hk L R same]
  exact right A

private theorem determine_le {D E : ℝ} {P : Tensor K V → ℝ} {Q : Tensor K T → ℝ}
    (hP : P ∈ ordinary K V D) (hQ : Q ∈ ordinary K T E)
    {x : S → V} {y : S → T} (h : Agree P Q x y)
    (p : U → V) (q : U → T) (a b : U → S) (t : U → ℝ)
    (hp : ∀ i, AtFraction P (x (a i)) (p i) (x (b i)) (t i))
    (hq : ∀ i, AtFraction Q (y (a i)) (q i) (y (b i)) (t i))
    (A : Tensor K (S ⊕ U)) : P (place (Sum.elim x p) A) ≤ Q (place (Sum.elim y q) A) := by
  apply Cap.geodesic_le hP ((cap_ordinary hQ).place (Sum.elim y q)) x p
  · intro B
    rw [Function.comp_apply, place_sum_inl, h]
  · intro i
    refine ⟨a i, b i, t i, hp i, ?_, ?_⟩
    · rw [gap, Function.comp_apply, place_wire]
      exact ((hq i).1.trans ((congrArg _ (h.gap _ _).symm).trans (hp i).1.symm)).le
    · rw [gap, Function.comp_apply, place_wire]
      exact ((hq i).2.trans ((congrArg _ (h.gap _ _).symm).trans (hp i).2.symm)).le

/-- The scales may differ, and the old sites need not exhaust either ambient
placement. Intermediate points can be added at different parameters. -/
theorem Agree.extend {D E : ℝ} {P : Tensor K V → ℝ} {Q : Tensor K T → ℝ}
    {x : S → V} {y : S → T} (h : Agree P Q x y)
    (hP : P ∈ ordinary K V D) (hQ : Q ∈ ordinary K T E)
    (p : U → V) (q : U → T) (a b : U → S) (t : U → ℝ)
    (hp : ∀ i, AtFraction P (x (a i)) (p i) (x (b i)) (t i))
    (hq : ∀ i, AtFraction Q (y (a i)) (q i) (y (b i)) (t i)) :
    Agree P Q (Sum.elim x p) (Sum.elim y q) := fun A =>
  le_antisymm (determine_le hP hQ h p q a b t hp hq A)
    (determine_le hQ hP (fun B => (h B).symm) q p a b t hq hp A)

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! # Evaluations of finite geodesic expressions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Tensor

variable {K S T V : Type} [Field K] [Fintype T] [DecidableEq T]

/-- A consistent evaluation at the sites named by e, restricted to one
term and all its subterms. -/
def Fits (P : Tensor K T → ℝ) (e : Term S → T) : Term S → Prop
  | .mark _ => True
  | .seg u a b => Fits P e a ∧ Fits P e b ∧ AtFraction P (e a) (e (.seg u a b)) (e b) u

theorem closed_fits (e : Term S → T) (a : Term S) :
    IsClosed {P : Tensor K T → ℝ | Fits P e a} := by
  induction a with
  | mark => exact isClosed_univ
  | seg u a b ha hb =>
    have h (i j : T) : Continuous (fun P : Tensor K T → ℝ => gap P i j) :=
      continuous_apply (wire K i j 2)
    exact ha.inter (hb.inter ((isClosed_eq (h _ _) (continuous_const.mul (h _ _))).inter
      (isClosed_eq (h _ _) (continuous_const.mul (h _ _)))))

variable [Fintype V] [DecidableEq V] [Nonempty T] [Nonempty V]
variable {P : Tensor K T → ℝ} {Q : Tensor K V → ℝ} {D E : ℝ}
    {p : Term S → T} {q : Term S → V}

private def snoc {X Y : Type} (x : X → Y) (z : Y) : X ⊕ Unit → Y := Sum.elim x (fun _ => z)

private theorem append_term (hP : P ∈ ordinary K T D) (hQ : Q ∈ ordinary K V E)
    (a : Term S) (hp : Fits P p a) (hq : Fits Q q a) :
    ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (x : X → T) (y : X → V)
      (m : S → X), (∀ i, x (m i) = p (.mark i)) → (∀ i, y (m i) = q (.mark i)) →
      Agree P Q x y → Agree P Q (snoc x (p a)) (snoc y (q a)) := by
  induction a with
  | mark i =>
    intro X _ _ _ x y m hx hy h
    let e := snoc id (m i)
    have he : x ∘ e = snoc x (p (.mark i)) := by
      funext z; cases z
      · rfl
      · exact hx i
    have he' : y ∘ e = snoc y (q (.mark i)) := by
      funext z; cases z
      · rfl
      · exact hy i
    rw [← he, ← he']
    exact h.comp e
  | seg u a b ha hb =>
    intro X _ _ _ x y m hx hy h
    have ha' := ha hp.1 hq.1 x y m hx hy h
    have hb' := hb hp.2.1 hq.2.1 _ _ (Sum.inl ∘ m) hx hy ha'
    have hc := hb'.extend hP hQ (fun _ : Unit => p (.seg u a b)) (fun _ => q (.seg u a b))
      (fun _ => .inl (.inr ())) (fun _ => .inr ()) (fun _ => u.val)
      (fun _ => hp.2.2) (fun _ => hq.2.2)
    let e : X ⊕ Unit → ((X ⊕ Unit) ⊕ Unit) ⊕ Unit := Sum.map (Sum.inl ∘ Sum.inl) id
    have project {W : Type} (z : X → W) (a b c : W) :
        snoc (snoc (snoc z a) b) c ∘ e = snoc z c := by funext i; cases i <;> rfl
    have hc' := hc.comp e
    change Agree P Q (snoc (snoc (snoc x (p a)) (p b)) _ ∘ e)
      (snoc (snoc (snoc y (q a)) (q b)) _ ∘ e) at hc'
    rwa [project, project] at hc'

theorem terms_determine [Fintype S] [DecidableEq S] [Nonempty S]
    (hP : P ∈ ordinary K T D) (hQ : Q ∈ ordinary K V E) (a b : Term S)
    (hpa : Fits P p a) (hpb : Fits P p b) (hqa : Fits Q q a) (hqb : Fits Q q b)
    (h : Agree P Q (p ∘ Term.mark) (q ∘ Term.mark)) :
    gap P (p a) (p b) = gap Q (q a) (q b) := by
  have ha := append_term hP hQ a hpa hqa _ _ id (fun _ => rfl) (fun _ => rfl) h
  have hb := append_term hP hQ b hpb hqb _ _ Sum.inl (fun _ => rfl) (fun _ => rfl) ha
  exact hb.gap (.inl (.inr ())) (.inr ())

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Uniform finite tests for geodesic distances

On a compact set of enlarged prices, pairs with a prescribed discrepancy
in a term distance are compact. Some old tensor separates each such
pair, so finitely many old tensors suffice with positive tolerance.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Tensor Set

private theorem finite_observations {X I J : Type*} [TopologicalSpace X] [Finite J]
    {s : Set X} (hs : IsCompact s) (f : I → X → ℝ) (g : J → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j))
    (he : ∀ x ∈ s, ∀ y ∈ s, (∀ i, f i x = f i y) → ∀ j, g j x = g j y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset I, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, ∀ y ∈ s,
      (∀ i ∈ t, |f i x - f i y| ≤ δ) → ∀ j, |g j x - g j y| ≤ ε := by
  classical
  let bad := s ×ˢ s ∩ {z : X × X | ∃ j, ε ≤ |g j z.1 - g j z.2|}
  have hc : IsCompact bad := by
    apply (hs.prod hs).inter_right
    rw [ofPred_exists]
    exact isClosed_iUnion_of_finite fun j => isClosed_le continuous_const
      (((hg j).comp continuous_fst).sub ((hg j).comp continuous_snd)).abs
  let U (i : I) := {z : X × X | f i z.1 ≠ f i z.2}
  have hu (i : I) : IsOpen (U i) :=
    isOpen_ne_fun ((hf i).comp continuous_fst) ((hf i).comp continuous_snd)
  have hcover : bad ⊆ ⋃ i, U i := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, j, h⟩
    apply mem_iUnion.mpr
    exact not_forall.mp fun hxy => hε.not_ge (by simpa [he x hx y hy hxy j] using h)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hu hcover
  by_cases hn : bad.Nonempty
  swap
  · exact ⟨∅, 1, zero_lt_one, fun x hx y hy _ j =>
      le_of_not_gt fun h => hn ⟨(x, y), ⟨hx, hy⟩, j, h.le⟩⟩
  let d (z : X × X) := ∑ i ∈ t, |f i z.1 - f i z.2|
  have hd : Continuous d := continuous_finsetSum _ fun i _ =>
    (((hf i).comp continuous_fst).sub ((hf i).comp continuous_snd)).abs
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn hn hd.continuousOn
  obtain ⟨i, hi, hneq⟩ := mem_iUnion₂.mp (ht hz)
  have hd0 : 0 < d z := Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, hi, abs_pos.mpr (sub_ne_zero.mpr hneq)⟩
  let δ := d z / ((t.card : ℝ) + 1)
  have hδ : 0 < δ := div_pos hd0 (by positivity)
  refine ⟨t, δ, hδ, fun x hx y hy hxy j => le_of_not_gt fun h => ?_⟩
  have h₁ : d z ≤ d (x, y) := hmin ⟨⟨hx, hy⟩, j, h.le⟩
  have h₂ : d (x, y) ≤ (t.card : ℝ) * δ := by
    simpa [d, nsmul_eq_mul] using Finset.sum_le_sum hxy
  have e : δ * ((t.card : ℝ) + 1) = d z := div_mul_cancel₀ _ (by positivity)
  linarith

variable {K S T : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype T] [DecidableEq T] [Nonempty T]

private theorem finite_price_tests (w : Finset (Term S)) (e : Term S → T) (D : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset (Tensor K S), ∃ δ : ℝ, 0 < δ ∧
      ∀ P ∈ ordinary K T D, ∀ Q ∈ ordinary K T D,
        (∀ a ∈ w, Fits P e a) → (∀ a ∈ w, Fits Q e a) →
        (∀ A ∈ s, |P (place (e ∘ Term.mark) A) - Q (place (e ∘ Term.mark) A)| ≤ δ) →
        ∀ a ∈ w, ∀ b ∈ w, |gap P (e a) (e b) ^ 2 - gap Q (e a) (e b) ^ 2| ≤ ε := by
  let s := ordinary K T D ∩ {P | ∀ a ∈ w, Fits P e a}
  have hs : IsCompact s := by
    apply (compact_ordinary _).inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ => closed_fits e a
  let f (A : Tensor K S) (P : Tensor K T → ℝ) := P (place (e ∘ Term.mark) A)
  let g (i : w × w) (P : Tensor K T → ℝ) := gap P (e i.1.val) (e i.2.val) ^ 2
  obtain ⟨q, δ, hδ, h⟩ := finite_observations hs f g
    (fun A => continuous_apply _) (fun i => (continuous_apply _).pow 2)
    (fun P hP Q hQ h (i : w × w) => congrArg (fun z : ℝ => z ^ 2)
      (terms_determine hP.1 hQ.1 _ _ (hP.2 _ i.1.2) (hP.2 _ i.2.2)
        (hQ.2 _ i.1.2) (hQ.2 _ i.2.2) h)) he
  exact ⟨q, δ, hδ, fun P hP Q hQ h₁ h₂ h₃ a ha b hb =>
    h P ⟨hP, h₁⟩ Q ⟨hQ, h₂⟩ h₃ (⟨a, ha⟩, ⟨b, hb⟩)⟩

open Classical in
def Term.subterms {G : Type} : Term G → Finset (Term G)
  | .mark i => {.mark i}
  | .seg u a b => insert (.seg u a b) (a.subterms ∪ b.subterms)

theorem Term.mem_subterms {G : Type} (a : Term G) : a ∈ a.subterms := by
  classical
  cases a <;> simp [subterms]

section Metric
variable {Y : Type*} [MetricSpace Y] (C : Comparison Y) (x : S → Y)

omit [Fintype S] [DecidableEq S] [Nonempty S] in
private theorem eval_bound {D : ℝ} (hD : 0 ≤ D) (z : Y) (hx : ∀ i, dist (x i) z ≤ D)
    (a : Term S) : dist (a.eval C x) z ≤ D := by
  induction a with
  | mark => exact hx _
  | seg u a b ha hb =>
    apply (sq_le_sq₀ _root_.dist_nonneg hD).mp
    have h := C.along u (a.eval C x) (b.eval C x) z
    have ht := sub_nonneg.mpr u.2.2
    have h₁ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ _root_.dist_nonneg hD).mpr ha) ht
    have h₂ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ _root_.dist_nonneg hD).mpr hb) u.2.1
    have h₃ := mul_nonneg (mul_nonneg u.2.1 ht) (sq_nonneg (dist (a.eval C x) (b.eval C x)))
    change dist (C.seg _ _ _) _ ^ 2 ≤ _
    linarith only [h, h₁, h₂, h₃]

omit [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty T] in
private theorem fits_of_eval (P : Tensor K T → ℝ) (e : Term S → T) (z : T → Y)
    (hp : ∀ i j, gap P i j = dist (z i) (z j)) (a : Term S)
    (he : ∀ b ∈ a.subterms, z (e b) = b.eval C x) : Fits P e a := by
  classical
  induction a with
  | mark => trivial
  | seg u a b ha hb =>
    have ha' (s) (h : s ∈ a.subterms) := he s (by simp [Term.subterms, h])
    have hb' (s) (h : s ∈ b.subterms) := he s (by simp [Term.subterms, h])
    refine ⟨ha ha', hb hb', ?_⟩
    simp only [AtFraction, hp, he _ (Term.mem_subterms _), ha' _ a.mem_subterms,
      hb' _ b.mem_subterms, Term.eval]
    have H := C.along u (a.eval C x) (b.eval C x)
    refine ⟨H.start, ?_⟩
    rw [_root_.dist_comm, H.rev.start, _root_.dist_comm]
    rfl
end Metric

/-- Old tensor prices determine all distances among the indicated terms,
uniformly over complete realizations and repetitions of the markings. -/
theorem finite_terms_tests (K : Type) [Field K] (w : Finset (Term S)) (D : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset (Tensor K S), ∃ δ : ℝ, 0 < δ ∧
      ∀ {Y Z : Type} [MetricSpace Y] [MetricSpace Z] (C : Comparison Y) (C' : Comparison Z)
        {x : S → Y} {y : S → Z} {P Q : Tensor K S → ℝ},
        Realized x P D → Realized y Q D → (∀ A ∈ s, |P A - Q A| ≤ δ) →
        ∀ a ∈ w, ∀ b ∈ w, |dist (a.eval C x) (b.eval C x) ^ 2 - dist (a.eval C' y) (b.eval C' y) ^ 2| ≤ ε := by
  classical
  let i := Classical.arbitrary S
  let W := insert (.mark i) (w.biUnion Term.subterms)
  let _ : Nonempty ↥W := ⟨⟨.mark i, Finset.mem_insert_self _ _⟩⟩
  let e : Term S → S ⊕ ↥W
    | .mark s => .inl s
    | a@(.seg ..) => if h : a ∈ W then .inr ⟨a, h⟩ else .inl i
  have em : e ∘ Term.mark = Sum.inl := rfl
  let B := 2 * D * Fintype.card (S ⊕ ↥W)
  have lift {Y : Type} [MetricSpace Y] (C : Comparison Y) (x : S → Y)
      (P : Tensor K S → ℝ) (hx : Realized x P D) :
      ∃ Q ∈ ordinary K (S ⊕ ↥W) B, (∀ A, Q (pad ↥W A) = P A) ∧
        (∀ a ∈ w, Fits Q e a) ∧
        ∀ a ∈ w, ∀ b ∈ w, gap Q (e a) (e b) = dist (a.eval C x) (b.eval C x) := by
    let z (a : W) := a.val.eval C x
    have hD := _root_.dist_nonneg.trans (hx.1 i i)
    have hbound (j : S ⊕ ↥W) : dist (Sum.elim x z j) (x i) ≤ D := by
      cases j with
      | inl j => exact hx.1 j i
      | inr j => exact eval_bound C x hD (x i) (fun s => hx.1 s i) j.val
    have H (j k : S ⊕ ↥W) : dist (Sum.elim x z j) (Sum.elim x z k) ≤ 2 * D := by
      rw [two_mul]
      exact (_root_.dist_triangle_right _ _ _).trans (add_le_add (hbound j) (hbound k))
    obtain ⟨Q, hQ, he, hd⟩ := hx.2 _ z H
    have hv (a) (ha : a ∈ w) (b) (hb : b ∈ a.subterms) : Sum.elim x z (e b) = b.eval C x := by
      have h : b ∈ W := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ha, hb⟩)
      cases b <;> simp [e, h, z, Term.eval]
    refine ⟨Q, hQ, he, fun a ha => fits_of_eval C x Q e _ hd a (hv a ha), ?_⟩
    intro a ha b hb
    rw [gap, hd, hv a ha a a.mem_subterms, hv b hb b b.mem_subterms]
  obtain ⟨s, δ, hδ, ht⟩ := finite_price_tests (K := K) w e B he
  refine ⟨s, δ, hδ, ?_⟩
  intro Y Z _ _ C C' x y P Q hx hy hxy a ha b hb
  obtain ⟨P', hP', eP, fP, dP⟩ := lift C x P hx
  obtain ⟨Q', hQ', eQ, fQ, dQ⟩ := lift C' y Q hy
  rw [← dP a ha b hb, ← dQ a ha b hb]
  refine ht P' hP' Q' hQ' fP fQ ?_ a ha b hb
  simpa only [em, place_inl, eP, eQ] using hxy

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Routing.GeometryPrices -/
section
/-!
# Local tensor price test

The tuple is allowed to repeat sites. Placement groups the
corresponding legs and gives unused sites trivial legs.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral

def Passes {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [DecidableEq I]
    (A : Finset (Tensor K S)) (B : Finset I) (c : I → I → Prop)
    (i j : I) (v : ℝ) (x : (S → I) → Tensor K S → ℝ) (ρ : ℝ)
    (P : Tensor K B → ℝ) : Prop :=
  (∀ a b : B, a.val = i → b.val = j → |v - P (Tensor.wire K a b 2)| ≤ ρ) ∧
  (∀ a b : B, c a.val b.val → P (Tensor.wire K a b 2) ≤ 1 + ρ) ∧
  ∀ z : S → B, ∀ u ∈ A, |x (Subtype.val ∘ z) u - P (Tensor.place z u)| ≤ ρ

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Finitely many constraints detect large displacement

Compactness is used on the table of squared distances itself. A
counterexample satisfying every constraint gives a complete geometric
action by metric completion. This avoids choosing an ultrafilter on
permutation inputs.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Classical
open Set

variable {G : Type}

private abbrev Distances (G : Type) := Term G → Term G → ℝ

private theorem closed_table : IsClosed {R : Distances G | Table R} := by
  simp only [Table, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun _ => isClosed_iInter fun _ => ?_).inter
    ((isClosed_iInter fun _ => ?_).inter
      ((isClosed_iInter fun _ => isClosed_iInter fun _ => ?_).inter
        ((isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_).inter
          (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
            isClosed_iInter fun _ => ?_))))
  all_goals first | exact isClosed_le (by fun_prop) (by fun_prop)
                  | exact isClosed_eq (by fun_prop) (by fun_prop)

private theorem closed_tests {E A B : Type} [Fintype E] [Fintype A] (p : E → A) (l : E → B) :
    IsClosed {R : Distances G | Tests R Term.seg p l} := by
  simp only [Tests, ofPred_forall]
  refine isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  simp only [joint, Fintype.expect_eq_sum_div_card]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- Extract a uniform tolerance and a finite menu of continuous tests. -/
private theorem compact_tests {X I : Type} [TopologicalSpace X] {S : Set X}
    (hs : IsCompact S) (f : I → X → ℝ) (hc : ∀ i, Continuous (f i))
    (hf : ∀ x ∈ S, ∃ i, 0 < f i x) :
    ∃ t : Finset I, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∃ i ∈ t, δ < f i x := by
  let U (a : I × {t : ℝ // 0 < t}) := {x | a.2.val < f a.1 x}
  have ho (a) : IsOpen (U a) := isOpen_lt continuous_const (hc _)
  have hu : S ⊆ ⋃ a, U a := by
    intro x hx
    obtain ⟨i, hi⟩ := hf x hx
    exact mem_iUnion.mpr ⟨(i, ⟨f i x / 2, half_pos hi⟩), half_lt_self hi⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U ho hu
  let s := insert 1 (t.image fun a => a.2.val)
  have hn : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨t.image Prod.fst, s.min' hn, ?_, ?_⟩
  · have h := s.min'_mem hn
    rcases Finset.mem_insert.mp h with he | he
    · rw [he]; exact zero_lt_one
    · obtain ⟨a, _, he⟩ := Finset.mem_image.mp he
      exact he ▸ a.2.property
  · intro x hx
    obtain ⟨a, ha, he⟩ := mem_iUnion₂.mp (ht hx)
    have hm : a.2.val ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    exact ⟨_, Finset.mem_image_of_mem _ ha, (s.min'_le _ hm).trans_lt he⟩

variable [Group G] {E A B E' A' B' : Type} [Fintype E] [Fintype A]
  [Fintype E'] [Fintype A']

/-- Uniform displacement for complete actions satisfying two incidence estimates. -/
def Rigid (K : Set G) (p : E → A) (l : E → B) (p' : E' → A') (l' : E' → B') : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y] [MulAction G Y] [IsIsometricSMul G Y],
    Comparison Y → Incidence Y p l → Incidence Y p' l' →
    ∀ x : Y, (∀ g ∈ K, dist x (g • x) ≤ 1) → ∀ g : G, dist x (g • x) ≤ 1200

/-- A local hop constraint or a test of translation invariance. -/
abbrev Constraint (K : Set G) := K ⊕ (G × Term G × Term G)

def defect {K : Set G} (i : Constraint K) (R : Term G → Term G → ℝ) : ℝ :=
  match i with
  | .inl g => R (.mark 1) (.mark g.val) - 1
  | .inr (g, a, b) => |R (g • a) (g • b) - R a b|

variable [Nonempty E] [Nonempty A] [Nonempty E'] [Nonempty A']
  {K : Set G} {p : E → A} {l : E → B} {p' : E' → A'} {l' : E' → B'}

private theorem Rigid.exact (h : Rigid K p l p' l') {R : Distances G}
    (hr : Table R) (h₁ : Tests R Term.seg p l) (h₂ : Tests R Term.seg p' l')
    (hc : ∀ i : Constraint K, defect i R ≤ 0) (π : G) :
    R (.mark 1) (.mark π) ≤ 1200 ^ 2 := by
  have hg (g : G) (a b : Term G) : R (g • a) (g • b) = R a b :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (hc (.inr (g, a, b))))
  obtain ⟨Y, _, _, _, _, C, f, hd, hs, he, hf⟩ := hr.realize hg
  let x := f (.mark 1)
  have hx (g : G) : dist x (g • x) ^ 2 = R (.mark 1) (.mark g) := by
    have heq : g • x = f (.mark g) := by
      rw [show x = f (.mark 1) from rfl, ← hf]
      change f (.mark (g * 1)) = _
      rw [mul_one]
    rw [heq]
    exact he _ _
  have hb : ∀ g ∈ K, dist x (g • x) ≤ 1 := by
    intro g hg
    have hh := hc (.inl ⟨g, hg⟩)
    change R (.mark 1) (.mark g) - 1 ≤ 0 at hh
    rw [← hx] at hh
    nlinarith
  rw [← hx]
  exact pow_le_pow_left₀ dist_nonneg
    (h Y C (h₁.dense C f hd hs he).incidence (h₂.dense C f hd hs he).incidence x hb π) 2

theorem Rigid.detect (h : Rigid K p l p' l') (π : G) (bound : Term G → Term G → ℝ) :
    ∃ t : Finset (Constraint K), ∃ δ : ℝ, 0 < δ ∧
    ∀ R : Term G → Term G → ℝ, R ≤ bound → Table R →
      Tests R Term.seg p l → Tests R Term.seg p' l' →
      (∀ i ∈ t, defect i R ≤ δ) → R (.mark 1) (.mark π) < 1200 ^ 2 + 1 := by
  let S := Icc 0 bound ∩ {R | Table R} ∩ {R | Tests R Term.seg p l} ∩
    {R | Tests R Term.seg p' l'} ∩ {R | 1200 ^ 2 + 1 ≤ R (.mark 1) (.mark π)}
  have hs : IsCompact S :=
    ((((isCompact_Icc.inter_right closed_table).inter_right (closed_tests p l)).inter_right
      (closed_tests p' l')).inter_right (isClosed_le (by fun_prop) (by fun_prop)))
  have hc (i : Constraint K) : Continuous (defect i) := by
    rcases i with g | ⟨g, a, b⟩ <;> unfold defect <;> fun_prop
  obtain ⟨t, δ, hδ, ht⟩ := compact_tests hs defect hc (by
    rintro R ⟨⟨⟨⟨_, hr⟩, h₁⟩, h₂⟩, bad⟩
    by_contra! hh
    exact (not_le_of_gt (lt_add_one _)) (bad.trans (h.exact hr h₁ h₂ hh π)))
  refine ⟨t, δ, hδ, ?_⟩
  intro R hb hr h₁ h₂ hd
  by_contra! bad
  obtain ⟨i, hi, he⟩ := ht R ⟨⟨⟨⟨⟨hr.1, hb⟩, hr⟩, h₁⟩, h₂⟩, bad⟩
  exact he.not_ge (hd i hi)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Averaging finite placements

Tables of squared distances average linearly. The pseudometric triangle
inequality for the square root follows by Cauchy-Schwarz.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators
variable {G I E A B : Type}

structure Placement (G : Type) where
  Site : Type
  [space : MetricSpace Site]
  [complete : CompleteSpace Site]
  cmp : Comparison Site
  mark : G → Site

attribute [instance] Placement.space Placement.complete

namespace Placement

def eval (X : Placement G) : Term G → X.Site := Term.eval X.cmp X.mark

def sq (X : Placement G) (u v : Term G) := dsq (X.eval u) (X.eval v)

variable [Fintype I]

def average (Z : I → Placement G) (u v : Term G) := 𝔼 i, (Z i).sq u v

private theorem rms_triangle (a b c : I → ℝ) (h₀ : ∀ i, 0 ≤ c i)
    (h : ∀ i, c i ≤ a i + b i) :
    Real.sqrt (𝔼 i, c i ^ 2) ≤ Real.sqrt (𝔼 i, a i ^ 2) + Real.sqrt (𝔼 i, b i ^ 2) := by
  let x := 𝔼 i, a i ^ 2
  let y := 𝔼 i, b i ^ 2
  have hx : 0 ≤ x := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hy : 0 ≤ y := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hxy : (𝔼 i, a i * b i) ≤ Real.sqrt x * Real.sqrt y := by
    rw [← Real.sqrt_mul hx]
    exact Real.le_sqrt_of_sq_le (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ a b)
  have hh (i : I) : c i ^ 2 ≤ a i ^ 2 + b i ^ 2 + 2 * (a i * b i) := by
    linarith only [pow_le_pow_left₀ (h₀ i) (h i) 2]
  have he := Finset.expect_le_expect (s := Finset.univ) fun i _ => hh i
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect] at he
  change Real.sqrt _ ≤ Real.sqrt x + Real.sqrt y
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change _ ≤ x + y + 2 * (𝔼 i, a i * b i) at he
  linarith only [he, hxy, Real.sq_sqrt hx, Real.sq_sqrt hy]

theorem table (Z : I → Placement G) : Table (average Z) := by
  refine ⟨fun _ _ => Finset.expect_nonneg (fun _ _ => sq_nonneg _), ?_, ?_, ?_, ?_⟩
  · intro x
    simp [average, sq, dsq]
  · intro x y
    simp only [average, sq, dsq, dist_comm]
  · intro x y z
    exact rms_triangle _ _ _ (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _)
  · intro t x y z
    have h (i : I) : (Z i).sq (.seg t x y) z ≤
        (1 - t.val) * (Z i).sq x z + t.val * (Z i).sq y z - t.val * (1 - t.val) * (Z i).sq x y :=
      (Z i).cmp.along t _ _ _
    have he := Finset.expect_le_expect (s := Finset.univ) (fun i _ => h i)
    simpa only [average, Finset.expect_sub_distrib, Finset.expect_add_distrib,
      ← Finset.mul_expect] using he

variable [Fintype E] [Nonempty E] [Fintype A] [Nonempty A] {p : E → A} {l : E → B}

private theorem tests (X : Placement G) (h : Incidence X.Site p l) : Tests X.sq Term.seg p l := by
  intro x y b n t ht
  have hs (u : Fin (n + 1) → A) :
      X.eval (sampleMean Term.seg n (x ∘ u)) = sampleMean X.cmp.seg n ((X.eval ∘ x) ∘ u) :=
    sampleMean_map Term.seg X.cmp.seg X.eval (fun _ _ _ => rfl) n _
  simp only [joint, sq, hs, Function.comp_apply]
  exact h.tests X.cmp (X.eval ∘ x) (X.eval ∘ y) (X.eval b) n t ht

theorem average_tests (Z : I → Placement G) (h : ∀ i, Incidence (Z i).Site p l) :
    Tests (average Z) Term.seg p l := by
  intro x y b n t ht
  have he := Finset.expect_le_expect (s := Finset.univ)
    (fun i _ => (Z i).tests (h i) x y b n t ht)
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect] at he
  have hj (u : Term G) :
      joint (average Z) (x ∘ p) (y ∘ l) u = 𝔼 i, joint (Z i).sq (x ∘ p) (y ∘ l) u := by
    unfold joint average
    simp only [← Finset.expect_add_distrib]
    exact Finset.expect_comm _ _ _
  simp only [hj, average]
  rw [Finset.expect_comm (Finset.univ : Finset (Fin (n + 1) → A)),
    Finset.expect_comm (Finset.univ : Finset E), Finset.expect_comm (Finset.univ : Finset A)]
  exact he

end Placement
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Finite detection on almost all centers

Each center may have a different metric space. Comparisons are made
after reindexing centers by a permutation, off a small exceptional set.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Classical
variable {G I : Type} [Group G] [Fintype I] [Nonempty I]

omit [Nonempty I] in
private theorem expect_perm (π : Equiv.Perm I) (f : I → ℝ) :
    (𝔼 i, f (π i)) = 𝔼 i, f i :=
  Fintype.expect_equiv π _ _ (fun _ => rfl)

/-- Probability of falling outside a set of good centers. -/
def badFraction (good : Set I) := 𝔼 i, if i ∈ good then 0 else (1 : ℝ)

private theorem expect_good (good : Set I) (π : Equiv.Perm I) (f : I → ℝ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hb : badFraction good ≤ δ)
    (hall : ∀ i, f i ≤ M) (hgood : ∀ i ∈ good, π i ∈ good → f i ≤ δ) :
    (𝔼 i, f i) ≤ (1 + 2 * M) * δ := by
  let b := fun i => if i ∈ good then 0 else (1 : ℝ)
  have h (i : I) : f i ≤ δ + M * (b i + b (π i)) := by
    by_cases hi : i ∈ good
    · by_cases hj : π i ∈ good
      · simpa [b, hi, hj] using hgood i hi hj
      · simp only [b, if_pos hi, if_neg hj]
        linarith [hall i]
    · have hn : 0 ≤ b (π i) := by unfold b; split <;> norm_num
      rw [show b i = 1 from if_neg hi]
      linarith [hall i, mul_nonneg hM hn]
  have he := Finset.expect_le_expect (s := Finset.univ) fun i _ => h i
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
    Finset.expect_add_distrib, expect_perm] at he
  change (𝔼 i, b i) ≤ δ at hb
  linarith only [he, mul_le_mul_of_nonneg_left hb hM]

variable {K : Set G}

def Constraint.shift (π : G → Equiv.Perm I) : Constraint K → Equiv.Perm I
  | .inl _ => Equiv.refl _
  | .inr (g, _, _) => π g

def Constraint.error (Z : I → Placement G) (π : G → Equiv.Perm I) (i : I) :
    Constraint K → ℝ
  | .inl g => (Z i).sq (.mark 1) (.mark g.val) - 1
  | .inr (g, x, y) => |(Z i).sq (g • x) (g • y) - (Z (π g i)).sq x y|

private theorem average_defect (Z : I → Placement G) (π : G → Equiv.Perm I) (c : Constraint K) :
    defect c (Placement.average Z) ≤ (𝔼 i, Constraint.error Z π i c) := by
  rcases c with g | ⟨g, x, y⟩
  · simp only [defect, Placement.average, Constraint.error,
      Finset.expect_sub_distrib, Fintype.expect_const, le_refl]
  · simp only [defect, Placement.average, Constraint.error]
    rw [← expect_perm (π g) (fun i => (Z i).sq x y), ← Finset.expect_sub_distrib]
    apply abs_le.mpr
    constructor
    · rw [← Finset.expect_neg_distrib]
      exact Finset.expect_le_expect (fun _ _ => neg_abs_le _)
    · exact Finset.expect_le_expect (fun _ _ => le_abs_self _)

private def cap (bound : Term G → Term G → ℝ) : Constraint K → ℝ
  | .inl g => bound (.mark 1) (.mark g.val)
  | .inr (g, x, y) => bound (g • x) (g • y) + bound x y

omit [Fintype I] [Nonempty I] in
private theorem error_le_cap (Z : I → Placement G) (π : G → Equiv.Perm I)
    (bound : Term G → Term G → ℝ) (h : ∀ i, (Z i).sq ≤ bound)
    (i : I) (c : Constraint K) : Constraint.error Z π i c ≤ cap bound c := by
  rcases c with g | ⟨g, x, y⟩
  · exact (sub_le_self _ zero_le_one).trans (h i _ _)
  · have h₁ : 0 ≤ (Z i).sq (g • x) (g • y) := sq_nonneg _
    have h₂ : 0 ≤ (Z (π g i)).sq x y := sq_nonneg _
    apply abs_le.mpr
    dsimp only [cap]
    constructor <;> linarith [h i (g • x) (g • y), h (π g i) x y]

variable {E A B E' A' B' : Type} [Fintype E] [Fintype A] [Fintype E'] [Fintype A']
  [Nonempty E] [Nonempty A] [Nonempty E'] [Nonempty A']
  {p : E → A} {l : E → B} {p' : E' → A'} {l' : E' → B'}

/-- The finite metric tests, payload tolerance and exceptional fraction
are independent of the number of centers. -/
theorem Rigid.detect_local (h : Rigid K p l p' l') (g : G)
    (bound : Term G → Term G → ℝ) (pay : ℝ) :
    ∃ t : Finset (Constraint K), ∃ δ : ℝ, 0 < δ ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] (Z : I → Placement G)
      (π : G → Equiv.Perm I) (good : Set I) (v : I → ℝ),
      (∀ i, Incidence (Z i).Site p l) → (∀ i, Incidence (Z i).Site p' l') →
      (∀ i, (Z i).sq ≤ bound) → (∀ i, v i ^ 2 ≤ pay) → badFraction good ≤ δ →
      (∀ c ∈ t, ∀ i ∈ good, Constraint.shift π c i ∈ good → Constraint.error Z π i c ≤ δ) →
      (∀ i ∈ good, v i ^ 2 ≤ (Z i).sq (.mark 1) (.mark g) + δ) →
      (𝔼 i, v i) ≤ 1201 := by
  obtain ⟨t, ε, hε, ht⟩ := h.detect g bound
  let M := |pay| + ∑ c ∈ t, |cap bound c|
  have hM : 0 ≤ M := by unfold M; positivity
  have hm (c) (hc : c ∈ t) : cap bound c ≤ M :=
    (le_abs_self _).trans ((Finset.single_le_sum (fun c _ => abs_nonneg (cap bound c)) hc).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  have hp : pay ≤ M := (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  let δ := min 1 ε / (1 + 2 * M)
  have hδ : 0 < δ := div_pos (lt_min zero_lt_one hε) (by positivity)
  have hd : (1 + 2 * M) * δ = min 1 ε := mul_div_cancel₀ _ (by positivity)
  refine ⟨t, δ, hδ, ?_⟩
  intro I _ _ Z π good v h₁ h₂ hb hv hg hc hv'
  have havg : Placement.average Z ≤ bound := fun x y =>
    Finset.expect_le Finset.univ_nonempty (fun i _ => hb i x y)
  have hctrl (c) (hc' : c ∈ t) : defect c (Placement.average Z) ≤ ε := by
    refine (average_defect Z π c).trans ((expect_good good (Constraint.shift π c) _
      hM hδ.le hg ?_ (hc c hc')).trans (hd.le.trans (min_le_right _ _)))
    intro i
    exact (error_le_cap Z π bound hb i c).trans (hm c hc')
  have H := ht _ havg (Placement.table Z) (Placement.average_tests Z h₁)
    (Placement.average_tests Z h₂) hctrl
  have L := expect_good good (Equiv.refl I)
    (fun i => v i ^ 2 - (Z i).sq (.mark 1) (.mark g)) hM hδ.le hg
    (fun i => (sub_le_self _ (sq_nonneg _)).trans ((hv i).trans hp))
    (fun i hi _ => sub_le_iff_le_add'.mpr (hv' i hi))
  rw [Finset.expect_sub_distrib, hd] at L
  have hs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ v (fun _ => (1 : ℝ))
  simp only [one_pow, Fintype.expect_const, mul_one] at hs
  unfold Placement.average at H
  nlinarith [min_le_left (1 : ℝ) ε]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Restricting detection to finitely many marked sites

We discard marks outside their prescribed distance bounds. All
expressions needed by the finite tests use only marks in a single
finite set and its translates.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Classical
variable {G F : Type} {Y : Type*} [MetricSpace Y]

namespace Term

def support : Term G → Finset G
  | .mark g => {g}
  | .seg _ a b => support a ∪ support b

theorem eval_map (C : Comparison Y) (x : F → Y) (f : G → F) (a : Term G) :
    eval C x (map f a) = eval C (x ∘ f) a := by
  induction a <;> simp [eval, map, *]

theorem eval_congr (C : Comparison Y) (x y : G → Y) (a : Term G)
    (h : ∀ g ∈ a.support, x g = y g) : eval C x a = eval C y a := by
  induction a with
  | mark g => exact h g (Finset.mem_singleton_self _)
  | seg u a b ha hb =>
    exact congrArg₂ (C.seg u) (ha (fun g hg => h g (Finset.mem_union_left _ hg)))
      (hb (fun g hg => h g (Finset.mem_union_right _ hg)))

private def height (L : G → ℝ) : Term G → ℝ
  | .mark g => L g ^ 2
  | .seg t a b => (1 - t.val) * height L a + t.val * height L b

private theorem eval_bound (C : Comparison Y) (x : G → Y) (o : Y) (L : G → ℝ)
    (h : ∀ g, dist (x g) o ^ 2 ≤ L g ^ 2) (a : Term G) :
    dist (eval C x a) o ^ 2 ≤ height L a := by
  induction a with
  | mark => exact h _
  | seg t a b ha hb =>
    have h₁ := t.2.1
    have h₂ := sub_nonneg.mpr t.2.2
    exact ((C.along _ _ _ _).trans (sub_le_self _ (by positivity))).trans
      (add_le_add (mul_le_mul_of_nonneg_left ha h₂) (mul_le_mul_of_nonneg_left hb h₁))

end Term

variable [Group G] {K : Set G}

private def truncate (L : G → ℝ) (X : Placement G) (g : G) : X.Site :=
  if dist (X.mark g) (X.mark 1) ^ 2 ≤ L g ^ 2 then X.mark g else X.mark 1

private def bounded (L : G → ℝ) (X : Placement G) : Placement G :=
  { X with mark := truncate L X }

private theorem bounded_sq (L : G → ℝ) (X : Placement G) (a b : Term G) :
    (bounded L X).sq a b ≤ 2 * Term.height L a + 2 * Term.height L b := by
  have h (g : G) : dist (truncate L X g) (X.mark 1) ^ 2 ≤ L g ^ 2 := by
    unfold truncate
    split
    · assumption
    · simpa using sq_nonneg (L g)
  let f := Term.eval X.cmp (truncate L X)
  change dist (f a) (f b) ^ 2 ≤ _
  have ht := dist_sq_triangle (f a) (X.mark 1) (f b)
  rw [dist_comm (X.mark 1)] at ht
  dsimp only [f] at ht ⊢
  linarith only [ht, Term.eval_bound X.cmp _ _ _ h a, Term.eval_bound X.cmp _ _ _ h b]

private def words : Constraint K → Finset (Term G)
  | .inl g => {.mark g.val}
  | .inr (g, a, b) => {.mark g, a, b}

private def retract (S : Finset G) (hS : 1 ∈ S) (g : G) : S :=
  if h : g ∈ S then ⟨g, h⟩ else ⟨1, hS⟩

/-- Squared distance in a translated finite marking. -/
def Placement.on (X : Placement G) (S : Finset G) (g : G) (a b : Term S) :=
  let f := Term.eval X.cmp (fun j : S => X.mark (g * j.val))
  dsq (f a) (f b)

private theorem bounded_on (L : G → ℝ) (X : Placement G) (S : Finset G) (hS : 1 ∈ S)
    (g : G) (hg : ∀ j ∈ S, dist (X.mark (g * j)) (X.mark 1) ^ 2 ≤ L (g * j) ^ 2)
    (a b : Term G) (ha : a.support ⊆ S) (hb : b.support ⊆ S) :
    (bounded L X).sq (g • a) (g • b) =
      X.on S g (a.map (retract S hS)) (b.map (retract S hS)) := by
  have eq (w : Term G) (hw : w.support ⊆ S) :
      Term.eval X.cmp (truncate L X) (g • w) =
        Term.eval X.cmp (fun j : S => X.mark (g * j.val)) (w.map (retract S hS)) := by
    change Term.eval _ _ (Term.map _ w) = _
    rw [Term.eval_map, Term.eval_map]
    apply Term.eval_congr
    intro i hi
    simp only [Function.comp_apply, retract, dif_pos (hw hi), truncate, if_pos (hg i (hw hi))]
  exact congrArg₂ dsq (eq a ha) (eq b hb)

variable {E A B E' A' B' : Type} [Fintype E] [Fintype A] [Fintype E'] [Fintype A']
  [Nonempty E] [Nonempty A] [Nonempty E'] [Nonempty A']
  {p : E → A} {l : E → B} {p' : E' → A'} {l' : E' → B'}

theorem Rigid.detect_sites (h : Rigid K p l p' l') (g : G) (L : G → ℝ) (pay : ℝ) :
    ∃ S : Finset G, 1 ∈ S ∧ g ∈ S ∧ ∃ U : Finset (Term S), ∃ δ : ℝ, 0 < δ ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] (Z : I → Placement G)
      (π : G → Equiv.Perm I) (good : Set I) (v : I → ℝ),
      (∀ i, Incidence (Z i).Site p l) → (∀ i, Incidence (Z i).Site p' l') →
      (∀ i, v i ^ 2 ≤ pay) → badFraction good ≤ δ →
      (∀ i ∈ good, ∀ a ∈ S, ∀ b ∈ S, dist ((Z i).mark (a * b)) ((Z i).mark 1) ^ 2 ≤ L (a * b) ^ 2) →
      (∀ i ∈ good, ∀ a ∈ S, a ∈ K → dist ((Z i).mark 1) ((Z i).mark a) ^ 2 ≤ 1 + δ) →
      (∀ i ∈ good, ∀ a ∈ S, π a i ∈ good → ∀ u ∈ U, ∀ w ∈ U,
        |(Z i).on S a u w - (Z (π a i)).on S 1 u w| ≤ δ) →
      (∀ i ∈ good, v i ^ 2 ≤ dist ((Z i).mark 1) ((Z i).mark g) ^ 2 + δ) →
      (𝔼 i, v i) ≤ 1201 := by
  obtain ⟨t, δ, hδ, ht⟩ := h.detect_local g (fun u v => 2 * Term.height L u + 2 * Term.height L v) pay
  let F := t.biUnion words
  let S := insert 1 (insert g (F.biUnion Term.support))
  have hS : 1 ∈ S := by simp [S]
  have hg : g ∈ S := by simp [S]
  have hs {u : Term G} (hu : u ∈ F) : u.support ⊆ S := by
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, hx⟩))
  have hm {a : G} (ha : Term.mark a ∈ F) : a ∈ S := hs ha (Finset.mem_singleton_self _)
  let U := F.image (Term.map (retract S hS))
  refine ⟨S, hS, hg, U, δ, hδ, ?_⟩
  intro I _ _ Z π good v h₁ h₂ hv hgood hb hhop hterm hpay
  have he (i : I) (hi : i ∈ good) (a : G) (ha : a ∈ S) :
      (bounded L (Z i)).sq (.mark 1) (.mark a) =
        dist ((Z i).mark 1) ((Z i).mark a) ^ 2 := by
    have h' (j : G) (hj : j ∈ S) : truncate L (Z i) j = (Z i).mark j := by
      apply if_pos
      simpa using hb i hi 1 hS j hj
    change dist (truncate L (Z i) 1) (truncate L (Z i) a) ^ 2 = _
    rw [h' 1 hS, h' a ha]
  refine ht I (fun i => bounded L (Z i)) π good v h₁ h₂
    (fun i a b => bounded_sq L (Z i) a b) hv hgood ?_ ?_
  · intro c hc i hi hi'
    have hc' : words c ⊆ F := fun _ hu => Finset.mem_biUnion.mpr ⟨c, hc, hu⟩
    rcases c with a | ⟨a, u, w⟩
    · have ha : a.val ∈ S := hm (hc' (by simp [words]))
      simp only [Constraint.error, he i hi a.val ha]
      linarith [hhop i hi a.val ha a.property]
    · have ha : a ∈ S := hm (hc' (by simp [words]))
      have hu : u ∈ F := hc' (by simp [words])
      have hw : w ∈ F := hc' (by simp [words])
      have hk := bounded_on L (Z (π a i)) S hS 1 (hb _ hi' 1 hS) u w (hs hu) (hs hw)
      simp only [one_smul] at hk
      rw [Constraint.error, bounded_on L (Z i) S hS a (hb _ hi a ha) u w (hs hu) (hs hw), hk]
      exact hterm i hi a ha hi' _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hw)
  · intro i hi
    rw [he i hi g hg]
    exact hpay i hi

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Finite balls of hops

A fixed factorization length is assigned to each element of a group
generated by subgroups. For any finite list of elements, finitely many
hops suffice to realize all those lengths in every permutation action.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped Classical Pointwise
variable {G P I : Type} [Group G]

def hops (K : P → Subgroup G) : Set G := ⋃ p, (K p : Set G)

private theorem factor (K : P → Subgroup G) (hg : iSup K = ⊤) (g : G) :
    ∃ (n : ℕ) (s : Finset G), (↑s : Set G) ⊆ hops K ∧ g ∈ s ^ n := by
  have h : g ∈ iSup K := by rw [hg]; trivial
  refine Subgroup.iSup_induction K (C := fun g => ∃ (n : ℕ) (s : Finset G),
    (↑s : Set G) ⊆ hops K ∧ g ∈ s ^ n) h ?_ ?_ ?_
  · intro p x hx
    refine ⟨1, {x}, ?_, by simp⟩
    simpa only [Finset.coe_singleton, Set.singleton_subset_iff, hops, Set.mem_iUnion] using
      (show ∃ p, x ∈ (K p : Set G) from ⟨p, hx⟩)
  · exact ⟨0, ∅, by simp, by simp⟩
  · intro x y hx hy
    obtain ⟨n, s, hs, hx⟩ := hx
    obtain ⟨m, t, ht, hy⟩ := hy
    refine ⟨n + m, s ∪ t, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hs ht
    · rw [pow_add]
      exact Finset.mul_mem_mul (Finset.pow_subset_pow_left Finset.subset_union_left hx)
        (Finset.pow_subset_pow_left Finset.subset_union_right hy)

theorem finite_hops [Nonempty P] (K : P → Subgroup G) (hg : iSup K = ⊤) :
    ∃ len : G → ℕ, ∀ S : Finset G, ∃ (H : Finset G) (r : ℕ),
      1 ∈ H ∧ H⁻¹ = H ∧ (↑H : Set G) ⊆ hops K ∧
      (∀ g ∈ S, g ∈ hops K → g ∈ H) ∧ (∀ g ∈ S, g ∈ H ^ (len g) ∧ len g ≤ r) := by
  choose len t ht he using factor K hg
  refine ⟨len, ?_⟩
  intro S
  let F := insert 1 ((S.filter (· ∈ hops K)) ∪ S.biUnion t)
  let H := F ∪ F⁻¹
  have hF : (↑F : Set G) ⊆ hops K := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Set.mem_iUnion.mpr ⟨Classical.arbitrary P, Subgroup.one_mem _⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).2
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
      exact ht k hk
  refine ⟨H, S.sup len, by simp [H, F], ?_, ?_, ?_, ?_⟩
  · ext
    simp [H, or_comm]
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hF hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_inv.mp hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hF hy)
    exact Set.mem_iUnion.mpr ⟨p, (K p).inv_mem hp⟩
  · intro g hs hh
    simp [H, F, hs, hh]
  · intro g hs
    refine ⟨Finset.pow_subset_pow_left ?_ (he g), Finset.le_sup hs⟩
    intro a ha
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hs, ha⟩)))

variable [MulAction G I]

def ball (H : Finset G) (r : ℕ) (i : I) : Finset I := (H ^ r).image (fun a => a⁻¹ • i)

def link (H : Finset G) (i j : I) : Prop := ∃ a ∈ H, a⁻¹ • i = j

theorem mem_ball {H : Finset G} {r : ℕ} (i : I) {a : G} (ha : a ∈ H ^ r) :
    a⁻¹ • i ∈ ball H r i := Finset.mem_image_of_mem _ ha

/-- A path of the prescribed length stays inside the ball. -/
theorem ball_path {H : Finset G} (hH : 1 ∈ H) {r : ℕ} (i : I)
    {Q : I → ℕ → Prop} (h₀ : Q i 0)
    (hs : ∀ j ∈ ball H r i, ∀ k ∈ ball H r i, ∀ n, link H j k → Q j n → Q k (n + 1))
    {n : ℕ} (hn : n ≤ r) {a : G} (ha : a ∈ H ^ n) : Q (a⁻¹ • i) n := by
  induction n generalizing a with
  | zero =>
    have : a = 1 := Finset.mem_one.mp (by simpa using ha)
    simpa [this]
  | succ n ih =>
    have hm := mem_ball i (Finset.pow_subset_pow_right hH hn ha)
    rw [pow_succ, Finset.mem_mul] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := ha
    have hnr : n ≤ r := by omega
    exact hs _ (mem_ball i (Finset.pow_subset_pow_right hH hnr hb)) _ hm n
      ⟨c, hc, by rw [mul_inv_rev, mul_smul]⟩ (ih hnr hb)

theorem ball_dist {Y : Type*} [MetricSpace Y] {H : Finset G} (hH : 1 ∈ H)
    {r : ℕ} {i : I} (x : I → Y) (hs : ∀ j ∈ ball H r i, ∀ k ∈ ball H r i,
      link H j k → dist (x j) (x k) ≤ 2)
    {n : ℕ} (hn : n ≤ r) {a : G} (ha : a ∈ H ^ n) :
    dist (x (a⁻¹ • i)) (x i) ≤ 2 * n := by
  refine ball_path hH i (Q := fun j n => dist (x j) (x i) ≤ 2 * n) (by simp) ?_ hn ha
  intro j hj k hk m he hd
  have ht := dist_triangle (x k) (x j) (x i)
  rw [dist_comm (x k) (x j)] at ht
  push_cast
  linarith [hs j hj k hk he]

theorem center_mem_ball {H : Finset G} (hH : 1 ∈ H) (r : ℕ) (i : I) : i ∈ ball H r i := by
  simpa using mem_ball i (Finset.one_mem_pow (n := r) hH)

theorem ball_connected {H : Finset G} (hH : 1 ∈ H) (r : ℕ) (i : I) (x y : ball H r i) :
    Relation.EqvGen (fun j k : ball H r i => link H j.val k.val) x y := by
  let c : ball H r i := ⟨i, center_mem_ball hH r i⟩
  let l := fun j k : ball H r i => link H j.val k.val
  have hc (z : ball H r i) : Relation.EqvGen l c z := by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp z.property
    have h : ∀ hm : a⁻¹ • i ∈ ball H r i, Relation.EqvGen l c ⟨a⁻¹ • i, hm⟩ := by
      refine ball_path hH i (Q := fun j _ => ∀ hj, Relation.EqvGen l c ⟨j, hj⟩) ?_ ?_ le_rfl ha
      · exact fun _ => .refl _
      · exact fun _ hj _ hk _ he h _ => .trans _ _ _ (h hj) (.rel _ _ he)
    simpa only [he, Subtype.eta] using h (mem_ball i ha)
  exact .trans _ _ _ (.symm _ _ (hc x)) (hc y)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Finite detection of expensive payloads

Prices are shared by all balls containing a given tuple, including
tuples with coincidences. The certificate consists of symmetric hops,
a radius, a finite list of nonzero tensors and a positive tolerance.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped BigOperators Classical Pointwise

variable {k G J I E A B E' A' B' : Type} [Field k]
  [Fintype E] [Fintype A] [Fintype E'] [Fintype A']

/-- Realization of ordinary and collapsed prices with the two links. -/
def HasModels (k : Type) [Field k] (p : E → A) (l : E → B) (p' : E' → A') (l' : E' → B') : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (P : Tensor k S → ℝ),
    (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary k S D) → ∃ X : Placement S,
      Represents k P X.mark ∧ Incidence X.Site p l ∧ Incidence X.Site p' l'

variable {p : E → A} {l : E → B} {p' : E' → A'} {l' : E' → B'}

private theorem HasModels.extend (h : HasModels k p l p' l') (N : Finset I)
    (i : N) (P : Tensor k N → ℝ) (hp : P = 0 ∨ ∃ D, P ∈ Tensor.ordinary k N D) :
    ∃ X : Placement I, Represents k P (X.mark ∘ Subtype.val) ∧
      Incidence X.Site p l ∧ Incidence X.Site p' l' := by
  have : Nonempty N := ⟨i⟩
  obtain ⟨X, hx, h₁, h₂⟩ := h N P hp
  let y := fun j => if hj : j ∈ N then X.mark ⟨j, hj⟩ else X.mark i
  have hy : y ∘ Subtype.val = X.mark := by ext j; simp [y, j.property]
  refine ⟨⟨X.Site, X.cmp, y⟩, ?_, h₁, h₂⟩
  change Represents k P (y ∘ Subtype.val)
  rwa [hy]

private theorem price_zero {T : Type} [Fintype T] {P : Tensor k T → ℝ}
    (hp : P = 0 ∨ ∃ D, P ∈ Tensor.ordinary k T D) : P 0 = 0 := by
  rcases hp with rfl | ⟨_, _, _, _, _, rfl⟩ <;> simp [Tensor.values]

variable [Group G]

private def markOrbit [MulAction G I] (i : I) (X : Placement I) : Placement G :=
  ⟨X.Site, X.cmp, fun g => X.mark (g⁻¹ • i)⟩

/-- Both sampled marks and all intermediate hops on their paths lie in
the indicated ball. -/
private theorem orbit_estimates [MulAction G I] {H S : Finset G} (hH : 1 ∈ H)
    {len : G → ℕ} {r : ℕ} (hl : ∀ a ∈ S * S, a ∈ H ^ (len a) ∧ len a ≤ r)
    (i : I) (X : Placement I)
    (hd : ∀ j ∈ ball H r i, ∀ u ∈ ball H r i, link H j u → dist (X.mark j) (X.mark u) ≤ 2)
    (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ S) :
    (a * b)⁻¹ • i ∈ ball H r i ∧
      dist (X.mark ((a * b)⁻¹ • i)) (X.mark i) ≤ 2 * len (a * b) := by
  obtain ⟨h₁, h₂⟩ := hl _ (Finset.mul_mem_mul ha hb)
  exact ⟨mem_ball i (Finset.pow_subset_pow_right hH h₂ h₁),
    ball_dist hH X.mark hd h₂ h₁⟩

variable [Nonempty E] [Nonempty A] [Nonempty E'] [Nonempty A'] [Nonempty J]

theorem Rigid.finite_detection (K : J → Subgroup G) (hgen : iSup K = ⊤)
    (h : Rigid (hops K) p l p' l') (hm : HasModels k p l p' l') (g : G) :
    ∃ S H : Finset G, ∃ d r : ℕ, ∃ T : Finset (Tensor k S), ∃ ρ : ℝ,
      1 ∈ S ∧ 1 ∈ H ∧ H⁻¹ = H ∧ (↑H : Set G) ⊆ hops K ∧ 0 < d ∧ d ≤ r ∧ g ∈ H ^ d ∧ 0 ∉ T ∧ 0 < ρ ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] [MulAction G I] (v : I → ℝ)
        (x : (S → I) → Tensor k S → ℝ) (good : Set I),
        (∀ i, |v i| ≤ d) → badFraction good ≤ ρ →
        (∀ i ∈ good, ∃ P : Tensor k (ball H r i) → ℝ,
          (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary k (ball H r i) D) ∧
          Passes T (ball H r i) (link H) i (g⁻¹ • i) (v i) x ρ P) →
        (𝔼 i, v i) ≤ 1201 := by
  obtain ⟨len, hf⟩ := finite_hops K hgen
  let d := len g + 1
  obtain ⟨S, hS, hg, U, δ, hδ, hdet⟩ := h.detect_sites g (fun a => 2 * len a) ((d : ℝ) ^ 2)
  have : Nonempty S := ⟨⟨1, hS⟩⟩
  obtain ⟨H, r₀, hH, hinv, hK, hhop, hl₀⟩ := hf (S * S)
  let r := max r₀ d
  have hl (a : G) (ha : a ∈ S * S) : a ∈ H ^ (len a) ∧ len a ≤ r :=
    ⟨(hl₀ a ha).1, (hl₀ a ha).2.trans (le_max_left _ _)⟩
  have hsub (a : G) (ha : a ∈ S) : a ∈ S * S := by
    simpa using Finset.mul_mem_mul hS ha
  have hmem (a : G) (ha : a ∈ S * S) : a ∈ H ^ r :=
    Finset.pow_subset_pow_right hH (hl a ha).2 (hl a ha).1
  let D : ℝ := 4 * r + 1
  obtain ⟨T, η, hη, htest⟩ := finite_terms_tests k U D hδ
  let ρ := min (min 1 (η / 2)) (δ / (D + 3))
  have hD : 0 < D := by unfold D; positivity
  have hp : 0 < ρ := by unfold ρ; positivity
  have hρ : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη' : 2 * ρ ≤ η := by
    have hh : ρ ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hd : ρ * (D + 3) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hroute : g ∈ H ^ d := Finset.pow_subset_pow_right hH (Nat.le_succ _) (hl g (hsub g hg)).1
  refine ⟨S, H, d, r, T.erase 0, ρ, hS, hH, hinv, hK, Nat.succ_pos _, le_max_right _ _, hroute,
    Finset.notMem_erase _ _, hp, ?_⟩
  intro I _ _ _ v x good hv hbad hpass
  let N : I → Finset I := ball H r
  have hc (i : I) : i ∈ N i := center_mem_ball hH r i
  have hmemb (i : I) (a : G) (ha : a ∈ S) : a⁻¹ • i ∈ N i := mem_ball i (hmem a (hsub a ha))
  have hall (i : I) : ∃ P : Tensor k (N i) → ℝ,
      (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary k (N i) D) ∧
      (i ∈ good → Passes (T.erase 0) (N i) (link H) i (g⁻¹ • i) (v i) x ρ P) := by
    by_cases hi : i ∈ good
    · obtain ⟨P, hP, he⟩ := hpass i hi
      exact ⟨P, hP, fun _ => he⟩
    · exact ⟨0, Or.inl rfl, fun hj => (hi hj).elim⟩
  choose P hP ht using hall
  choose X hX h₁ h₂ using fun i => hm.extend (N i) ⟨i, hc i⟩ (P i) (hP i)
  have hh (i : I) (hi : i ∈ good) (a : I) (ha : a ∈ N i) (b : I) (hb : b ∈ N i)
      (he : link H a b) : dist ((X i).mark a) ((X i).mark b) ≤ 1 + ρ := by
    have hh := (ht i hi).2.1 ⟨a, ha⟩ ⟨b, hb⟩ he
    rwa [(hX i).1] at hh
  have hdist (i : I) (hi : i ∈ good) (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ S) :=
    orbit_estimates hH hl i (X i) (fun j hj u hu he => (hh i hi j hj u hu he).trans
      (show 1 + ρ ≤ 2 by linarith)) a ha b hb
  have hrad (i : I) (hi : i ∈ good) (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ S) :
      dist ((X i).mark ((a * b)⁻¹ • i)) ((X i).mark i) ≤ 2 * (r : ℝ) :=
    (hdist i hi a ha b hb).2.trans (by gcongr; exact (hl _ (Finset.mul_mem_mul ha hb)).2)
  let Z := fun i => markOrbit (G := G) i (X i)
  let π := fun a : G => MulAction.toPerm (β := I) a⁻¹
  refine hdet I Z π good v h₁ h₂ ?_ (hbad.trans (by nlinarith)) ?_ ?_ ?_ ?_
  · intro i
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  · intro i hi a ha b hb
    change dist ((X i).mark ((a * b)⁻¹ • i)) ((X i).mark ((1 : G)⁻¹ • i)) ^ 2 ≤ _
    rw [inv_one, one_smul]
    exact pow_le_pow_left₀ dist_nonneg (hdist i hi a ha b hb).2 2
  · intro i hi a ha hka
    have he := hh i hi _ (hc i) _ (hmemb i a ha) ⟨a, hhop a (hsub a ha) hka, rfl⟩
    change dist ((X i).mark ((1 : G)⁻¹ • i)) ((X i).mark (a⁻¹ • i)) ^ 2 ≤ _
    rw [inv_one, one_smul]
    nlinarith [pow_le_pow_left₀ dist_nonneg he 2]
  · intro i hi a ha hi' u hu w hw
    let z (i : I) (b : G) (hb : b ∈ S) (s : S) : N i :=
      ⟨(b * s.val)⁻¹ • i, mem_ball i (hmem _ (Finset.mul_mem_mul hb s.property))⟩
    have hz (i : I) (hi : i ∈ good) (b : G) (hb : b ∈ S) :
        Realized (fun s : S => (Z i).mark (b * s.val)) (P i ∘ Tensor.place (z i b hb)) D := by
      apply (hX i).2 S (z i b hb) D hD
      intro s t
      have hh := dist_triangle ((X i).mark ((b * s.val)⁻¹ • i)) ((X i).mark i)
        ((X i).mark ((b * t.val)⁻¹ • i))
      rw [dist_comm ((X i).mark i)] at hh
      change dist ((X i).mark ((b * s.val)⁻¹ • i)) ((X i).mark ((b * t.val)⁻¹ • i)) ≤ 4 * r + 1
      linarith [hrad i hi b hb s s.property, hrad i hi b hb t t.property]
    have heq : Subtype.val ∘ z i a ha = Subtype.val ∘ z (π a i) 1 hS := by
      ext s
      simp [z, π, mul_smul]
    refine htest _ _ (hz i hi a ha) (hz _ hi' 1 hS) ?_ u hu w hw
    intro A hA
    by_cases h0 : A = 0
    · simp [h0, Tensor.place_zero, price_zero (hP i), price_zero (hP (π a i)), hη.le]
    have htA := Finset.mem_erase.mpr ⟨h0, hA⟩
    have hL := (ht i hi).2.2 (z i a ha) A htA
    have hR := (ht _ hi').2.2 (z _ 1 hS) A htA
    rw [heq] at hL
    rw [abs_le] at hL hR ⊢
    simp only [Function.comp_apply]
    constructor <;> linarith
  · intro i hi
    have hval := (ht i hi).1 ⟨i, hc i⟩ ⟨_, hmemb i g hg⟩ rfl rfl
    rw [(hX i).1, abs_le] at hval
    have hd' := hrad i hi 1 hS g hg
    rw [one_mul, dist_comm] at hd'
    let d := dist ((X i).mark i) ((X i).mark (g⁻¹ • i))
    change -ρ ≤ v i - d ∧ v i - d ≤ ρ at hval
    have hd0 : 0 ≤ d := dist_nonneg
    have hv' : |v i| ≤ d + ρ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hv' 2
    rw [sq_abs] at hs
    have hprod : ρ * (2 * d + ρ) ≤ δ := (mul_le_mul_of_nonneg_left
      (show 2 * d + ρ ≤ D + 3 by unfold D d; linarith) hp.le).trans hd
    simp only [Z, markOrbit, inv_one, one_smul]
    change _ ≤ d ^ 2 + δ
    linarith

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Routing.Round -/
/-!
# Local substitutions including selector cost

The alphabet of offers stays fixed as the common rate is multiplied.
The constant from strict spectral comparison is absorbed later, by
repeating the entire construction. Even a unary selector for each
letter then fits in the strict margin.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped NNReal

variable {K S I J : Type} [Field K] [Fintype S] [Nonempty S]

/-- A direct sum of words in supplies restricts to a block of demands.
A selector chooses a summand. Its transmission costs at most `H` per bit. -/
structure Replacement (D : Tensor K S) (T : I → Tensor K S)
    (p : I → ℝ) (L H : ℝ) where
  block : ℕ
  positive : 0 < block
  letter : Type
  [finiteLetter : Fintype letter]
  length : ℕ
  bits : ℕ
  fits : Fintype.card letter ≤ 2 ^ bits
  good : letter → Fin length → I
  count : letter → Fin length → ℕ
  cheaper : ∀ j, (∑ i, (count j i : ℝ) * p (good j i)) + bits * H < block * L
  covers : D ^ block ≤ ∑ j, ∏ i, T (good j i) ^ count j i

attribute [instance] Replacement.finiteLetter

private theorem scale_margin [Fintype J] (g : J → ℝ) (hg : ∀ j, 0 < g j) (H : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ j, H < g j * k := by
  choose a ha using fun j => exists_nat_gt (H / g j)
  refine ⟨(∑ j, a j) + 1, Nat.zero_lt_succ _, fun j => ?_⟩
  rw [mul_comm, ← div_lt_iff₀ (hg j)]
  apply (ha j).trans_le
  exact_mod_cast (Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
    (Finset.mem_univ j)).trans (Nat.le_succ _)

omit [Nonempty S] in
private theorem expand_word [Fintype J] (V : J → Tensor K S) (C r : ℕ) :
    (C : Tensor K S) * (∑ j, V j) ^ r =
      ∑ j : Fin C × (Fin r → J), ∏ i, V (j.2 i) := by
  simp only [Fintype.sum_prod_type, ← Fintype.sum_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem replace_aux [Fintype J] (D : Tensor K S) (T : I → Tensor K S)
    (p : I → ℝ) (L H : ℝ) (t : J → I) (n : J → ℕ) (b : ℕ) (hb : 0 < b)
    (hmargin : ∀ j, (n j : ℝ) * p (t j) < (b : ℝ) * L)
    (hspec : ∀ v : Tensor K S →+* ℝ≥0, Monotone v → ∃ j, v D ^ b < v (T (t j)) ^ n j)
    (hunit : ∃ j, n j = 0) : Nonempty (Replacement D T p L H) := by
  classical
  let m := Fintype.card J
  obtain ⟨k, hk, hg⟩ := scale_margin (fun j => (b : ℝ) * L - n j * p (t j))
    (fun j => sub_pos.mpr (hmargin j)) (m * H + 1)
  let V j := T (t j) ^ (n j * k)
  have hn : (∑ j, V j) ≠ 0 := by
    obtain ⟨j, hj⟩ := hunit
    have hv : V j = 1 := by simp [V, hj]
    have hs : 1 ≤ ∑ i, V i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hv]
      have h := Tensor.add_le_add_right 0 (∑ i ∈ Finset.univ.erase j, V i) 1 (Tensor.zero_le _)
      rw [zero_add] at h
      exact h
    intro h
    rw [h] at hs
    exact one_ne_zero (le_antisymm hs (Tensor.zero_le _))
  have hstrict (v : Tensor K S →+* ℝ≥0) (hv : Monotone v) :
      v (D ^ (b * k)) < v (∑ j, V j) := by
    obtain ⟨j, hj⟩ := hspec v hv
    rw [map_sum, map_pow, pow_mul]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    simp only [V, map_pow, pow_mul]
    exact pow_lt_pow_left₀ hj zero_le hk.ne'
  obtain ⟨C, hC⟩ := Spectrum.strictComparison Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound hn hstrict
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 ((C : ℝ) * H))
  have hr0 : 0 < r := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hr)
  let W := Fin C × (Fin r → J)
  refine ⟨{ block := b * k * r, positive := by positivity, letter := W, length := r, bits := C + m * r
            fits := ?_, good := fun j i => t (j.2 i), count := fun j i => n (j.2 i) * k,
            cheaper := ?_, covers := ?_ }⟩
  · simp only [W, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le r)
  · intro j
    have hs : (∑ i : Fin r, ((n (j.2 i) * k : ℕ) : ℝ) * p (t (j.2 i))) ≤
        ∑ _ : Fin r, ((b : ℝ) * k * L - (m * H + 1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Nat.cast_mul]
      linarith only [hg (j.2 i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast at hs ⊢
    linarith only [hs, (le_max_right _ _).trans_lt hr]
  · have he := hC r
    rw [← pow_mul, expand_word] at he
    exact he

/-- A failed test on one ball gives a local restriction at strictly lower
cost in every branch, including the cost of transmitting the selector. -/
theorem failed_replacement [Nonempty I]
    (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (s : Finset I) (hL : 0 < ∑ i ∈ s, p i)
    (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (hfail : ¬ Consistent T p s) (H : ℝ) :
    Nonempty (Replacement (∏ i ∈ s, T i) T p (∑ i ∈ s, p i) H) := by
  obtain ⟨J, _, b, t, n, hb, hc, hv⟩ := failed_offers T hT p hp s hL hpos hfail
  refine replace_aux _ _ _ _ _ (fun j : Option J => j.elim (Classical.arbitrary I) t)
    (fun j => j.elim 0 n) b hb ?_ ?_ ⟨none, rfl⟩
  · rintro (_ | j)
    · simpa using mul_pos (Nat.cast_pos.mpr hb) hL
    · exact hc j
  · intro v h
    obtain ⟨j, hj⟩ := hv v h
    exact ⟨some j, hj⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# A finite menu of local substitutions

Prices may vary on a compact set. Only coordinates of positive price
are demanded. Strict bounds for the selected demands and all branches
persist on an open neighborhood of the original price vector.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Set

variable {K S I : Type} [Field K] [Fintype S]

structure Proposal (T : I → Tensor K S) (H : ℝ) where
  demand : Finset I
  posted : I → ℝ
  move : Replacement (∏ i ∈ demand, T i) T posted (∑ i ∈ demand, posted i) H

variable {T : I → Tensor K S} {H : ℝ}

namespace Proposal

def cost (q : Proposal T H) (j : q.move.letter) (p : I → ℝ) : ℝ :=
  (∑ i, (q.move.count j i : ℝ) * p (q.move.good j i)) + q.move.bits * H

def Works (q : Proposal T H) (δ : ℝ) (p : I → ℝ) : Prop :=
  (∀ i ∈ q.demand, δ < p i) ∧ ∀ j, q.cost j p < q.move.block * ((∑ i ∈ q.demand, p i) - δ)

theorem Works.mono {q : Proposal T H} {δ ε : ℝ} {p : I → ℝ} (h : q.Works ε p)
    (hδε : δ ≤ ε) : q.Works δ p :=
  ⟨fun i hi => hδε.trans_lt (h.1 i hi), fun j => (h.2 j).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hδε _) (Nat.cast_nonneg _))⟩

private theorem open_works (q : Proposal T H) :
    IsOpen {x : ℝ × (I → ℝ) | q.Works x.1 x.2} := by
  simp only [Works, ofPred_and, ofPred_forall]
  apply IsOpen.inter
  · exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_fst ((continuous_apply i).comp continuous_snd)
  · refine isOpen_iInter_of_finite fun j => isOpen_lt ?_ (by fun_prop)
    unfold cost
    fun_prop

private theorem positive_margin (q : Proposal T H)
    (hp : ∀ i ∈ q.demand, 0 < q.posted i) : ∃ δ : ℝ, 0 < δ ∧ q.Works δ q.posted := by
  have ho : IsOpen {δ : ℝ | q.Works δ q.posted} :=
    q.open_works.preimage (continuous_id.prodMk continuous_const)
  have h0 : q.Works 0 q.posted := ⟨hp, fun j => by simpa [cost] using q.move.cheaper j⟩
  obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨δ / 2, half_pos hδ, hs ?_⟩
  simpa [Metric.mem_ball, abs_of_pos hδ] using half_lt_self hδ

end Proposal

theorem uniform_move_bound (menu : Finset (Proposal T H)) :
    ∃ C : ℕ, ∀ q ∈ menu, q.move.block ≤ C ∧ ∀ j, ∑ k, q.move.count j k ≤ C := by
  let size (q : Proposal T H) := q.move.block + ∑ j, ∑ k, q.move.count j k
  refine ⟨∑ q ∈ menu, size q, fun q hq => ?_⟩
  have h := Finset.single_le_sum (fun i _ => Nat.zero_le (size i)) hq
  refine ⟨(Nat.le_add_right _ _).trans h, fun j => ?_⟩
  exact (Finset.single_le_sum (f := fun i => ∑ k, q.move.count i k)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((Nat.le_add_left _ _).trans h)

variable [Nonempty S] [Nonempty I]

/-- At each failing price vector a uniform saving is possible, using
one of finitely many demand sets and restrictions. -/
theorem finite_menu (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0) (s : Finset I)
    (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (Q : Set (I → ℝ)) (hc : IsCompact Q) (hp : ∀ p ∈ Q, ∀ i, 0 ≤ p i)
    (hn : ∀ p ∈ Q, ∃ i ∈ s, 0 < p i) (hf : ∀ p ∈ Q, ¬ Consistent T p s) (H : ℝ) :
    ∃ menu : Finset (Proposal T H), ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Q, ∃ q ∈ menu, q.demand ⊆ s ∧ q.demand.Nonempty ∧ q.Works δ p := by
  classical
  let J := {q : Proposal T H // q.demand ⊆ s ∧ q.demand.Nonempty} × {δ : ℝ // 0 < δ}
  let U (j : J) := {p : I → ℝ | j.1.val.Works j.2 p}
  have ho (j : J) : IsOpen (U j) :=
    j.1.val.open_works.preimage (continuous_const.prodMk continuous_id)
  have hu : Q ⊆ ⋃ j, U j := by
    intro p h
    let t := s.filter fun i => 0 < p i
    have ht : t.Nonempty := by
      obtain ⟨i, hi, hpi⟩ := hn p h
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpi⟩⟩
    have ht' : ∀ i ∈ t, 0 < p i := fun i hi => (Finset.mem_filter.mp hi).2
    have bad : ¬ Consistent T p t := by
      rintro ⟨d, v, hd, hv, hcap, he⟩
      refine hf p h ⟨d, v, hd, hv, hcap, fun i hi => ?_⟩
      by_cases hpi : 0 < p i
      · exact he i (Finset.mem_filter.mpr ⟨hi, hpi⟩)
      · exact le_antisymm (hcap i) ((le_of_not_gt hpi).trans (Tensor.values_nonneg hd hv _))
    obtain ⟨R⟩ := failed_replacement T hT p (hp p h) t (Finset.sum_pos ht' ht) hpos bad H
    let q : Proposal T H := ⟨t, p, R⟩
    obtain ⟨δ, hδ, hq⟩ := q.positive_margin ht'
    exact mem_iUnion.mpr ⟨(⟨q, Finset.filter_subset _ _, ht⟩, ⟨δ, hδ⟩), hq⟩
  obtain ⟨u, h⟩ := hc.elim_finite_subcover U ho hu
  let v := insert 1 (u.image fun j => j.2.val)
  have hv : v.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨u.image (fun j => j.1.val), v.min' hv, ?_, fun p hp => ?_⟩
  · rcases Finset.mem_insert.mp (v.min'_mem hv) with he | he
    · rw [he]; exact zero_lt_one
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
      exact hj ▸ j.2.property
  · obtain ⟨j, hj, hh⟩ := mem_iUnion₂.mp (h hp)
    have hδ : j.2.val ∈ v := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)
    exact ⟨_, Finset.mem_image_of_mem _ hj, j.1.property.1, j.1.property.2,
      Proposal.Works.mono hh (v.min'_le _ hδ)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Local price tests with a tolerance

A near match is open in the posted prices, even with no scale bound.
On the compact remainder the finite menu gives a uniform improvement.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Set

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [Fintype I]

def NearPrices (T : I → Tensor K S) (s : Finset I) (ρ : ℝ) (p : I → ℝ) : Prop :=
  ∃ P, (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K S D) ∧
    (∀ i, P (T i) < p i + ρ) ∧ ∀ i ∈ s, |p i - P (T i)| < ρ

omit [Nonempty S] in
private theorem near_open (T : I → Tensor K S) (s : Finset I) (ρ : ℝ) :
    IsOpen {p | NearPrices T s ρ p} := by
  let J := {P // P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K S D}
  let U (j : J) := {p : I → ℝ | (∀ i, j.val (T i) < p i + ρ) ∧
    ∀ i ∈ s, |p i - j.val (T i)| < ρ}
  have he : {p | NearPrices T s ρ p} = ⋃ j, U j := by
    ext p
    rw [mem_iUnion]
    exact ⟨fun ⟨P, hP, h⟩ => ⟨⟨P, hP⟩, h⟩, fun ⟨j, h⟩ => ⟨j.val, j.property, h⟩⟩
  rw [he]
  refine isOpen_iUnion fun j => ?_
  simp only [U, ofPred_and, ofPred_forall]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_biInter_finset fun i _ => isOpen_lt (by fun_prop) continuous_const)

theorem menu_dichotomy [Nonempty I] (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0)
    (s : Finset I) (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (a : I → ℝ) (H : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ menu : Finset (Proposal T H), ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Icc 0 a, NearPrices T s ρ p ∨
        ∃ q ∈ menu, q.demand ⊆ s ∧ q.demand.Nonempty ∧ q.Works δ p := by
  let Q := Icc 0 a ∩ {p | NearPrices T s ρ p}ᶜ
  have hc : IsCompact Q := isCompact_Icc.inter_right (near_open T s ρ).isClosed_compl
  have hp : ∀ p ∈ Q, ∀ i, 0 ≤ p i := fun _ h => h.1.1
  have hn (p) (h : p ∈ Q) : ∃ i ∈ s, 0 < p i := by
    by_contra! hz
    refine h.2 ⟨0, .inl rfl, fun i => add_pos_of_nonneg_of_pos (hp p h i) hρ, fun i hi => ?_⟩
    simpa [le_antisymm (hz i hi) (hp p h i)] using hρ
  have hf (p) (h : p ∈ Q) : ¬ Consistent T p s := by
    rintro ⟨d, v, hd, hv, hb, he⟩
    refine h.2 ⟨Tensor.values d v, .inr ⟨d, d, ⟨hd, le_rfl⟩, v, hv, rfl⟩,
      fun i => (hb i).trans_lt (lt_add_of_pos_right _ hρ), fun i hi => ?_⟩
    simpa [he i hi] using hρ
  obtain ⟨m, δ, hd, hm⟩ := finite_menu T hT s hpos Q hc hp hn hf H
  exact ⟨m, δ, hd, fun p hp => (em (NearPrices T s ρ p)).imp_right fun h => hm p ⟨hp, h⟩⟩

variable [DecidableEq S]

/-- A connected core cannot have zero length at every link: it would
transport the full diagonal to a single site at no cost. -/
theorem positive_link (c : S → S → Prop) (hc : ∀ x y, Relation.EqvGen c x y)
    (v : Tensor K S →+* ℝ) (hv : Monotone v) :
    ∃ x y, c x y ∧ 1 < v (Tensor.wire K x y 2) := by
  by_contra! hh
  have hz {x y : S} (h : Relation.EqvGen c x y) : Tensor.dist v x y = 0 := by
    induction h with
    | rel x y h =>
      have he : v (Tensor.wire K x y 2) = 1 := le_antisymm (hh x y h) (by
        simpa using hv (Tensor.one_le_wire K x y (n := 2) (by decide)))
      simp [Tensor.dist, he]
    | refl x => exact Tensor.dist_self _ _
    | symm x y _ ih => rw [Tensor.dist_comm, ih]
    | trans x y z _ _ ih ij =>
      exact le_antisymm (by simpa [ih, ij] using Tensor.dist_triangle v hv x y z)
        (Tensor.dist_nonneg v hv _ _)
  let x := Classical.arbitrary S
  have he := Tensor.price_place_eq v hv id (fun _ => x) (fun s => hz (hc s x))
    (Tensor.shared K Finset.univ 2)
  have h : (Finset.univ.image (fun _ : S => x)) = {x, x} := by ext t; simp [eq_comm]
  rw [Tensor.place_id, Tensor.place_shared, h, Tensor.shared_all] at he
  change v (2 : Tensor K S) = v (Tensor.wire K x x 2) at he
  rw [Tensor.wire_self K x (by decide), map_one, map_ofNat] at he
  norm_num at he

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Repeating a local substitution at a fixed inventory

Only the histogram remains in the outer sum. Sending a selector at
every repetition suffices to pay for all words with that histogram.
The outer alphabet grows polynomially in the repetition count.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset Spectral Stock

def histograms (A : Type) [Fintype A] (m : ℕ) : Finset (A → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : A => range (m + 1))).filter (fun t => ∑ i, t i = m)

theorem mem_histograms {A : Type} [Fintype A] {m : ℕ} {t : A → ℕ} :
    t ∈ histograms A m ↔ ∑ i, t i = m := by
  classical
  rw [histograms, mem_filter]
  refine ⟨And.right, fun h => ⟨Fintype.mem_piFinset.mpr fun i => ?_, h⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le
    ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h))

theorem card_histograms (A : Type) [Fintype A] (m : ℕ) :
    (histograms A m).card ≤ (m + 1) ^ Fintype.card A := by
  classical
  unfold histograms
  refine (card_filter_le _ _).trans_eq ?_
  simp

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S]

omit [Nonempty S] in
/-- Bound each word by its inventory and pay separately for the selector words. -/
theorem word_bound {A : Type} [Fintype A] (V : A → Tensor K S) (m : ℕ)
    {X : Tensor K S} (hX : ∀ h ∈ histograms A m, bundle V h ≤ X) :
    (∑ i, V i) ^ m ≤ (Fintype.card A : Tensor K S) ^ m * X := by
  classical
  let : AddLeftMono (Tensor K S) :=
    ⟨fun c a b h => by rw [add_comm c a, add_comm c b]; exact Tensor.add_le_add_right _ _ _ h⟩
  calc
    _ = ∑ f : Fin m → A, ∏ j, V (f j) := Fintype.sum_pow _ _
    _ ≤ ∑ _ : Fin m → A, X := sum_le_sum fun f _ => by
      let t (i : A) := (univ.filter (fun j => f j = i)).card
      have ht : t ∈ histograms A m := by
        apply mem_histograms.mpr
        simpa only [card_univ, Fintype.card_fin] using
          (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (by simp)).symm
      have h : (∏ j, V (f j)) = bundle V t := by
        rw [← prod_fiberwise' univ f V]
        simp only [prod_const, bundle, t]
      rw [h]
      exact hX t ht
    _ = _ := by simp [nsmul_eq_mul]

namespace Proposal

variable {T : I → Tensor K S} {H : ℝ} [DecidableEq I] (q : Proposal T H)

def orders (j : q.move.letter) : I → ℕ := collect (q.move.good j) (q.move.count j)

def output (u : Finset I) (m : ℕ) (h : q.move.letter → ℕ) (i : I) : ℕ :=
  Stock.copies u (q.move.bits * m) i + ∑ j, q.orders j i * h j

variable [Fintype I]

/-- A comparison of selector inventories suffices to scale a whole batch. -/
theorem batch_scaled (u : Finset I) (hu : (2 : Tensor K S) ≤ ∏ i ∈ u, T i)
    (m n z : ℕ) (hmn : m ≤ n)
    (hcover : ∀ t ∈ histograms q.move.letter (m * z), ∃ h ∈ histograms q.move.letter n,
      bundle (fun j => bundle T (q.orders j)) t ≤ (bundle (fun j => bundle T (q.orders j)) h) ^ z) :
    (bundle T (Stock.copies q.demand (q.move.block * m))) ^ z ≤
      ∑ h ∈ histograms q.move.letter n, (bundle T (q.output u n h)) ^ z := by
  classical
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left _ _ _ h⟩
  let : AddLeftMono (Tensor K S) :=
    ⟨fun c a b h => by rw [add_comm c a, add_comm c b]; exact Tensor.add_le_add_right _ _ _ h⟩
  let V j := bundle T (q.orders j)
  have hv (j) : V j = ∏ k, T (q.move.good j k) ^ q.move.count j k :=
    bundle_collect T (q.move.good j) (q.move.count j)
  have h : (∏ i ∈ q.demand, T i) ^ q.move.block ≤ ∑ j, V j := by
    simp only [hv]
    exact q.move.covers
  have hc : (Fintype.card q.move.letter : Tensor K S) ≤ (∏ i ∈ u, T i) ^ q.move.bits := by
    refine (Tensor.natCast_le q.move.fits).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_left' hu _
  let X := ∑ h ∈ histograms q.move.letter n, (bundle V h) ^ z
  have hX (t) (ht : t ∈ histograms q.move.letter (m * z)) : bundle V t ≤ X := by
    obtain ⟨r, hr, htr⟩ := hcover t ht
    exact htr.trans (single_le_sum (f := fun h => (bundle V h) ^ z) (fun _ _ => Tensor.zero_le _) hr)
  have h₁ : 1 ≤ ∏ i ∈ u, T i := by
    have h₂ := Tensor.natCast_le (K := K) (S := S) (by decide : 1 ≤ 2)
    rw [Nat.cast_one, Nat.cast_ofNat] at h₂
    exact h₂.trans hu
  have hp := pow_le_pow_left' h₁ q.move.bits
  rw [one_pow] at hp
  rw [bundle_copies, pow_mul, ← pow_mul _ m z]
  refine ((pow_le_pow_left' h (m * z)).trans (word_bound V (m * z) hX)).trans ?_
  have hh := (pow_le_pow_left' hc (m * z)).trans (pow_le_pow_right' hp (Nat.mul_le_mul_right z hmn))
  refine (mul_le_mul_left hh X).trans_eq ?_
  unfold X
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  unfold output
  rw [bundle_add, bundle_copies, bundle_sum, mul_pow, pow_mul, pow_mul]
  rfl

theorem batch (u : Finset I) (hu : (2 : Tensor K S) ≤ ∏ i ∈ u, T i) (m : ℕ) :
    bundle T (Stock.copies q.demand (q.move.block * m)) ≤
      ∑ h ∈ histograms q.move.letter m, bundle T (q.output u m h) := by
  simpa only [pow_one] using q.batch_scaled u hu m m 1 le_rfl
    (fun t ht => ⟨t, by simpa using ht, by rw [pow_one]; exact le_refl _⟩)

omit [Nonempty S] in
theorem batch_cost (u : Finset I) (p : I → ℝ) {δ : ℝ}
    (hw : q.Works δ p) (hu : ∑ i ∈ u, p i ≤ H)
    {m : ℕ} {h : q.move.letter → ℕ} (hh : h ∈ histograms q.move.letter m) :
    total p (q.output u m h) ≤ (q.move.block * m : ℕ) * ((∑ i ∈ q.demand, p i) - δ) := by
  have hh' : ∑ j, (h j : ℝ) = m := by exact_mod_cast mem_histograms.mp hh
  let v := (∑ i ∈ q.demand, p i) - δ
  have hj (j : q.move.letter) : total p (q.orders j) ≤ q.move.block * v - q.move.bits * H := by
    rw [orders, total_collect]
    exact (le_sub_iff_add_le).mpr (hw.2 j).le
  unfold output
  rw [total_add, total_copies, total_sum]
  calc
    _ ≤ (q.move.bits * m : ℕ) * H + ∑ j, (q.move.block * v - q.move.bits * H) * (h j : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
        (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hj j) (Nat.cast_nonneg _))
    _ = _ := by rw [← mul_sum, hh']; unfold v; push_cast; ring

end Proposal
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # An inventory change with an outcome-dependent supply -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

structure Intervention (I E : Type) where
  choice : Type
  [finiteChoice : Fintype choice]
  take : I → ℕ
  put : choice → I → ℕ
  core : choice → E → ℕ

attribute [instance] Intervention.finiteChoice

namespace Intervention

variable {I E : Type} (q : Intervention I E)

def next (z : I → ℕ) (j : q.choice) (i : I) := z i - q.take i + q.put j i

def cost [Fintype E] (j : q.choice) : ℕ := ∑ e, q.core j e

open Spectral Stock

variable {K S : Type} [Field K] [Fintype S] [Fintype I] [Fintype E]

def Covers (T : I → Tensor K S) (V : E → Tensor K S) : Prop :=
  bundle T q.take ≤ ∑ j, bundle T (q.put j) * bundle V (q.core j)

theorem covers_next {T : I → Tensor K S} {V : E → Tensor K S} (h : q.Covers T V)
    (z : I → ℕ) (hz : q.take ≤ z) :
    bundle T z ≤ ∑ j, bundle T (q.next z j) * bundle V (q.core j) := by
  let x := fun i => z i - q.take i
  calc
    _ = bundle T x * bundle T q.take := by
      rw [← bundle_add, show (fun i => x i + q.take i) = z from funext fun i => Nat.sub_add_cancel (hz i)]
    _ ≤ bundle T x * ∑ j, bundle T (q.put j) * bundle V (q.core j) := Tensor.mul_le_mul_left _ _ _ h
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, ← bundle_add]
      rfl

end Intervention
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # Posting a batch of local orders to a shared inventory -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Stock Finset

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J]

namespace Intervention

/-- Linear saving for each outcome, and the per-commodity volume limit.
Only positive-price stock may be consumed. -/
def Efficient (q : Intervention I E) (p : I → ℝ) (δ : ℝ) (B m : ℕ) : Prop :=
  (∀ i, q.take i ≤ B * m ∧ (q.take i ≠ 0 → δ ≤ p i)) ∧
  ∀ j, (∀ i, q.put j i ≤ B * m) ∧
    total p (q.put j) + q.cost j + m * δ ≤ total p q.take

def affects (q : Intervention I E) (i : I) : Prop :=
  q.take i ≠ 0 ∨ ∃ j, q.put j i ≠ 0

end Intervention

namespace Stock

omit [Fintype I] in
theorem collect_nonzero [DecidableEq I] {g : J → I} {x : J → ℕ} {i : I}
    (h : collect g x i ≠ 0) : ∃ j, g j = i ∧ x j ≠ 0 := by
  obtain ⟨j, hj, hn⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, (mem_filter.mp hj).2, hn⟩

omit [Fintype I] in
theorem collect_inj [DecidableEq I] {g : J → I} (hg : Function.Injective g)
    (x : J → ℕ) (j : J) : collect g x (g j) = x j := by
  unfold collect
  exact sum_eq_single j (fun k hk hn => (hn (hg (mem_filter.mp hk).2)).elim) (by simp)

theorem total_split (p : I → ℝ) (x : I ⊕ E → ℕ) :
    total (Sum.elim p (fun _ => 1)) x = total p (x ∘ Sum.inl) + (∑ e, x (.inr e) : ℕ) := by
  simp [total, Fintype.sum_sum_type]

theorem bundle_split {R : Type*} [CommMonoid R] (T : I ⊕ E → R) (x : I ⊕ E → ℕ) :
    bundle T x = bundle (T ∘ Sum.inl) (x ∘ Sum.inl) * bundle (T ∘ Sum.inr) (x ∘ Sum.inr) :=
  Fintype.prod_sum_type _

end Stock

namespace Proposal

variable {K S : Type} [Field K] [Fintype S] {T : J → Tensor K S} {H : ℝ}
  [DecidableEq I] [DecidableEq E] [DecidableEq J]
  (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m : ℕ)

def trade : Intervention I E where
  choice := ↥(histograms q.move.letter m)
  take := collect g (Stock.copies q.demand (q.move.block * m)) ∘ Sum.inl
  put j := collect g (q.output u m j.val) ∘ Sum.inl
  core j := collect g (q.output u m j.val) ∘ Sum.inr

omit [Fintype I] [Fintype E] in
theorem trade_support {i : I} (h : (q.trade g u m).affects i) : ∃ j, g j = .inl i := by
  rcases h with h | ⟨_, h⟩ <;>
    obtain ⟨j, hj, _⟩ := collect_nonzero h <;> exact ⟨j, hj⟩

omit [Fintype I] [Fintype E] in
theorem take_core (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i) (e : E) :
    collect g (Stock.copies q.demand (q.move.block * m)) (.inr e) = 0 := by
  by_contra h
  obtain ⟨j, hj, hn⟩ := collect_nonzero h
  obtain ⟨i, hi⟩ := hd j (by by_contra h; simp [Stock.copies, h] at hn)
  rw [hi] at hj
  contradiction

theorem trade_efficient (hg : Function.Injective g)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i)
    (hu : ∀ j ∈ u, ∃ e, g j = .inr e) (hc : (u.card : ℝ) ≤ H)
    {p : I → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : q.Works δ (Sum.elim p (fun _ => 1) ∘ g))
    {B : ℕ} (hb : q.move.block ≤ B) (ho : ∀ j, ∑ k, q.move.count j k ≤ B) :
    (q.trade g u m).Efficient p δ B m := by
  let P : I ⊕ E → ℝ := Sum.elim p (fun _ => 1)
  have hcore : ∑ i ∈ u, (P ∘ g) i ≤ H := by
    refine le_trans ?_ hc
    rw [show (u.card : ℝ) = ∑ _ ∈ u, (1 : ℝ) by simp]
    apply sum_le_sum
    intro j hj
    obtain ⟨e, he⟩ := hu j hj
    simp [P, he]
  constructor
  · intro i
    by_cases hz : (q.trade g u m).take i = 0
    · simp [hz]
    obtain ⟨j, hj, hne⟩ := collect_nonzero hz
    have hjd : j ∈ q.demand := by by_contra h; simp [Stock.copies, h] at hne
    refine ⟨?_, fun _ => ?_⟩
    · change collect g _ (.inl i) ≤ _
      rw [← hj, collect_inj hg, Stock.copies, if_pos hjd]
      exact Nat.mul_le_mul_right m hb
    · simpa [hj] using (hw.1 j hjd).le
  intro h
  constructor
  · intro i
    by_cases hz : (q.trade g u m).put h i = 0
    · simp [hz]
    obtain ⟨j, hj, _⟩ := collect_nonzero hz
    have hju : j ∉ u := by
      intro hj'
      obtain ⟨e, he⟩ := hu j hj'
      rw [hj] at he
      contradiction
    change collect g _ (.inl i) ≤ _
    rw [← hj, collect_inj hg, output, Stock.copies, if_neg hju, zero_add]
    calc
      _ ≤ ∑ k, B * h.val k := by
        apply sum_le_sum
        intro k _
        apply Nat.mul_le_mul_right
        exact (sum_le_sum_of_subset (filter_subset _ _)).trans (ho k)
      _ = _ := by rw [← mul_sum, mem_histograms.mp h.property]
  · have hs := q.batch_cost u (P ∘ g) hw hcore h.property
    have hy : total p (q.trade g u m).take = (q.move.block * m : ℕ) * ∑ j ∈ q.demand, (P ∘ g) j := by
      rw [← total_copies, ← total_collect, total_split]
      simp only [q.take_core g m hd, sum_const_zero, Nat.cast_zero, add_zero]
      rfl
    rw [← total_collect, total_split] at hs
    change total p ((q.trade g u m).put h) + (q.trade g u m).cost h ≤ _ at hs
    have hm : (m : ℝ) ≤ (q.move.block * m : ℕ) := by
      exact_mod_cast Nat.le_mul_of_pos_left m q.move.positive
    linarith only [hs, hy, mul_le_mul_of_nonneg_right hm hδ]

end Proposal
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Simultaneous inventory changes

Bounded overlap suffices. A smaller batch per center allows all
selected centers to act simultaneously, without choosing a packing.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Intervention

open Stock Spectral Finset

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J] [DecidableEq J]
variable (q : J → Intervention I E)

def parallel : Intervention I E where
  choice := ∀ j, (q j).choice
  take i := ∑ j, (q j).take i
  put u i := ∑ j, (q j).put (u j) i
  core u e := ∑ j, (q j).core (u j) e

def Overlap (N : ℕ) : Prop :=
  ∀ i, ∃ U : Finset J, U.card ≤ N ∧ ∀ j, (q j).affects i → j ∈ U

theorem parallel_covers {K S : Type} [Field K] [Fintype S]
    {T : I → Tensor K S} {V : E → Tensor K S} (h : ∀ j, (q j).Covers T V) :
    (parallel q).Covers T V := by
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left _ _ _ h⟩
  have hb {A : Type} [Fintype A] (t : A → Tensor K S) (z : J → A → ℕ) :
      bundle t (fun i => ∑ j, z j i) = ∏ j, bundle t (z j) := by
    simpa only [mul_one, pow_one] using bundle_sum t z (fun _ => 1)
  unfold Covers parallel
  simp only [hb, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j c => bundle T ((q j).put c) * bundle V ((q j).core c))]
  exact Finset.prod_le_prod' fun j _ => h j

theorem parallel_bounds {N B m : ℕ} {p : I → ℝ} {δ : ℝ}
    (ho : Overlap q N) (h : ∀ j, (q j).Efficient p δ B m) (i : I) :
    (parallel q).take i ≤ N * (B * m) ∧ ((parallel q).take i ≠ 0 → δ ≤ p i) ∧
      ∀ u, (parallel q).put u i ≤ N * (B * m) := by
  obtain ⟨U, hu, hl⟩ := ho i
  have bound (f : J → ℕ) (hf : ∀ j, f j ≤ B * m) (hs : ∀ j, f j ≠ 0 → (q j).affects i) :
      ∑ j, f j ≤ N * (B * m) := by
    rw [← sum_subset (subset_univ U) (fun j _ hj => Classical.byContradiction
      (fun h => hj (hl j (hs j h))))]
    refine (sum_le_sum (fun j _ => hf j)).trans ?_
    simpa using Nat.mul_le_mul_right (B * m) hu
  refine ⟨bound _ (fun j => ((h j).1 i).1) (fun _ => Or.inl), ?_, ?_⟩
  · intro ht
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero ht
    exact ((h j).1 i).2 hj
  · intro u
    exact bound _ (fun j => ((h j).2 (u j)).1 i) (fun j h => .inr ⟨u j, h⟩)

theorem parallel_saving {B m : ℕ} {p : I → ℝ} {δ : ℝ}
    (h : ∀ j, (q j).Efficient p δ B m) (u : (parallel q).choice) :
    total p ((parallel q).put u) + (parallel q).cost u + Fintype.card J * ((m : ℝ) * δ) ≤
      total p (parallel q).take := by
  have hp (z : J → I → ℕ) : total p (fun i => ∑ j, z j i) = ∑ j, total p (z j) := by
    simpa using total_sum p z (fun _ => 1)
  have hc : (parallel q).cost u = ∑ j, (q j).cost (u j) := sum_comm
  rw [hc, Nat.cast_sum]
  change total p (fun i => ∑ j, (q j).put (u j) i) + _ + _ ≤ total p (fun i => ∑ j, (q j).take i)
  rw [hp, hp]
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => ((h j).2 (u j)).2)

/-- The account drops by the linear saving minus a quadratic error. -/
theorem parallel_change {N B m M : ℕ} (d : I → ℕ) (hd : ∀ i, d i ≤ M) {a : I → ℝ} {z : I → ℕ} {μ δ : ℝ} (hμ : 0 < μ)
    (ho : Overlap q N) (h : ∀ j, (q j).Efficient (fun i => price μ (a i) (z i)) δ B m)
    (hs : (N * (B * m) : ℕ) ≤ μ * δ) :
    (parallel q).take ≤ z ∧ ∀ u,
      potential μ a ((parallel q).next z u + d) + (parallel q).cost u +
        Fintype.card J * ((m : ℝ) * δ) ≤
        potential μ a z + total (fun i => price μ (a i) (z i)) d +
          Fintype.card I * (((N * (B * m) : ℕ) : ℝ) + M) ^ 2 / (2 * μ) := by
  let Q := parallel q
  let t : ℝ := (N * (B * m) : ℕ)
  have ht (i) : (Q.take i : ℝ) ≤ t := Nat.cast_le.mpr (parallel_bounds q ho h i).1
  have hz : Q.take ≤ z := by
    intro i
    by_cases he : Q.take i = 0
    · simp [he]
    apply (Nat.cast_le (α := ℝ)).mp
    refine (ht i).trans (hs.trans ?_)
    exact (mul_le_mul_of_nonneg_left ((parallel_bounds q ho h i).2.1 he) hμ.le).trans
      (mul_price_le hμ)
  refine ⟨hz, fun u => ?_⟩
  let p i := price μ (a i) (z i)
  let y := Q.next z u + d
  have diff (i) : (y i : ℝ) - z i = (Q.put u i : ℝ) - Q.take i + d i := by
    simp only [y, Pi.add_apply, next, Nat.cast_add, Nat.cast_sub (hz i)]
    ring
  have linear : (∑ i, p i * ((y i : ℝ) - z i)) = total p (Q.put u) - total p Q.take + total p d := by
    simp only [diff, total, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have error : (∑ i, ((y i : ℝ) - z i) ^ 2) ≤ Fintype.card I * (t + M) ^ 2 := by
    rw [show (Fintype.card I : ℝ) * (t + M) ^ 2 = ∑ _ : I, (t + M) ^ 2 by simp]
    apply sum_le_sum
    intro i _
    rw [diff]
    have hk : (Q.put u i : ℝ) ≤ t := Nat.cast_le.mpr ((parallel_bounds q ho h i).2.2 u)
    have hi : (d i : ℝ) ≤ M := Nat.cast_le.mpr (hd i)
    nlinarith only [hk, ht i, hi, Nat.cast_nonneg (α := ℝ) (Q.take i), Nat.cast_nonneg (α := ℝ) (Q.put u i),
      Nat.cast_nonneg (α := ℝ) (d i)]
  have inc := potential_increment (z := z) (y := y) (a := a) hμ
  rw [linear] at inc
  have red := parallel_saving q h u
  change total p (Q.put u) + Q.cost u + _ ≤ total p Q.take at red
  change potential μ a y + Q.cost u + _ ≤ potential μ a z + total p d + Fintype.card I * (t + M) ^ 2 / (2 * μ)
  linarith only [inc, red, div_le_div_of_nonneg_right error (by positivity : 0 ≤ 2 * μ)]

theorem parallel_gain {N B m : ℕ} {a : I → ℝ} {z : I → ℕ} {μ δ : ℝ} (hμ : 0 < μ)
    (ho : Overlap q N) (h : ∀ j, (q j).Efficient (fun i => price μ (a i) (z i)) δ B m)
    (hs : (N * (B * m) : ℕ) ≤ μ * δ) :
    (parallel q).take ≤ z ∧ ∀ u,
      potential μ a ((parallel q).next z u) + (parallel q).cost u +
        Fintype.card J * ((m : ℝ) * δ) ≤
        potential μ a z + Fintype.card I * (N * (B * m) : ℕ) ^ 2 / (2 * μ) := by
  simpa [total] using parallel_change q 0 (M := 0) (fun _ => le_rfl) hμ ho h hs

end OAI.LinearAlgebra.MatrixExponent.Routing.Intervention
end

/-!
# Paying for an inventory protocol

Reserve the payload not yet injected. Injecting a tranche only changes
the accounting, since all reserved copies are present in the actual
inventory. Only interventions create branches. The initial account and
the saving per intervention give a uniform depth bound.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset Stock

variable {I E : Type} [Fintype I] [Fintype E]

inductive Plan (a : I → ℝ) (P : Intervention I E → Prop) (budget : ℝ) :
    ℕ → (I → ℕ) → ℝ → Prop
  | close {k z u} : u + total a z ≤ budget → Plan a P budget k z u
  | step {k z u} (q : Intervention I E) : P q → q.take ≤ z →
      (∀ j, Plan a P budget k (q.next z j) (u + q.cost j)) → Plan a P budget (k + 1) z u

variable [DecidableEq I] {a : I → ℝ} {μ C : ℝ} (L : Finset I)

private theorem injection (z : I → ℕ) (n : ℕ) (hμ : 0 < μ) (hn : (n : ℝ) ≤ μ)
    (hp : ∑ i ∈ L, price μ (a i) (z i) ≤ C * L.card) :
    potential μ a (z + Stock.copies L n) ≤ potential μ a z + (C + 1) * L.card * n := by
  let p i := price μ (a i) (z i)
  have hi (i : I) : value μ (a i) ((z + Stock.copies L n) i) ≤
      value μ (a i) (z i) + (if i ∈ L then (p i + 1) * n else 0) := by
    by_cases h : i ∈ L
    · simp only [Pi.add_apply, Stock.copies, if_pos h, Nat.cast_add]
      refine (value_increment (z := (z i : ℝ)) hμ).trans ?_
      have he : (n : ℝ) ^ 2 / (2 * μ) ≤ n := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [add_sub_cancel_left]
      unfold p
      linarith
    · simp [Stock.copies, h]
  have h := sum_le_sum (s := univ) fun i _ => hi i
  simp only [sum_add_distrib, sum_ite_mem, univ_inter, ← sum_mul, sum_const,
    nsmul_eq_mul, mul_one] at h
  change potential μ a _ ≤ potential μ a _ + _ at h
  exact h.trans (by gcongr; linarith)

theorem plan {P : Intervention I E → Prop} (w k : ℕ) (hμ : 1 ≤ μ)
    (ha : ∀ i, 0 ≤ a i) (hC : 0 ≤ C) {s : ℝ}
    (hcap : μ * (∑ i, a i ^ 2) ≤ 2 * L.card * w)
    (hk : (C + 1) * L.card * w < k * s)
    (act : ∀ z : I → ℕ, C * L.card < ∑ i ∈ L, price μ (a i) (z i) →
      ∃ q, P q ∧ q.take ≤ z ∧ ∀ j,
        potential μ a (q.next z j) + q.cost j + s ≤ potential μ a z) :
    Plan a P ((C + 2) * L.card * w) k (Stock.copies L w) 0 := by
  let r := (C + 1) * (L.card : ℝ)
  have hμ' : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have aux (t : ℕ) : ∀ v : ℕ, ∀ (z : I → ℕ) (u : ℝ),
      potential μ a z + r * v < t * s →
      u + potential μ a z + r * v ≤ r * w →
      Plan a P ((C + 2) * L.card * w) t (z + Stock.copies L v) u := by
    induction t with
    | zero =>
      intro v z u h _
      simp only [Nat.cast_zero, zero_mul] at h
      exact (h.not_ge (add_nonneg (potential_nonneg hμ' ha) (by unfold r; positivity))).elim
    | succ t ih =>
      intro v
      induction v using Nat.strong_induction_on with
      | h v prev =>
        intro z u ht hu
        by_cases hv : v = 0
        · subst v
          rw [show Stock.copies L 0 = 0 by ext i; simp [Stock.copies], add_zero]
          apply Plan.close
          have h : total a z ≤ potential μ a z + μ * (∑ i, a i ^ 2) / 2 := by
            simpa only [total, mul_comm] using potential_close (z := z) (a := a) hμ'
          simp only [Nat.cast_zero, mul_zero, add_zero, r] at hu
          linarith only [hu, h, hcap]
        by_cases hp : ∑ i ∈ L, price μ (a i) (z i) ≤ C * L.card
        · let n := min v ⌊μ⌋₊
          have hn0 : 0 < n := lt_min (by omega) (Nat.floor_pos.mpr hμ)
          have hnv : n ≤ v := min_le_left _ _
          have hn : (n : ℝ) ≤ μ := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hμ'.le)
          have hin := injection L z n hμ' hn hp
          change _ ≤ potential μ a z + r * n at hin
          have he : z + Stock.copies L v = (z + Stock.copies L n) + Stock.copies L (v - n) := by
            funext i
            by_cases e : i ∈ L <;> simp [Stock.copies, e]
            omega
          rw [he]
          apply prev (v - n) (by omega)
          · rw [Nat.cast_sub hnv]
            linarith only [hin, ht]
          · rw [Nat.cast_sub hnv]
            linarith only [hin, hu]
        · obtain ⟨q, hq, hz, hd⟩ := act z (lt_of_not_ge hp)
          apply Plan.step (z := z + Stock.copies L v) q hq (fun i => (hz i).trans (Nat.le_add_right _ _))
          intro j
          have he : q.next (z + Stock.copies L v) j = q.next z j + Stock.copies L v := by
            funext i
            have htake : q.take i ≤ z i := hz i
            simp only [Intervention.next, Pi.add_apply]
            omega
          rw [he]
          apply ih
          · rw [Nat.cast_succ] at ht
            linarith only [ht, hd j, Nat.cast_nonneg (α := ℝ) (q.cost j)]
          · have hs : 0 ≤ s := by
              by_contra! bad
              have : 0 ≤ (C + 1) * (L.card : ℝ) * w := by positivity
              exact (this.trans_lt hk).not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) bad.le)
            linarith only [hu, hd j, hs]
  simpa using aux k w 0 0 (by simpa only [potential_zero ha, zero_add] using hk)
    (by simp [potential_zero ha])

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Routing.Control.Decor -/
/-!
# Finite observations of a pointed group action

A query compares the labels obtained by two fixed actions on the
center. A function of finitely many such comparisons is local. This
property is preserved by finite tuples and by moving the center.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical

structure Root (G : Type) [Group G] where
  site : Type
  [act : MulAction G site]
  center : site

attribute [instance] Root.act

namespace Root

variable {G : Type} [Group G] {X Y : Type*}

def label (r : Root G) (a : G) : r.site := a • r.center

def shift (a : G) (r : Root G) : Root G := ⟨r.site, r.label a⟩

def see (r : Root G) (a b : G) : Bool := decide (r.label a = r.label b)

def Agree (E : Finset G) (r s : Root G) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, r.see a b = s.see a b

def Local (f : Root G → X) : Prop :=
  ∃ E : Finset G, ∀ r s, Agree E r s → f r = f s

theorem Agree.mono {E D : Finset G} {r s : Root G} (h : Agree E r s) (hd : D ⊆ E) :
    Agree D r s := fun _ ha _ hb => h _ (hd ha) _ (hd hb)

theorem local_see (a b : G) : Local (fun r : Root G => r.see a b) :=
  ⟨{a, b}, fun _ _ h => h a (by simp) b (by simp)⟩

theorem Local.map {f : Root G → X} (h : Local f) (g : X → Y) : Local (g ∘ f) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, fun r s he => congrArg g (hE r s he)⟩

theorem Local.pair {f : Root G → X} {g : Root G → Y} (h : Local f) (k : Local g) :
    Local (fun r => (f r, g r)) := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨D, hD⟩ := k
  exact ⟨E ∪ D, fun r s he => Prod.ext (hE r s (he.mono Finset.subset_union_left))
    (hD r s (he.mono Finset.subset_union_right))⟩

theorem local_pi {J : Type*} [Finite J] {V : J → Type*} {f : Root G → ∀ j, V j}
    (h : ∀ j, Local (fun r => f r j)) : Local f := by
  let _ := Fintype.ofFinite J
  choose E hE using h
  exact ⟨Finset.univ.biUnion E, fun r s he => funext fun j =>
    hE j r s (he.mono (Finset.subset_biUnion_of_mem _ (Finset.mem_univ j)))⟩

theorem Local.shift {f : Root G → X} (h : Local f) (a : G) : Local (f ∘ Root.shift a) := by
  obtain ⟨E, hE⟩ := h
  refine ⟨E.image (· * a), fun r s he => hE _ _ ?_⟩
  intro x hx y hy
  have hh := he _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
  simp only [see, label, Root.shift, mul_smul] at hh ⊢
  exact hh

theorem Local.of_eq {f : Root G → X} {g : Root G → Y}
    (h : Local f) (hg : ∀ r s, f r = f s → g r = g s) : Local g := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, fun r s he => hg r s (hE r s he)⟩

end Root
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Local observations with an input record at each site
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical

structure Decor (G : Type) [Group G] (q : ℕ) extends Root G where
  mark : site → Fin (2 ^ q)

namespace Decor

variable {G : Type} [Group G] {q : ℕ} {X Y : Type*}

def Local (f : Decor G q → X) : Prop :=
  ∃ E : Finset G, ∀ x y, Root.Agree E x.toRoot y.toRoot →
    (∀ a ∈ E, x.mark (x.label a) = y.mark (y.label a)) → f x = f y

theorem local_root {f : Root G → X} (h : Root.Local f) :
    Local (fun x : Decor G q => f x.toRoot) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, fun x y he _ => hE x.toRoot y.toRoot he⟩

theorem local_mark (a : G) : Local (fun x : Decor G q => x.mark (x.label a)) :=
  ⟨{a}, fun _ _ _ h => h a (Finset.mem_singleton_self _)⟩

theorem Local.map {f : Decor G q → X} (h : Local f) (g : X → Y) : Local (g ∘ f) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, fun x y he hv => congrArg g (hE x y he hv)⟩

theorem Local.pair {f : Decor G q → X} {g : Decor G q → Y} (h : Local f) (k : Local g) :
    Local (fun r => (f r, g r)) := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨D, hD⟩ := k
  exact ⟨E ∪ D, fun r s he hv =>
    Prod.ext (hE _ _ (he.mono Finset.subset_union_left) fun a ha => hv a (Finset.mem_union_left _ ha))
      (hD _ _ (he.mono Finset.subset_union_right) fun a ha => hv a (Finset.mem_union_right _ ha))⟩

theorem local_pi {J : Type*} [Finite J] {V : J → Type*} {f : Decor G q → ∀ j, V j}
    (h : ∀ j, Local (fun r => f r j)) : Local f := by
  let _ := Fintype.ofFinite J
  choose E hE using h
  refine ⟨Finset.univ.biUnion E, fun r s he hv => funext fun j => ?_⟩
  have hj := Finset.subset_biUnion_of_mem E (Finset.mem_univ j)
  exact hE j r s (he.mono hj) (fun a ha => hv a (hj ha))

end Decor
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Commodities local to a single ball

A shape records the endpoints of a payload and the available core
links. Extra commodities range over all placements of finitely many
tensor types. The core links are supplies only.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped Classical

structure BallShape (B : Type) where
  src : B
  dst : B
  edges : Finset (B × B)
  flip : ∀ a b, (a, b) ∈ edges → (b, a) ∈ edges
  connected : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ edges) a b

namespace BallShape

variable {B S K : Type} [Fintype B] [Fintype S] [Field K]

instance : Finite (BallShape B) :=
  Finite.of_injective (fun b => (b.src, b.dst, b.edges)) (by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    cases h
    rfl)

variable [DecidableEq B] [DecidableEq S] (b : BallShape B) (A : Finset (Tensor K S))

abbrev Requests (B : Type) (A : Finset (Tensor K S)) := Option ((S → B) × Fin A.card)
abbrev Goods := Requests B A ⊕ b.edges

def tensor : b.Goods A → Tensor K B
  | .inl none => Tensor.wire K b.src b.dst 2
  | .inl (some (z, i)) => Tensor.place z (A.equivFin.symm i).val
  | .inr e => Tensor.wire K e.val.1 e.val.2 2

def rates (v : ℝ) (x : (S → B) → Tensor K S → ℝ) : b.Goods A → ℝ
  | .inl none => v
  | .inl (some (z, i)) => x z (A.equivFin.symm i).val
  | .inr _ => 1

def demands : Finset (b.Goods A) := Finset.univ.map Function.Embedding.inl
def links : Finset (b.Goods A) := Finset.univ.map Function.Embedding.inr

/-- One binary broadcast uses at most one bit on every core link. -/
theorem broadcast : (2 : Tensor K B) ≤ ∏ i ∈ b.links A, b.tensor A i := by
  let _ : Nonempty B := ⟨b.src⟩
  simp only [links, Finset.prod_map]
  apply Tensor.connected K (fun e : b.edges => e.val.1) (fun e => e.val.2)
  intro U hn hu
  by_contra! hh
  have stable (x y : B) (h : (x, y) ∈ b.edges) : x ∈ U → y ∈ U := hh ⟨(x, y), h⟩
  have eqv {x y : B} (h : Relation.EqvGen (fun x y => (x, y) ∈ b.edges) x y) :
      x ∈ U ↔ y ∈ U := by
    induction h with
    | rel x y h => exact ⟨stable x y h, stable y x (b.flip x y h)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨x, hx⟩ := hn
  exact hu (Finset.eq_univ_of_forall fun y => (eqv (b.connected x y)).mp hx)

theorem nonzero [Nonempty S] (ha : 0 ∉ A) (i : b.Goods A) : b.tensor A i ≠ 0 := by
  let _ : Nonempty B := ⟨b.src⟩
  suffices 1 ≤ b.tensor A i from fun he =>
    one_ne_zero (le_antisymm (he ▸ this) (Tensor.zero_le _))
  rcases i with (_ | ⟨z, j⟩) | e
  · exact Tensor.one_le_wire K _ _ (by decide)
  · have h : (A.equivFin.symm j).val ≠ 0 := ne_of_mem_of_not_mem (A.equivFin.symm j).property ha
    exact (Tensor.place_one z).symm.le.trans (Tensor.place_mono z (Tensor.one_le _ h))
  · exact Tensor.one_le_wire K _ _ (by decide)

theorem menu [Nonempty S] (ha : 0 ∉ A) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : Finset (Proposal (b.tensor A) b.edges.card), ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Set.Icc 0 (fun _ => M), NearPrices (b.tensor A) (b.demands A) ρ p ∨
        ∃ q ∈ m, q.demand ⊆ b.demands A ∧ q.demand.Nonempty ∧ q.Works δ p := by
  let _ : Nonempty B := ⟨b.src⟩
  apply menu_dichotomy (b.tensor A) (b.nonzero A ha) (b.demands A) _ _ _ hρ
  intro v hv
  obtain ⟨i, j, h, h'⟩ := positive_link _ b.connected v hv
  exact ⟨.inr ⟨(i, j), h⟩, h'⟩

end BallShape
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# One finite menu for all shapes of bounded order
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped Classical

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]

abbrev Shape (N : ℕ) := Σ n : Fin (N + 1), BallShape (Fin n.val)

namespace Shape
variable {N : ℕ} (b : Shape N) (A : Finset (Tensor K S))

abbrev Move := Proposal (b.2.tensor A) b.2.edges.card

def small (C : ℕ) (q : b.Move A) : Prop :=
  q.move.block ≤ C ∧ ∀ j, ∑ i, q.move.count j i ≤ C

end Shape

structure Atlas (N : ℕ) (A : Finset (Tensor K S)) (M ρ : ℝ) where
  menu : (b : Shape N) → Finset (b.Move A)
  margin : ℝ
  positive : 0 < margin
  capacity : ℕ
  small : ∀ b, ∀ q ∈ menu b, b.small A capacity q
  detect : ∀ b, ∀ p ∈ Set.Icc 0 (fun _ => M), NearPrices (b.2.tensor A) (b.2.demands A) ρ p ∨
    ∃ q ∈ menu b, q.demand ⊆ b.2.demands A ∧ q.demand.Nonempty ∧ q.Works margin p

theorem atlas [Nonempty S] (N : ℕ) (A : Finset (Tensor K S)) (hA : 0 ∉ A) (M : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) : Nonempty (Atlas N A M ρ) := by
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  choose m d hd hm using fun b : Shape N => b.2.menu A hA M hρ
  choose c hc using fun b : Shape N => uniform_move_bound (m b)
  let s := insert 1 (Finset.univ.image d)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨⟨m, s.min' hs, ?_, ∑ b, c b, ?_, ?_⟩⟩
  · rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨b, _, e⟩ := Finset.mem_image.mp h
      exact e ▸ hd b
  · intro b q hq
    have h := Finset.single_le_sum (fun i _ => Nat.zero_le (c i)) (Finset.mem_univ b)
    exact ⟨(hc b q hq).1.trans h, fun j => ((hc b q hq).2 j).trans h⟩
  · intro b p hp
    rcases hm b p hp with h | ⟨q, hq, h₁, h₂, h₃⟩
    · exact .inl h
    have h : d b ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    exact .inr ⟨q, hq, h₁, h₂, h₃.mono (s.min'_le _ h)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # Placing local trades across a larger set of sites -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Proposal

open Spectral Stock Finset

variable {K S B I E J : Type} [Field K] [Fintype S] [Fintype B] [DecidableEq S]
  [DecidableEq B] [Nonempty S] [Fintype I] [Fintype E] [Fintype J]
  [DecidableEq I] [DecidableEq E] [DecidableEq J] {T : J → Tensor K S} {H : ℝ}

/-- Demand and supply can use different numbers of blocks, provided
there is a local comparison with the corresponding inventories. -/
theorem place_trade (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m l : ℕ)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i)
    (T' : J → Tensor K S) (n : S → B) (U : I ⊕ E → Tensor K B)
    (he : ∀ j, Tensor.place n (T' j) = U (g j))
    (cmp : bundle T' (Stock.copies q.demand (q.move.block * m)) ≤
      ∑ h ∈ histograms q.move.letter l, bundle T' (q.output u l h)) :
    ({ q.trade g u l with take := (q.trade g u m).take } : Intervention I E).Covers
      (U ∘ Sum.inl) (U ∘ Sum.inr) := by
  classical
  let F : Tensor K S →* Tensor K B :=
    { toFun := Tensor.place n
      map_one' := Tensor.place_one n
      map_mul' := Tensor.place_mul n }
  have hs (v : Finset (q.move.letter → ℕ)) (z : (q.move.letter → ℕ) → Tensor K S) :
      F (∑ i ∈ v, z i) ≤ ∑ i ∈ v, F (z i) := by
    induction v using Finset.induction_on with
    | empty => rw [sum_empty, sum_empty]; exact (Tensor.place_zero n).le
    | insert i v hi ih =>
      rw [sum_insert hi, sum_insert hi, add_comm (z i), add_comm (F (z i))]
      exact (Tensor.place_add_le n _ _).trans (Tensor.add_le_add_right _ _ _ ih)
  have hb (z : J → ℕ) :
      F (bundle T' z) = bundle (U ∘ Sum.inl) (collect g z ∘ Sum.inl) *
        bundle (U ∘ Sum.inr) (collect g z ∘ Sum.inr) := by
    rw [← bundle_split, bundle_collect, bundle, map_prod]
    apply prod_congr rfl
    intro j _
    rw [map_pow]
    exact congrArg (· ^ z j) (he j)
  have ht : bundle (U ∘ Sum.inl) (q.trade g u m).take =
      F (bundle T' (Stock.copies q.demand (q.move.block * m))) := by
    rw [hb, show bundle (U ∘ Sum.inr) (collect g (Stock.copies q.demand (q.move.block * m)) ∘ Sum.inr)
      = 1 by simp [bundle, q.take_core g m hd], mul_one]
    rfl
  unfold Intervention.Covers
  rw [ht]
  refine ((Tensor.place_mono n cmp).trans (hs _ _)).trans_eq ?_
  rw [← sum_coe_sort]
  exact sum_congr rfl fun h _ => hb _

theorem trade_covers (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m : ℕ)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i) (hu : (2 : Tensor K S) ≤ ∏ j ∈ u, T j)
    (n : S → B) (U : I ⊕ E → Tensor K B) (he : ∀ j, Tensor.place n (T j) = U (g j)) :
    (q.trade g u m).Covers (U ∘ Sum.inl) (U ∘ Sum.inr) := by
  exact q.place_trade g u m m hd T n U he (q.batch u hu m)

end OAI.LinearAlgebra.MatrixExponent.Routing.Proposal
end

/-!
# Reindexing a local price test on the coordinates of a ball
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.BallShape

open Spectral
open scoped Classical

variable {K S I B : Type} [Field K] [Fintype S] [DecidableEq S] [DecidableEq I]
  [Fintype B] [DecidableEq B] {V : Finset I}

/-- A coordinate chart carries both orientations of each core link. -/
def chart (e : V ≃ B) (a b : V) (c : I → I → Prop)
    (h : ∀ x y : V, Relation.EqvGen (fun u v : V => c u.val v.val) x y) : BallShape B where
  src := e a
  dst := e b
  edges := Finset.univ.filter fun xy =>
    c (e.symm xy.1) (e.symm xy.2) ∨ c (e.symm xy.2) (e.symm xy.1)
  flip := by simp [or_comm]
  connected x y := by
    have hp (u v : V) (huv : Relation.EqvGen (fun z w : V => c z.val w.val) u v) :
        Relation.EqvGen (fun z w => c (e.symm z) (e.symm w) ∨ c (e.symm w) (e.symm z))
          (e u) (e v) := by
      induction huv with
      | rel u v h => exact .rel _ _ (by simp [h])
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    simpa using hp _ _ (h (e.symm x) (e.symm y))

variable (A : Finset (Tensor K S)) (b : BallShape B) (e : V ≃ B)

def localRates (v : ℝ) (x : (S → I) → Tensor K S → ℝ) : b.Goods A → ℝ :=
  b.rates A v (fun z => x (Subtype.val ∘ e.symm ∘ z))

omit [DecidableEq S] [DecidableEq I] [Fintype B] [DecidableEq B] in
theorem localRates_mem {v M : ℝ} (hM : 1 ≤ M) (hv : v ∈ Set.Icc 0 M)
    (x : (S → I) → Tensor K S → ℝ) (hx : ∀ z a, a ∈ A → x z a ∈ Set.Icc 0 M) :
    localRates A b e v x ∈ Set.Icc 0 (fun _ => M) := by
  have h (i : b.Goods A) : localRates A b e v x i ∈ Set.Icc 0 M := by
    rcases i with (_ | ⟨z, j⟩) | k
    · exact hv
    · exact hx _ _ (A.equivFin.symm j).property
    · exact ⟨zero_le_one, hM⟩
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem near_passes (c : I → I → Prop)
    (hc : ∀ i j : V, c i.val j.val → (e i, e j) ∈ b.edges)
    (v : ℝ) (x : (S → I) → Tensor K S → ℝ) (ρ : ℝ)
    (hp : NearPrices (b.tensor A) (b.demands A) ρ (localRates A b e v x)) :
    ∃ P, (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K V D) ∧
      Passes A V c (e.symm b.src) (e.symm b.dst) v x ρ P := by
  obtain ⟨P, hP, hs, hd⟩ := hp
  have price : P ∘ Tensor.place e = 0 ∨ ∃ D, P ∘ Tensor.place e ∈ Tensor.ordinary K V D := by
    rcases hP with rfl | ⟨D, d, h, f, hf, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨D, d, h, f.comp (Tensor.group _ e.surjective),
        hf.comp (Tensor.group_mono _ e.surjective), rfl⟩
  have hd' (i : Requests B A) := hd (.inl i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine ⟨P ∘ Tensor.place e, price, ?_, ?_, ?_⟩
  · intro i j hi hj
    rw [Subtype.ext hi, Subtype.ext hj]
    simp only [Function.comp_apply, Tensor.place_wire, Equiv.apply_symm_apply]
    exact (hd' none).le
  · intro i j h
    rw [Function.comp_apply, Tensor.place_wire]
    exact (hs (.inr ⟨(e i, e j), hc i j h⟩)).le
  · intro z u hu
    rw [Function.comp_apply, ← Tensor.place_comp]
    have h := hd' (some (e ∘ z, A.equivFin ⟨u, hu⟩))
    have he : e.symm ∘ (e ∘ z) = z := funext fun s => e.symm_apply_apply _
    simpa only [localRates, rates, tensor, Equiv.symm_apply_apply, he] using h.le

end OAI.LinearAlgebra.MatrixExponent.Routing.BallShape
end

/-!
# Requests across a family of overlapping balls

A tuple occurring at two centers names the same request. Core links
may be counted separately for each center. A site of a tuple gives
an anchor bounding the number of centers that can alter its stock.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

structure Market (I : Type) (N : ℕ) where
  size : I → Fin (N + 1)
  shape : (i : I) → BallShape (Fin (size i).val)
  name : (i : I) → Fin (size i).val ↪ I
  origin : ∀ i, name i (shape i).src = i
  overlap : ∀ x, ∃ U : Finset I, U.card ≤ N ∧ ∀ i t, name i t = x → i ∈ U

namespace Market

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] {N : ℕ}

variable (b : Market I N) (A : Finset (Tensor K S))

abbrev Site (i : I) := Fin (b.size i).val

def tuple (w : Σ i, S → b.Site i) : S → I := b.name w.1 ∘ w.2

abbrev Request := I ⊕ (Set.range (b.tuple (S := S)) × Fin A.card)
abbrev Edge := Σ i, (b.shape i).edges
abbrev Good := b.Request A ⊕ b.Edge

def request (i : I) : BallShape.Requests (b.Site i) A → b.Request A
  | none => .inl i
  | some (z, j) => .inr (⟨b.name i ∘ z, ⟨⟨i, z⟩, rfl⟩⟩, j)

def assign (i : I) : (b.shape i).Goods A → b.Good A :=
  Sum.map (b.request A i) (fun e => ⟨i, e⟩)

def tensor : b.Good A → Tensor K I
  | .inl (.inl i) => Tensor.wire K i (b.name i (b.shape i).dst) 2
  | .inl (.inr (z, j)) => Tensor.place z.val (A.equivFin.symm j).val
  | .inr ⟨i, e⟩ => Tensor.wire K (b.name i e.val.1) (b.name i e.val.2) 2

theorem place_tensor (i : I) (a : (b.shape i).Goods A) :
    Tensor.place (b.name i) ((b.shape i).tensor A a) = b.tensor A (b.assign A i a) := by
  rcases a with (_ | ⟨z, j⟩) | e
  · simp only [BallShape.tensor, Tensor.place_wire, b.origin]
    rfl
  · exact (Tensor.place_comp _ _ _).symm
  · exact Tensor.place_wire _ _ _ _

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem assign_injective (i : I) : Function.Injective (b.assign A i) := by
  unfold assign
  apply Sum.map_injective.mpr
  constructor
  · rintro (_ | ⟨z, j⟩) (_ | ⟨w, k⟩) h
    · rfl
    · contradiction
    · contradiction
    · have e := Sum.inr.inj h
      have he : b.name i ∘ z = b.name i ∘ w := congrArg (fun p => p.1.val) e
      have hj : j = k := congrArg Prod.snd e
      have hw : z = w := funext fun s => (b.name i).injective (congrFun he s)
      rw [hj, hw]
  · exact fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

def rates (p : b.Request A → ℝ) : b.Good A → ℝ := Sum.elim p fun _ => 1

/-- Shared prices extend arbitrarily outside the set of possible requests. -/
def quote (p : b.Request A → ℝ) (z : S → I) (a : Tensor K S) : ℝ :=
  if h : z ∈ Set.range b.tuple ∧ a ∈ A then p (.inr (⟨z, h.1⟩, A.equivFin ⟨a, h.2⟩)) else 0

theorem rates_assign (p : b.Request A → ℝ) (i : I) :
    b.rates A p ∘ b.assign A i =
      (b.shape i).rates A (p (.inl i)) (fun z => b.quote A p (b.name i ∘ z)) := by
  funext a
  rcases a with (_ | ⟨z, j⟩) | e
  · rfl
  · have h : b.name i ∘ z ∈ Set.range b.tuple ∧ (A.equivFin.symm j).val ∈ A :=
      ⟨⟨⟨i, z⟩, rfl⟩, (A.equivFin.symm j).property⟩
    change _ = b.quote A p (b.name i ∘ z) (A.equivFin.symm j).val
    simp only [quote, dif_pos h, Subtype.eta, Equiv.apply_symm_apply]
    rfl
  · rfl

def home [Nonempty S] : b.Request A → I
  | .inl i => i
  | .inr (z, _) => z.val (Classical.arbitrary S)

def support (i : I) := Finset.univ.map (b.name i)

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem home_mem [Nonempty S] (i : I) (j : (b.shape i).Goods A) (x : b.Request A)
    (h : b.assign A i j = .inl x) : b.home A x ∈ b.support i := by
  rcases j with (_ | ⟨z, k⟩) | e
  · rw [← Sum.inl.inj h]
    exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, b.origin i⟩
  · rw [← Sum.inl.inj h]
    exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · contradiction

omit [Fintype I] [DecidableEq I] in
theorem card_support (i : I) : (b.support i).card ≤ N := by
  simp only [support, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact Nat.lt_succ_iff.mp (b.size i).isLt

theorem count_support (x : I) : (Finset.univ.filter fun i => x ∈ b.support i).card ≤ N := by
  obtain ⟨U, hU, hu⟩ := b.overlap x
  refine (Finset.card_le_card ?_).trans hU
  intro i hi
  obtain ⟨t, _, ht⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hi).2
  exact hu i t ht

theorem card_request :
    Fintype.card (b.Request A) ≤ Fintype.card I * (1 + N ^ Fintype.card S * A.card) := by
  have ht : Fintype.card (Set.range (b.tuple (S := S))) ≤ Fintype.card I * N ^ Fintype.card S := by
    refine (Fintype.card_le_of_surjective (Set.rangeFactorization b.tuple) ?_).trans ?_
    · rintro ⟨_, j, rfl⟩
      exact ⟨j, rfl⟩
    · simp only [Fintype.card_sigma, Fintype.card_fun, Site, Fintype.card_fin]
      calc
        _ ≤ ∑ _ : I, N ^ Fintype.card S := Finset.sum_le_sum fun i _ =>
          Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (b.size i).isLt) _
        _ = _ := by simp
  simp only [Request, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    mul_add, mul_one, ← mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Placing all the selected trades

No greedy packing is needed for the stock bound: each request has a
home site, and only centers whose balls contain that site can affect it.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market
open Spectral
open scoped Classical

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] {N : ℕ} {M ρ : ℝ}
  (b : Market I N) (A : Finset (Tensor K S))

abbrev code (i : I) : Shape N := ⟨b.size i, b.shape i⟩

def Fails (p : b.Request A → ℝ) (ρ : ℝ) (i : I) : Prop :=
  ¬ NearPrices ((b.shape i).tensor A) ((b.shape i).demands A) ρ (b.rates A p ∘ b.assign A i)

def batch (i : I) (q : (b.code i).Move A) (m : ℕ) : Intervention (b.Request A) b.Edge :=
  q.trade (b.assign A i) ((b.shape i).links A) m

variable {A}

theorem choose_batch (a : Atlas N A M ρ) (hM : 1 ≤ M)
    (p : b.Request A → ℝ) (hp : ∀ j, p j ∈ Set.Icc 0 M)
    (i : I) (hi : b.Fails A p ρ i) :
    ∃ q ∈ a.menu (b.code i), ∀ m,
      (b.batch A i q m).Covers (b.tensor A ∘ Sum.inl) (b.tensor A ∘ Sum.inr) ∧
      (b.batch A i q m).Efficient p a.margin a.capacity m := by
  let _ : Nonempty (b.Site i) := ⟨(b.shape i).src⟩
  let E := b.shape i
  let g := b.assign A i
  have h (j : E.Goods A) : b.rates A p (g j) ∈ Set.Icc 0 M := by
    cases g j with
    | inl x => exact hp x
    | inr x => exact ⟨zero_le_one, hM⟩
  obtain ⟨q, hq, hd, _, hw⟩ := (a.detect (b.code i) (b.rates A p ∘ g)
    ⟨fun j => (h j).1, fun j => (h j).2⟩).resolve_left hi
  have h₁ : ∀ j ∈ q.demand, ∃ l, g j = .inl l := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (hd hj)
    exact ⟨_, rfl⟩
  have h₂ : ∀ j ∈ E.links A, ∃ l, g j = .inr l := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨_, rfl⟩
  have h₃ : ((E.links A).card : ℝ) ≤ E.edges.card := by simp [BallShape.links]
  obtain ⟨hb, ho⟩ := a.small _ q hq
  refine ⟨q, hq, fun m => ⟨?_, ?_⟩⟩
  · exact q.trade_covers g (E.links A) m h₁ (E.broadcast A) (b.name i) (b.tensor A)
      (b.place_tensor A i)
  · exact q.trade_efficient g (E.links A) m (b.assign_injective A i)
      h₁ h₂ h₃ a.positive.le hw hb ho

theorem batch_overlap [Nonempty S] (J : Finset I)
    (q : (i : J) → (b.code i).Move A) (m : ℕ) (x : b.Request A) :
    ∃ U : Finset J, U.card ≤ N ∧ ∀ j, (b.batch A j.val (q j) m).affects x → j ∈ U := by
  let U := Finset.univ.filter fun j : J => b.home A x ∈ b.support j
  have h : U.map (Function.Embedding.subtype _) ⊆
      Finset.univ.filter (fun j => b.home A x ∈ b.support j) := by
    rintro _ hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  refine ⟨U, ?_, fun j he => ?_⟩
  · simpa only [Finset.card_map] using (Finset.card_le_card h).trans (b.count_support _)
  · obtain ⟨k, hk⟩ := (q j).trade_support _ _ _ he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.home_mem A j k x hk⟩

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

/-!
# Choosing a chart by local observations only

A chart lists a word representing each site of the ball. Its validity
is a finite test of equalities between words at the center. Choosing
from the legal charts therefore needs only a fixed table.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical Pointwise

variable {G : Type} [Group G] (H : Finset G) (r : ℕ)

abbrev Board := Σ s : Shape (H ^ r).card, Fin s.1.val → ↥(H ^ r)

namespace Board
variable {H r}

abbrev Site (b : Board H r) := Fin b.1.1.val

def word (b : Board H r) (i : b.Site) : G := (b.2 i).val⁻¹

def Valid (g : G) (x : Root G) (b : Board H r) : Prop :=
  (∀ i j, x.see (b.word i) (b.word j) = true → i = j) ∧
  (∀ t : ↥(H ^ r), ∃ i, x.see (b.word i) t.val⁻¹ = true) ∧
  x.see (b.word b.1.2.src) 1 = true ∧ x.see (b.word b.1.2.dst) g⁻¹ = true ∧
  ∀ i j, (i, j) ∈ b.1.2.edges ↔ ∃ t : H,
    x.see (t.val⁻¹ * b.word i) (b.word j) = true ∨
    x.see (t.val⁻¹ * b.word j) (b.word i) = true

def name (x : Root G) (b : Board H r) (i : b.Site) : ball H r x.center :=
  ⟨x.label (b.word i), mem_ball _ (b.2 i).property⟩

theorem valid_iff (g : G) (x : Root G) (b : Board H r) :
    Valid g x b ↔ Function.Bijective (name x b) ∧
      (name x b b.1.2.src).val = x.center ∧ (name x b b.1.2.dst).val = g⁻¹ • x.center ∧
      ∀ i j, (i, j) ∈ b.1.2.edges ↔ link H (name x b i).val (name x b j).val ∨
        link H (name x b j).val (name x b i).val := by
  simp only [Valid, Root.see, decide_eq_true_eq]
  simp only [Root.label, one_smul, mul_smul]
  have hi : (∀ i j, b.word i • x.center = b.word j • x.center → i = j) ↔
      Function.Injective (name x b) :=
    ⟨fun h _ _ he => h _ _ (congrArg Subtype.val he), fun h _ _ he => h (Subtype.ext he)⟩
  have hs : (∀ t : ↥(H ^ r), ∃ i, b.word i • x.center = t.val⁻¹ • x.center) ↔
      Function.Surjective (name x b) := by
    constructor
    · rintro h ⟨y, hy⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, hi⟩ := h ⟨t, ht⟩
      exact ⟨i, Subtype.ext hi⟩
    · intro h t
      obtain ⟨i, hi⟩ := h ⟨_, mem_ball _ t.property⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  rw [hi, hs, ← and_assoc]
  simp only [Function.Bijective, name, Root.label, link, exists_or, Subtype.exists, exists_prop]

variable (H) (hH : 1 ∈ H) (r) (g : G) (hg : g ∈ H ^ r)

include hH hg in
theorem exists_valid (x : Root G) : ∃ b : Board H r, Valid g x b := by
  let V := ball H r x.center
  let e := V.equivFin
  let s := BallShape.chart e ⟨x.center, center_mem_ball hH r x.center⟩
    ⟨g⁻¹ • x.center, mem_ball _ hg⟩ (link H) (ball_connected hH r _)
  have hs (i : Fin V.card) : ∃ a : ↥(H ^ r), a.val⁻¹ • x.center = (e.symm i).val := by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (e.symm i).property
    exact ⟨⟨a, ha⟩, he⟩
  choose w hw using hs
  let b : Board H r := ⟨⟨⟨V.card, Nat.lt_succ_of_le Finset.card_image_le⟩, s⟩, w⟩
  have he : name x b = e.symm := funext fun i => Subtype.ext (hw i)
  refine ⟨b, (valid_iff _ _ _).mpr ?_⟩
  rw [he]
  exact ⟨e.symm.bijective, congrArg Subtype.val (e.symm_apply_apply _),
    congrArg Subtype.val (e.symm_apply_apply _), fun _ _ => by simp [b, s, BallShape.chart]⟩

def choose (x : Root G) : Board H r := Classical.choose (exists_valid H r hH g hg x)

theorem valid_choose (x : Root G) : Valid g x (choose H r hH g hg x) :=
  Classical.choose_spec (exists_valid H r hH g hg x)

theorem local_choose : Root.Local (choose H r hH g hg) := by
  let V := (H ^ r)⁻¹
  let W := insert 1 (insert g⁻¹ (V ∪ H⁻¹ * V))
  have hV (t : ↥(H ^ r)) : t.val⁻¹ ∈ V := by simp [V]
  have hv (t : ↥(H ^ r)) : t.val⁻¹ ∈ W := by simp [W, hV t]
  have hw (t : H) (u : ↥(H ^ r)) : t.val⁻¹ * u.val⁻¹ ∈ W := by
    have h : t.val⁻¹ * u.val⁻¹ ∈ H⁻¹ * V := Finset.mul_mem_mul (by simp) (hV u)
    simp [W, h]
  refine ⟨W, fun x y he => ?_⟩
  have same : Valid (H := H) (r := r) g x = Valid g y := by
    funext b
    have h (i : b.Site) (u : ↥(H ^ r)) : x.see (b.word i) u.val⁻¹ = y.see (b.word i) u.val⁻¹ :=
      he _ (hv (b.2 i)) _ (hv u)
    have h' (i j : b.Site) : x.see (b.word i) (b.word j) = y.see (b.word i) (b.word j) :=
      h i (b.2 j)
    have hm (i j : b.Site) (t : H) :
        x.see (t.val⁻¹ * b.word i) (b.word j) = y.see (t.val⁻¹ * b.word i) (b.word j) :=
      he _ (hw t (b.2 i)) _ (hv (b.2 j))
    have h₀ := he (b.word b.1.2.src) (hv _) 1 (by simp [W])
    have h₁ := he (b.word b.1.2.dst) (hv _) g⁻¹ (by simp [W])
    simp only [Valid, h, h', hm, h₀, h₁]
  unfold choose
  congr

end Board
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Routing.Parameters -/
/-!
# Uniform intervention depth and batch size

Price caps, volume limits, overlap and density determine a fixed
number of steps. The same dyadic repetition count works at every
center and for every choice of branches at a given payload width.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

private theorem dyadic {Q w : ℕ} (hq : 0 < Q) (hw : Q ≤ w) :
    ∃ h : ℕ, Q * 2 ^ h ≤ w ∧ w < 2 * (Q * 2 ^ h) := by
  induction w, hw using Nat.le_induction with
  | base => exact ⟨0, by simp, by simp; omega⟩
  | succ w _ ih =>
    obtain ⟨h, h₁, h₂⟩ := ih
    by_cases hh : w + 1 < 2 * (Q * 2 ^ h)
    · exact ⟨h, by omega, hh⟩
    refine ⟨h + 1, ?_⟩
    rw [pow_succ, ← Nat.mul_assoc]
    omega

theorem plan_of_overlap (N B A : ℕ) {δ ρ C : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ k t : ℕ, ∀ w ≥ t, ∃ h : ℕ, 2 ^ h ≤ w ∧
      ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (L : Finset I)
        (a : I → ℝ) (P : Intervention I E → Prop),
        L.Nonempty → Fintype.card I ≤ A * L.card → (∀ i, 0 ≤ a i ∧ a i ≤ A) →
        (∀ p, (∀ i, 0 ≤ p i ∧ p i ≤ a i) → C * L.card < ∑ i ∈ L, p i →
          ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (q : J → Intervention I E),
            ρ * L.card ≤ Fintype.card J ∧ Intervention.Overlap q N ∧
            (∀ j, (q j).Efficient p δ B (2 ^ h)) ∧ P (Intervention.parallel q)) →
        Plan a P ((C + 2) * L.card * w) k (Stock.copies L w) 0 := by
  obtain ⟨M, hM⟩ := exists_nat_gt
    (max ((N : ℝ) * B / δ) ((A : ℝ) * ((N : ℝ) * B) ^ 2 / (ρ * δ)))
  have hM₁ := (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hM)
  have hM₂ := (div_lt_iff₀ (mul_pos hρ hδ)).mp ((le_max_right _ _).trans_lt hM)
  have hMpos : 0 < M := Nat.cast_pos.mp ((show (0 : ℝ) ≤ _ by positivity).trans_lt hM)
  let Q := (A ^ 3 + 1) * M
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * Q * (C + 1) / (ρ * δ))
  rw [div_lt_iff₀ (mul_pos hρ hδ)] at hk
  refine ⟨k, Q, fun w hw => ?_⟩
  obtain ⟨h, hlow, hupp⟩ := dyadic hQ hw
  refine ⟨h, (Nat.le_mul_of_pos_left _ hQ).trans hlow, ?_⟩
  intro I E _ _ _ L a P hL hi ha hact
  let m : ℕ := 2 ^ h
  have hm : (0 : ℝ) < (m : ℝ) := by unfold m; positivity
  have hl : (0 : ℝ) < L.card := Nat.cast_pos.mpr hL.card_pos
  have hi' : (Fintype.card I : ℝ) ≤ A * (L.card : ℝ) := by exact_mod_cast hi
  have hw₁ : (Q : ℝ) * m ≤ w := by exact_mod_cast hlow
  have hw₂ : (w : ℝ) < 2 * ((Q : ℝ) * m) := by exact_mod_cast hupp
  let μ := (M : ℝ) * m
  have hμ : 1 ≤ μ := by
    unfold μ
    exact_mod_cast (show 1 ≤ M * m from Nat.mul_pos hMpos (Nat.cast_pos.mp hm))
  let s := ρ * (L.card : ℝ) * m * δ / 2
  have hcap : μ * ∑ i, a i ^ 2 ≤ 2 * L.card * w := calc
    _ ≤ μ * ∑ _ : I, (A : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hμ)
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (ha i).1 (ha i).2 _
    _ ≤ μ * (A * (L.card : ℝ) * (A : ℝ) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
    _ ≤ L.card * ((Q : ℝ) * m) := by
      unfold μ Q
      push_cast
      nlinarith only [show 0 ≤ (L.card : ℝ) * ((M : ℝ) * m) by positivity]
    _ ≤ 2 * L.card * w := by
      linarith only [mul_le_mul_of_nonneg_left hw₁ hl.le, show 0 ≤ (L.card : ℝ) * w by positivity]
  have depth : (C + 1) * L.card * w < k * s := by
    unfold s
    linarith only [mul_lt_mul_of_pos_left hw₂ (by positivity : 0 < (C + 1) * L.card),
      mul_lt_mul_of_pos_right hk (mul_pos hl hm)]
  have size : (N * (B * m) : ℕ) ≤ μ * δ := by
    unfold μ
    push_cast
    linarith only [mul_lt_mul_of_pos_right hM₁ hm]
  have error : (Fintype.card I : ℝ) * ((N * (B * m) : ℕ) : ℝ) ^ 2 / (2 * μ) ≤ s := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * μ)]
    unfold s μ
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hi' (sq_nonneg ((N : ℝ) * B * m)),
      mul_lt_mul_of_pos_right hM₂ (by positivity : 0 < (L.card : ℝ) * (m : ℝ) ^ 2)]
  apply plan L w k hμ (fun i => (ha i).1) hC hcap depth
  intro z hz
  let p i := price μ (a i) (z i)
  have hp (i) : 0 ≤ p i ∧ p i ≤ a i :=
    ⟨price_nonneg (zero_lt_one.trans_le hμ) (ha i).1 (Nat.cast_nonneg _), price_le⟩
  obtain ⟨J, _, _, q, hj, ho, he, hq⟩ := hact p hp hz
  obtain ⟨hs, ht⟩ := Intervention.parallel_gain q (zero_lt_one.trans_le hμ) ho he size
  refine ⟨_, hq, hs, fun u => ?_⟩
  have hs' : 2 * s ≤ Fintype.card J * ((m : ℝ) * δ) := by
    unfold s
    linarith only [mul_le_mul_of_nonneg_right hj (mul_pos hm hδ).le]
  exact le_trans (by linarith only [hs'] : _ ≤
    potential μ a ((Intervention.parallel q).next z u) + (Intervention.parallel q).cost u +
      Fintype.card J * ((m : ℝ) * δ) - s) (by linarith only [ht u, error])

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # A routing plan gives an exact tensor comparison -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Plan

open Stock Spectral Finset

variable {I E K S : Type} [Field K] [Fintype S] [Fintype I] [Fintype E]

/-- Unroll the interventions. At a leaf install the remaining stock
directly. Width bounds count both the installed and the residual copies. -/
theorem cover {a : I → ℝ} {P : Intervention I E → Prop} {budget : ℝ}
    {k : ℕ} {x : I → ℕ} {u : ℝ} (plan : Plan a P budget k x u)
    (T : I → Tensor K S) (V : E → Tensor K S) (B : ℕ) (hb : 0 < B)
    (z₀ : I → E → ℕ) (h : ∀ i, (∑ e, z₀ i e : ℕ) ≤ a i ∧ T i ≤ bundle V (z₀ i))
    (hq : ∀ q, P q → q.Covers T V ∧ Fintype.card q.choice ≤ B)
    {D W W' : ℕ} (hD : ∀ e, ∑ i, z₀ i e ≤ D) (hW : ∀ i, x i ≤ W)
    (hw' : ∀ q, P q → ∀ j, (∀ e, q.core j e ≤ W') ∧ ∀ i, q.put j i ≤ W') :
    ∃ (A : Type) (_ : Fintype A) (z : A → E → ℕ),
      Fintype.card A ≤ B ^ k ∧ (∀ j, u + (∑ e, z j e : ℕ) ≤ budget) ∧
      (∀ j e, z j e ≤ k * W' + (W + k * W') * D) ∧ bundle T x ≤ ∑ j, bundle V (z j) := by
  classical
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left a b c h⟩
  let : AddLeftMono (Tensor K S) :=
    ⟨fun c a b h => by simpa only [add_comm] using Tensor.add_le_add_right a b c h⟩
  induction plan generalizing W with
  | @close k x u hu =>
    let z (e : E) := ∑ i, z₀ i e * x i
    refine ⟨Unit, inferInstance, fun _ => z, ?_, fun _ => ?_, fun _ e => ?_, ?_⟩
    · simpa using Nat.one_le_pow k B hb
    · have hz : (∑ e, z e : ℕ) ≤ total a x := by
        simp only [z, Nat.cast_sum, Nat.cast_mul, total]
        rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [← sum_mul, ← Nat.cast_sum, mul_comm]
        exact mul_le_mul_of_nonneg_left (h i).1 (Nat.cast_nonneg _)
      linarith
    · calc
        _ ≤ ∑ i, z₀ i e * W := sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hW i))
        _ ≤ W * D := by rw [← sum_mul, mul_comm]; exact Nat.mul_le_mul_left W (hD e)
        _ ≤ _ := by rw [add_mul]; omega
    · rw [Fintype.sum_unique, show bundle V z = _ from bundle_sum V z₀ x]
      exact Finset.prod_le_prod' (fun i _ => pow_le_pow_left' (h i).2 (x i))
  | @step k x u q hp ht _ ih =>
    have hn (j) (i) : q.next x j i ≤ W + W' :=
      Nat.add_le_add ((Nat.sub_le _ _).trans (hW i)) ((hw' q hp j).2 i)
    choose A fi z hc hz hw hs using fun j => ih j (hn j)
    let _ : ∀ j, Fintype (A j) := fi
    refine ⟨Sigma A, inferInstance, fun j e => z j.1 j.2 e + q.core j.1 e, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_sigma, pow_succ']
      calc
        _ ≤ ∑ _ : q.choice, B ^ k := sum_le_sum (fun j _ => hc j)
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (B ^ k) (hq q hp).2
    · rintro ⟨j, t⟩
      rw [sum_add_distrib, Nat.cast_add]
      simpa only [Intervention.cost, add_comm, add_left_comm, add_assoc] using hz j t
    · rintro ⟨j, t⟩ e
      refine (Nat.add_le_add (hw j t e) ((hw' q hp j).1 e)).trans_eq ?_
      ring
    · refine (q.covers_next (hq q hp).1 x ht).trans ?_
      rw [Fintype.sum_sigma]
      apply sum_le_sum
      intro j _
      simp only [bundle_add, ← sum_mul]
      exact mul_le_mul_left (hs j) _

end OAI.LinearAlgebra.MatrixExponent.Routing.Plan
end

section
/-! The three-stage routing problem on packed permutations. -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

/-- A single controller works for every input permutation preserving
the base of the given product chart. Entries outside the packed set
are unspecified. The cost exponent is uniform over all charts. -/
def Factors (F : Type) [Field F] (cost : ℕ) : Prop :=
  ∀ (h : ℕ) (X C A D : Type) [Fintype X] [Fintype C] [Fintype A] [Fintype D]
    (s : X ≃ C × (A × D)) (e : X ↪ B h),
    ∃ f, Cheap F h h (Perm h) (.pair (Perm h) (.pair (Perm h) (Perm h))) f cost ∧
      ∀ (g : Equiv.Perm X), (∀ i, (s (g i)).1 = (s i).1) →
      ∀ y : (Perm h).obj, (∀ i, y (e i) = e (g i)) →
      ∃ u v w : Equiv.Perm X, g = u * v * w ∧
        (∀ i, (s (u i)).1 = (s i).1 ∧ (s (u i)).2.1 = (s i).2.1) ∧
        (∀ i, (s (v i)).1 = (s i).1 ∧ (s (v i)).2.2 = (s i).2.2) ∧
        (∀ i, (s (w i)).1 = (s i).1 ∧ (s (w i)).2.1 = (s i).2.1) ∧
        (∀ i, (f y).1 (e i) = e (u i)) ∧ (∀ i, (f y).2.1 (e i) = e (v i)) ∧
        (∀ i, (f y).2.2 (e i) = e (w i))

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-!
# A bounded-overlap market from a finite set of group elements
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise

variable {G I K S : Type} [Group G] [MulAction G I] (H : Finset G) (hH : 1 ∈ H)
  (r : ℕ) (g : G) (hg : g ∈ H ^ r)

abbrev board (i : I) : Board H r := Board.choose H r hH g hg ⟨I, i⟩

def labels (i : I) : (board H hH r g hg i).Site ≃ ball H r i :=
  Equiv.ofBijective (Board.name ⟨I, i⟩ (board H hH r g hg i))
    ((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).1

def market : Market I (H ^ r).card where
  size i := (board H hH r g hg i).1.1
  shape i := (board H hH r g hg i).1.2
  name i := (labels H hH r g hg i).toEmbedding.trans (Function.Embedding.subtype _)
  origin i := ((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.1
  overlap x := by
    refine ⟨(H ^ r).image (fun a => a • x), Finset.card_image_le, fun i t ht => ?_⟩
    have hx : x ∈ ball H r i := ht ▸ (labels H hH r g hg i t).property
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨a, ha, by simp [← he]⟩

variable [Field K] [Fintype S] [DecidableEq S] (A : Finset (Tensor K S))

theorem market_dst (i : I) :
    (market H hH r g hg).name i ((market H hH r g hg).shape i).dst = g⁻¹ • i :=
  ((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.2.1

theorem market_link (i : I) (e : ((market H hH r g hg).shape i).edges) :
    let n := (market H hH r g hg).name i
    link H (n e.val.1) (n e.val.2) ∨ link H (n e.val.2) (n e.val.1) :=
  (((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.2.2 _ _).mp e.property

theorem market_edge (i : I) (x y : ball H r i) (he : link H x.val y.val) :
    ((labels H hH r g hg i).symm x, (labels H hH r g hg i).symm y) ∈
      ((market H hH r g hg).shape i).edges := by
  let e := labels H hH r g hg i
  apply (((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.2.2 _ _).mpr
  left
  change link H (e (e.symm x)).val (e (e.symm y)).val
  simpa using he

variable [Fintype I]

theorem market_passes (p : (market (I := I) H hH r g hg).Request A → ℝ) (ρ : ℝ) (i : I)
    (hp : let b := market H hH r g hg
      NearPrices ((b.shape i).tensor A) ((b.shape i).demands A) ρ (b.rates A p ∘ b.assign A i)) :
    ∃ P, (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K (ball H r i) D) ∧
      Passes A (ball H r i) (link H) i (g⁻¹ • i) (p (.inl i)) ((market H hH r g hg).quote A p) ρ P := by
  let b := market (I := I) H hH r g hg
  let e := (labels H hH r g hg i).symm
  change NearPrices _ _ _ (b.rates A p ∘ b.assign A i) at hp
  rw [b.rates_assign] at hp
  obtain ⟨P, hP, he⟩ := BallShape.near_passes A (b.shape i) e (link H)
    (market_edge H hH r g hg i) (p (.inl i)) (b.quote A p) ρ hp
  change Passes _ _ _ (b.name i (b.shape i).src) (b.name i (b.shape i).dst) _ _ _ _ at he
  rw [b.origin, show b.name i (b.shape i).dst = _ from market_dst H hH r g hg i] at he
  exact ⟨P, hP, he⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Direct transport along an orbit path

The baseline price of a payload is its path length. The path stays
inside its own center's ball, even when the radius is larger.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise

variable {I G K B : Type} [Group G] [MulAction G I] [Field K] [Fintype B] [DecidableEq B]

namespace BallShape

variable (K) (b : BallShape B)

def wire (e : b.edges) := Tensor.wire K e.val.1 e.val.2 2

def Direct (D : Tensor K B) (d : ℕ) : Prop :=
  ∃ z : b.edges → ℕ, (∑ e, z e) ≤ d ∧ D ≤ Stock.bundle (b.wire K) z

theorem direct_self (x : B) : b.Direct K (Tensor.wire K x x 2) 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  simp [Stock.bundle, Tensor.wire_self K x (n := 2) (by decide)]

theorem direct_step (x y t : B) (d : ℕ) (h : (y, t) ∈ b.edges)
    (h' : b.Direct K (Tensor.wire K x y 2) d) : b.Direct K (Tensor.wire K x t 2) (d + 1) := by
  obtain ⟨z, hz, hz'⟩ := h'
  let e : b.edges := ⟨(y, t), h⟩
  refine ⟨fun i => Stock.copies {e} 1 i + z i, ?_, ?_⟩
  · rw [Finset.sum_add_distrib]
    have he : (∑ i, Stock.copies {e} 1 i) = 1 := by simp [Stock.copies]
    rw [he]
    omega
  · rw [Stock.bundle_add, Stock.bundle_copies, Finset.prod_singleton, pow_one]
    refine (Tensor.wire_triangle K x y t 2).trans ?_
    rw [mul_comm]
    exact Tensor.mul_le_mul_left _ _ _ hz'

end BallShape

theorem market_path (H : Finset G) (hH : 1 ∈ H) (r : ℕ) (g : G) (hg : g ∈ H ^ r)
    (d : ℕ) (hd : d ≤ r) (hgd : g ∈ H ^ d) (i : I) :
    let b := (market H hH r g hg).shape i
    b.Direct K (Tensor.wire K b.src b.dst 2) d := by
  let V := ball H r i
  let e := (labels H hH r g hg i).symm
  let b := (market H hH r g hg).shape i
  let Q (x : I) (n : ℕ) := ∀ hx : x ∈ V, b.Direct K (Tensor.wire K b.src (e ⟨x, hx⟩) 2) n
  have q : Q (g⁻¹ • i) d := by
    refine ball_path hH i (Q := Q) ?_ ?_ hd hgd
    · intro hi
      have he : e ⟨i, hi⟩ = b.src := (labels H hH r g hg i).symm_apply_eq.mpr
        (Subtype.ext ((market H hH r g hg).origin i).symm)
      change b.Direct K (Tensor.wire K b.src (e ⟨i, hi⟩) 2) 0
      rw [he]
      exact b.direct_self K _
    · intro x hx y hy n hxy hx' _
      have he := market_edge H hH r g hg i ⟨x, hx⟩ ⟨y, hy⟩ hxy
      exact b.direct_step K _ _ _ n he (hx' hx)
  have he : e ⟨g⁻¹ • i, mem_ball i hg⟩ = b.dst := (labels H hH r g hg i).symm_apply_eq.mpr
    (Subtype.ext (market_dst H hH r g hg i).symm)
  change b.Direct K (Tensor.wire K b.src b.dst 2) d
  rw [← he]
  exact q (mem_ball i hg)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Uniform cost of supplying a local tensor

On a fixed shape a connected core can broadcast as many labels as
the coordinate expansion requires. There are only finitely many
shapes and tuple commodities, so a uniform cap suffices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

variable {K S B : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

theorem BallShape.Direct.mono {b : BallShape B} {D : Tensor K B} {d e : ℕ}
    (h : b.Direct K D d) (he : d ≤ e) : b.Direct K D e := by
  obtain ⟨z, h, h'⟩ := h
  exact ⟨z, h.trans he, h'⟩

theorem BallShape.direct_exists (b : BallShape B) (D : Tensor K B) : ∃ n, b.Direct K D n := by
  let _ : Nonempty B := ⟨b.src⟩
  have hc := b.broadcast (∅ : Finset (Tensor K B))
  rw [BallShape.links, Finset.prod_map] at hc
  change (2 : Tensor K B) ≤ ∏ e, b.wire K e at hc
  obtain ⟨n, hn⟩ := Tensor.exists_bound D
  have he := (Tensor.natCast_le (K := K) (S := B) (Nat.lt_two_pow_self (n := n)).le)
  rw [Nat.cast_pow, Nat.cast_ofNat] at he
  refine ⟨_, fun _ => n, le_rfl, (hn.trans he).trans ?_⟩
  rw [Stock.bundle, Finset.prod_pow]
  exact Tensor.powers_le hc _

def UniformCap (N : ℕ) (A : Finset (Tensor K S)) (M : ℕ) : Prop :=
  ∀ (b : Shape N) (j : b.2.Goods A), b.2.Direct K (b.2.tensor A j) M

theorem uniform_cap (N : ℕ) (A : Finset (Tensor K S)) (d : ℕ) :
    ∃ M : ℕ, d ≤ M ∧ UniformCap N A M := by
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  let J := Σ b : Shape N, b.2.Goods A
  choose n hn using fun j : J => j.1.2.direct_exists (j.1.2.tensor A j.2)
  refine ⟨d + ∑ j, n j, Nat.le_add_right _ _, fun b j => ?_⟩
  refine (hn ⟨b, j⟩).mono ?_
  exact (Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ _)).trans
    (Nat.le_add_left _ _)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Many admissible substitutions when payload prices are high
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped BigOperators Classical Pointwise

variable {I G K S : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [Nonempty I]

def Market.Frequent {N : ℕ} (b : Market I N) (A : Finset (Tensor K S)) (ρ d : ℝ) : Prop :=
  ∀ p : b.Request A → ℝ, (∀ i, |p (.inl i)| ≤ d) → 1201 < (𝔼 i, p (.inl i)) →
    ∃ J : Finset I, ρ * Fintype.card I < J.card ∧ ∀ i ∈ J, b.Fails A p ρ i

variable [Group G] [MulAction G I]

theorem market_frequent (H : Finset G) (hH : 1 ∈ H) (r : ℕ) (g : G) (hg : g ∈ H ^ r)
    (A : Finset (Tensor K S)) (ρ d : ℝ)
    (h : ∀ (v : I → ℝ) (x : (S → I) → Tensor K S → ℝ) (good : Set I),
      (∀ i, |v i| ≤ d) → badFraction good ≤ ρ →
      (∀ i ∈ good, ∃ P : Tensor K (ball H r i) → ℝ,
        (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K (ball H r i) D) ∧
        Passes A (ball H r i) (link H) i (g⁻¹ • i) (v i) x ρ P) →
      (𝔼 i, v i) ≤ 1201) : (market (I := I) H hH r g hg).Frequent A ρ d := by
  let b := market (I := I) H hH r g hg
  intro p hp h₀
  let J := Finset.univ.filter (b.Fails A p ρ)
  let good := {i | ¬ b.Fails A p ρ i}
  refine ⟨J, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  by_contra! hsmall
  apply h₀.not_ge
  apply h _ (b.quote A p) good hp
  · rw [badFraction, Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
    simp only [J, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hsmall
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hsmall
    by_cases h : b.Fails A p ρ i <;> simp [good, h]
  · intro i hi
    exact market_passes H hH r g hg A p ρ i (not_not.mp hi)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Certified rounds in a bounded-overlap market
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market

open Spectral
open scoped Classical BigOperators

variable {I S K : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Field K]
  {N : ℕ} (b : Market I N) (A : Finset (Tensor K S))

def payload : Finset (b.Request A) := Finset.univ.map Function.Embedding.inl

omit [DecidableEq I] [DecidableEq S] in
theorem card_payload : (b.payload A).card = Fintype.card I := by simp [payload]

def cap (d M : ℕ) : b.Request A → ℝ := Sum.elim (fun _ => d) (fun _ => M)

variable {A} {M : ℕ} {ρ : ℝ}

/-- Record the actual local moves, besides the induced order relation and
the volume bound for each newly issued request. -/
def Allowed (a : Atlas N A M ρ) (m : ℕ) (q : Intervention (b.Request A) b.Edge) : Prop :=
  q.Covers (b.tensor A ∘ Sum.inl) (b.tensor A ∘ Sum.inr) ∧
  (∀ u i, q.put u i ≤ N * (a.capacity * m)) ∧
  ∃ (J : Finset I) (moves : (i : J) → (b.code i).Move A),
    (∀ i : J, moves i ∈ a.menu (b.code i)) ∧
    q = Intervention.parallel (fun i : J => b.batch A i (moves i) m)

theorem high_price_round [Nonempty I] [Nonempty S]
    (a : Atlas N A M ρ) (hM : 1 ≤ M) (m d : ℕ) (hd : d ≤ M)
    (hf : b.Frequent A ρ d)
    (p : b.Request A → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ b.cap A d M i)
    (h : 1201 * (b.payload A).card < ∑ i ∈ b.payload A, p i) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (q : J → Intervention (b.Request A) b.Edge),
      ρ * (b.payload A).card ≤ Fintype.card J ∧ Intervention.Overlap q N ∧
      (∀ j, (q j).Efficient p a.margin a.capacity m) ∧ b.Allowed a m (Intervention.parallel q) := by
  have hp' (i) : p i ∈ Set.Icc 0 (M : ℝ) := by
    refine ⟨(hp i).1, (hp i).2.trans ?_⟩
    cases i with
    | inl x => exact Nat.cast_le.mpr hd
    | inr x => exact le_rfl
  have hp'' (i) : |p (.inl i)| ≤ d := by
    rw [abs_of_nonneg (hp _).1]
    exact (hp _).2
  have h' : 1201 < (𝔼 i, p (.inl i)) := by
    rw [Fintype.expect_eq_sum_div_card, lt_div_iff₀ (by positivity)]
    rw [card_payload, payload, Finset.sum_map] at h
    exact h
  obtain ⟨J, hJ, hj⟩ := hf p hp'' h'
  choose moves hmove htrade using fun i : J =>
    b.choose_batch a (by exact_mod_cast hM) p hp' i (hj _ i.property)
  let q := fun i : J => b.batch A i (moves i) m
  have ho : Intervention.Overlap q N := b.batch_overlap J moves m
  have he (i : J) : (q i).Efficient p a.margin a.capacity m := (htrade i m).2
  refine ⟨J, inferInstance, inferInstance, q, ?_, ho, he,
    Intervention.parallel_covers q (fun i => (htrade i m).1), ?_, J, moves, hmove, rfl⟩
  · simpa only [card_payload, Fintype.card_coe] using hJ.le
  · exact fun u i => (Intervention.parallel_bounds q ho he i).2.2 u

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

/-!
# Width at each core slot

Slots of different centers carry separate labels. Within a center the
selector communication is paid on top of the stock for the supplied
link tensors.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Stock Finset
open scoped Classical

variable {I E J K S : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Fintype J] [DecidableEq J]
  [Field K] [Fintype S]

omit [Fintype I] in
theorem Proposal.trade_core {T : J → Tensor K S} {H : ℝ} (q : Proposal T H)
    (g : J → I ⊕ E) (hg : Function.Injective g) (u : Finset J) (m C : ℕ)
    (ho : ∀ j, ∑ k, q.move.count j k ≤ C) (h : (q.trade g u m).choice) (e : E) :
    (q.trade g u m).core h e ≤ (q.move.bits + C) * m := by
  by_cases hz : (q.trade g u m).core h e = 0
  · rw [hz]; exact Nat.zero_le _
  obtain ⟨j, hj, _⟩ := collect_nonzero hz
  change collect g _ (.inr e) ≤ _
  rw [← hj, collect_inj hg, Proposal.output, add_mul]
  apply Nat.add_le_add
  · unfold Stock.copies
    split <;> simp
  · calc
      _ ≤ ∑ k, C * h.val k := by
        apply sum_le_sum
        intro k _
        apply Nat.mul_le_mul_right
        exact (sum_le_sum_of_subset (filter_subset _ _)).trans (ho k)
      _ = _ := by rw [← mul_sum, mem_histograms.mp h.property]

omit [Fintype I] in
theorem Proposal.trade_edge {T : J → Tensor K S} {H : ℝ} (q : Proposal T H)
    (g : J → I ⊕ E) (u : Finset J) (m : ℕ) (h : (q.trade g u m).choice) (e : E)
    (hn : (q.trade g u m).core h e ≠ 0) : ∃ j, g j = .inr e := by
  obtain ⟨j, hj, _⟩ := collect_nonzero hn
  exact ⟨j, hj⟩

variable [DecidableEq S] {A : Finset (Tensor K S)} {N M : ℕ} {ρ : ℝ}

theorem Market.width (b : Market I N) (a : Atlas N A M ρ) (C : ℕ)
    (hc : ∀ s q, q ∈ a.menu s → q.move.bits ≤ C)
    (m : ℕ) (q : Intervention (b.Request A) b.Edge) (hq : b.Allowed a m q)
    (h : q.choice) (e : b.Edge) : q.core h e ≤ (C + a.capacity) * m := by
  obtain ⟨_, _, J, moves, hm, rfl⟩ := hq
  let v (j : J) := (b.batch A j (moves j) m).core (h j) e
  have zero (j : J) (hj : j.val ≠ e.1) : v j = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ := (moves j).trade_edge _ _ _ _ _ hn
    rcases i with x | y
    · contradiction
    · exact hj (congrArg Sigma.fst (Sum.inr.inj hi))
  change (∑ j, v j) ≤ _
  by_cases he : e.1 ∈ J
  · let j : J := ⟨e.1, he⟩
    rw [Fintype.sum_eq_single j (fun i hi => zero i fun h => hi (Subtype.ext h))]
    exact ((moves j).trade_core _ (b.assign_injective _ _) _ _ _ (a.small _ _ (hm j)).2 _ e).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hc _ _ (hm j)) _))
  · rw [sum_eq_zero (fun j _ => zero j fun h => he (h ▸ j.property))]
    exact Nat.zero_le _

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # Polynomial cost of choosing histograms in parallel -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Atlas

open Spectral Finset

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]
  {N : ℕ} {A : Finset (Tensor K S)} {ρ : ℝ}

/-- The atlas has finitely many shapes and finitely many moves at each shape. -/
theorem bound {M : ℝ} (a : Atlas N A M ρ) (f : (b : Shape N) → b.Move A → ℕ) :
    ∃ D, ∀ b q, q ∈ a.menu b → f b q ≤ D := by
  classical
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  let g (b : Shape N) := (a.menu b).sup (f b)
  exact ⟨univ.sup g, fun b q h =>
    (le_sup (f := f b) h).trans (le_sup (f := g) (mem_univ b))⟩

/-- Each selected center contributes a histogram on a bounded alphabet. -/
theorem card_choice {M : ℕ} (a : Atlas N A M ρ) :
    ∃ C : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (b : Market I N) (m : ℕ)
      (q : Intervention (b.Request A) b.Edge),
      b.Allowed a m q → Fintype.card q.choice ≤ (m + 1) ^ (C * Fintype.card I) := by
  classical
  obtain ⟨C, hC⟩ := a.bound (fun _ q => Fintype.card q.move.letter)
  refine ⟨C, fun I _ _ b m q h => ?_⟩
  obtain ⟨_, _, J, moves, hm, rfl⟩ := h
  change Fintype.card (∀ i : J, ↥(histograms (moves i).move.letter m)) ≤ _
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : J, (m + 1) ^ C := by
      apply Finset.prod_le_prod'
      intro i _
      rw [Fintype.card_coe]
      exact (card_histograms _ _).trans (Nat.pow_le_pow_right (by omega) (hC _ _ (hm i)))
    _ = (m + 1) ^ (C * J.card) := by rw [prod_const, card_univ, Fintype.card_coe, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left C (card_le_univ J))

end OAI.LinearAlgebra.MatrixExponent.Routing.Atlas
end

/-!
# A bounded-depth plan independent of the number of centers
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped Classical Pointwise

variable {S K : Type} [Fintype S] [Nonempty S] [DecidableEq S] [Field K]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

theorem Atlas.plan (a : Atlas N A M ρ) (hM : 1 ≤ M) (hρ : 0 < ρ) :
    ∃ k t : ℕ, ∀ w ≥ t, ∃ h : ℕ, 2 ^ h ≤ w ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (b : Market I N) (d : ℕ), d ≤ M →
        b.Frequent A ρ d → Plan (b.cap A d M) (b.Allowed a (2 ^ h))
          (1203 * Fintype.card I * w) k (Stock.copies (b.payload A) w) 0 := by
  let C := max M (1 + N ^ Fintype.card S * A.card)
  obtain ⟨k, t, ht⟩ := plan_of_overlap N a.capacity C a.positive hρ (show (0 : ℝ) ≤ 1201 by norm_num)
  refine ⟨k, t, fun w hw => ?_⟩
  obtain ⟨h, hh, hplan⟩ := ht w hw
  refine ⟨h, hh, fun I _ _ _ b d hd hf => ?_⟩
  rw [show (1203 : ℝ) = 1201 + 2 by norm_num, ← b.card_payload A]
  apply hplan
  · rw [← Finset.card_pos, b.card_payload]
    exact Fintype.card_pos
  · rw [b.card_payload, mul_comm]
    exact (b.card_request A).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  · intro i
    cases i with
    | inl x => exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hd.trans (le_max_left _ _))⟩
    | inr x => exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (le_max_left _ _)⟩
  · exact b.high_price_round a hM (2 ^ h) d hd hf

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Terminal supply of outstanding requests

Each request can be assigned a route wholly inside one ball. Thus
each edge is charged by only boundedly many request types.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market
open Spectral
open scoped Classical

variable {I S K : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Field K]
  {N d M : ℕ} (b : Market I N) (A : Finset (Tensor K S))

def ready (d : ℕ) : Prop :=
  ∀ i, (b.shape i).Direct K ((b.shape i).tensor A (.inl none)) d

theorem supply_route (i : I) (j : BallShape.Requests (b.Site i) A)
    (h : (b.shape i).Direct K ((b.shape i).tensor A (.inl j)) d) :
    ∃ z : b.Edge → ℕ, (∑ e, z e) ≤ d ∧
      b.tensor A (.inl (b.request A i j)) ≤ Stock.bundle (b.tensor A ∘ Sum.inr) z ∧
      ∀ e, z e ≠ 0 → e.1 = i := by
  obtain ⟨z, hz, hz'⟩ := h
  let g : (b.shape i).edges → b.Edge := fun e => ⟨i, e⟩
  refine ⟨Stock.collect g z, ?_, ?_, ?_⟩
  · rw [show (∑ e, Stock.collect g z e) = ∑ e, z e from Finset.sum_fiberwise _ _ _]
    exact hz
  · rw [Stock.bundle_collect]
    let F : Tensor K (b.Site i) →* Tensor K I :=
      { toFun := Tensor.place (b.name i)
        map_one' := Tensor.place_one _
        map_mul' := Tensor.place_mul _ }
    have he : F ((b.shape i).tensor A (.inl j)) ≤ F (Stock.bundle ((b.shape i).wire K) z) :=
      Tensor.place_mono _ hz'
    refine (b.place_tensor A i (.inl j)).symm.le.trans (he.trans_eq ?_)
    unfold Stock.bundle
    rw [map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [map_pow]
    exact congrArg (· ^ z e) (b.place_tensor A i (.inr e))
  · intro e he
    obtain ⟨k, hk, _⟩ := Stock.collect_nonzero he
    exact congrArg Sigma.fst hk.symm

omit [Fintype I] [DecidableEq I] in
theorem local_count (i : I) :
    Fintype.card (BallShape.Requests (b.Site i) A) ≤ 1 + N ^ Fintype.card S * A.card := by
  simp only [BallShape.Requests, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
    Site, Fintype.card_fin, add_comm 1]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (b.size i).isLt) _)) _

theorem supply (h : b.ready A d) (hd : d ≤ M) (hM : UniformCap N A M) :
    ∃ z : b.Request A → b.Edge → ℕ,
      (∀ x, (∑ e, z x e : ℕ) ≤ b.cap A d M x ∧
        b.tensor A (.inl x) ≤ Stock.bundle (b.tensor A ∘ Sum.inr) (z x)) ∧
      ∀ e, ∑ x, z x e ≤ (1 + N ^ Fintype.card S * A.card) * M := by
  let U (i : I) := Finset.univ.image (b.request A i)
  have hu (i) : (U i).card ≤ 1 + N ^ Fintype.card S * A.card :=
    Finset.card_image_le.trans (b.local_count A i)
  have each (x : b.Request A) : ∃ z : b.Edge → ℕ,
      (∑ e, z e : ℕ) ≤ b.cap A d M x ∧
      b.tensor A (.inl x) ≤ Stock.bundle (b.tensor A ∘ Sum.inr) z ∧
      ∀ e, z e ≠ 0 → x ∈ U e.1 := by
    rcases x with i | ⟨⟨z, ⟨i, u⟩, rfl⟩, j⟩
    · obtain ⟨z, hz, ht, hu⟩ := b.supply_route A i none (h i)
      refine ⟨z, Nat.cast_le.mpr hz, ht, fun e he => ?_⟩
      rw [hu e he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ none)
    · let a := some (u, j)
      obtain ⟨z, hz, ht, hu⟩ := b.supply_route A i a (hM (b.code i) (.inl a))
      refine ⟨z, Nat.cast_le.mpr hz, ht, fun e he => ?_⟩
      rw [hu e he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  choose z hz ht he using each
  refine ⟨z, fun x => ⟨hz x, ht x⟩, fun e => ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ (U e.1))
    (fun x _ hx => Classical.byContradiction (fun hn => hx (he x e hn)))]
  calc
    _ ≤ ∑ _ ∈ U e.1, M := Finset.sum_le_sum fun x _ => by
      have hcap : b.cap A d M x ≤ M := by cases x <;> simp [cap, hd]
      exact (Finset.single_le_sum (fun i _ => Nat.zero_le (z x i)) (Finset.mem_univ e)).trans
        (Nat.cast_le.mp ((hz x).trans hcap))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right M (hu e.1)

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

/-!
# A transport inequality with bounded width and selector count

This is a restriction by local linear maps. It accounts for width on
each supplied wire and the number of summands. A gate count for the
maps requires a separate implementation.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Stock
open scoped Classical

variable {S K : Type} [Fintype S] [Nonempty S] [DecidableEq S] [Field K]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

theorem Atlas.core_protocol (a : Atlas N A M ρ) (hM : 1 ≤ M) (hρ : 0 < ρ)
    (hc : UniformCap N A M) :
    ∃ C R t : ℕ, ∀ w ≥ t, ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
      (b : Market I N) (d : ℕ), d ≤ M → b.ready A d → b.Frequent A ρ d →
      ∃ (J : Type) (_ : Fintype J) (z : J → b.Edge → ℕ),
        Fintype.card J ≤ (w + 1) ^ (C * Fintype.card I) ∧
        (∀ j, ∑ e, z j e ≤ 1203 * Fintype.card I * w) ∧ (∀ j e, z j e ≤ R * w) ∧
        (∏ i : I, Tensor.wire K i (b.name i (b.shape i).dst) 2) ^ w ≤
          ∑ j, bundle (b.tensor A ∘ Sum.inr) (z j) := by
  obtain ⟨k, t, ht⟩ := a.plan hM hρ
  obtain ⟨C, hC⟩ := a.card_choice
  obtain ⟨L, hL⟩ := a.bound (fun _ q => q.move.bits)
  let U := max (L + a.capacity) (N * a.capacity)
  let D := (1 + N ^ Fintype.card S * A.card) * M
  refine ⟨C * k, k * U + (1 + k * U) * D, t, fun w hw I _ _ _ b d hd hr hf => ?_⟩
  obtain ⟨h, hh, hp⟩ := ht w hw
  obtain ⟨z₀, hz, he⟩ := b.supply A hr hd hc
  have hq (q) (hq : b.Allowed a (2 ^ h) q) :
      q.Covers (b.tensor A ∘ Sum.inl) (b.tensor A ∘ Sum.inr) ∧
        Fintype.card q.choice ≤ (w + 1) ^ (C * Fintype.card I) :=
    ⟨hq.1, (hC I b _ _ hq).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hh _) _)⟩
  have hwide (q) (hq : b.Allowed a (2 ^ h) q) (j : q.choice) :
      (∀ e, q.core j e ≤ U * w) ∧ ∀ i, q.put j i ≤ U * w := by
    constructor
    · intro e
      exact (b.width a L hL _ _ hq j e).trans (Nat.mul_le_mul (le_max_left _ _) hh)
    · intro i
      have ht := hq.2.1 j i
      rw [← mul_assoc] at ht
      exact ht.trans (Nat.mul_le_mul (le_max_right _ _) hh)
  have hstart (i) : Stock.copies (b.payload A) w i ≤ w := by unfold Stock.copies; split <;> simp
  obtain ⟨J, _, z, hs, hv, hl, ht⟩ := (hp I b d hd hf).cover
    (b.tensor A ∘ Sum.inl) (b.tensor A ∘ Sum.inr) ((w + 1) ^ (C * Fintype.card I)) (by positivity)
    z₀ hz hq he hstart hwide
  refine ⟨J, inferInstance, z, ?_, fun j => ?_, fun j e => ?_, ?_⟩
  · rw [← pow_mul, mul_right_comm C] at hs
    exact hs
  · have h := hv j
    rw [zero_add] at h
    exact_mod_cast h
  · exact (hl j e).trans_eq (by unfold D; ring)
  · rw [bundle_copies, Market.payload, Finset.prod_map] at ht
    exact ht

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Finite parameters uniform over permutation actions

The finite detection radius may exceed the designated payload path
length. Keeping these separate permits an independent cap for all
auxiliary requests created inside a ball.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise

variable {k G J E A B E' A' B' : Type} [Field k] [Group G]

structure Parameters (k : Type) [Field k] (K : J → Subgroup G) (g : G) where
  sites : Finset G
  start : 1 ∈ sites
  core : Finset G
  unit : 1 ∈ core
  hop : (↑core : Set G) ⊆ hops K
  path : ℕ
  radius : ℕ
  path_pos : 0 < path
  path_le : path ≤ radius
  route : g ∈ core ^ path
  reach : g ∈ core ^ radius
  table : Finset (Tensor k sites)
  nz : 0 ∉ table
  tolerance : ℝ
  pos : 0 < tolerance
  limit : ℕ
  pay : path ≤ limit
  local_supply : UniformCap (core ^ radius).card table limit
  offers : Atlas (core ^ radius).card table limit tolerance
  frequent : ∀ (I : Type) [Fintype I] [Nonempty I] [MulAction G I],
    (market (I := I) core unit radius g reach).Frequent table tolerance path

variable {K : J → Subgroup G} {g : G}

namespace Parameters

abbrev balls (a : Parameters k K g) (I : Type) [MulAction G I] :=
  market (I := I) a.core a.unit a.radius g a.reach

theorem ready (a : Parameters k K g) (I : Type) [MulAction G I] :
    (a.balls I).ready a.table a.path :=
  fun i => market_path _ _ _ _ _ _ a.path_le a.route i

theorem core_protocol (a : Parameters k K g) :
    ∃ C R t : ℕ, ∀ w ≥ t, ∀ (I : Type) [Fintype I] [Nonempty I] [MulAction G I],
      let b := a.balls I
      ∃ (L : Type) (_ : Fintype L) (z : L → b.Edge → ℕ),
        Fintype.card L ≤ (w + 1) ^ (C * Fintype.card I) ∧
        (∀ j, ∑ e, z j e ≤ 1203 * Fintype.card I * w) ∧ (∀ j e, z j e ≤ R * w) ∧
        (∏ i : I, Tensor.wire k i (g⁻¹ • i) 2) ^ w ≤
          ∑ j, Stock.bundle (b.tensor a.table ∘ Sum.inr) (z j) := by
  let _ : Nonempty a.sites := ⟨⟨1, a.start⟩⟩
  obtain ⟨C, R, t, h⟩ := a.offers.core_protocol (a.path_pos.trans_le a.pay) a.pos a.local_supply
  refine ⟨C, R, t, fun w hw I _ _ _ => ?_⟩
  have he := h w hw I (a.balls I) _ a.pay (a.ready I) (a.frequent I)
  simpa only [balls, market_dst] using he

end Parameters

variable [Fintype E] [Fintype A] [Fintype E'] [Fintype A']
  [Nonempty E] [Nonempty A] [Nonempty E'] [Nonempty A'] [Nonempty J]
  {p : E → A} {l : E → B} {p' : E' → A'} {l' : E' → B'}

theorem Rigid.parameters (hgen : iSup K = ⊤) (h : Rigid (hops K) p l p' l')
    (hm : HasModels k p l p' l') (g : G) : Nonempty (Parameters k K g) := by
  obtain ⟨S, H, d, r, T, ρ, hS, hH, _, hhop, hd, hdr, hgd, hT, hρ, hh⟩ :=
    Rigid.finite_detection K hgen h hm g
  have hgr := Finset.pow_subset_pow_right hH hdr hgd
  let _ : Nonempty S := ⟨⟨1, hS⟩⟩
  obtain ⟨M, hdM, hM⟩ := uniform_cap (H ^ r).card T d
  obtain ⟨a⟩ := atlas (H ^ r).card T hT M hρ
  exact ⟨⟨S, hS, H, hH, hhop, d, r, hd, hdr, hgd, hgr, T, hT, ρ, hρ, M, hdM, hM, a,
    fun I _ _ _ => market_frequent H hH r g hgr T ρ d (hh I)⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Coloring.Run -/
section
/-! # Comparing the sizes of two colour classes -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private def count (h : ℕ) (x : B h → Bool) : B (h + 1) :=
  ⟨Control.histogram x true none, (Control.histogram_le ..).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))⟩

variable (F : Type) [Field F]

private theorem cheap_count (h : ℕ) : Cheap F h h (.vec h .bit) (.addr (h + 1)) (count h) 3 := by
  obtain ⟨L, hL⟩ := Layout.exists_tree .bit h
  have hc := (Control.prefix_net F h).comp (DNet.snd F _ _)
  have hr : Circuit F (.vec h .bit) (.addr (h + 1)) (count h)
      (500 * 2 ^ h * (h + 1) + wd (.pair (tree h (word (h + 1))) (word (h + 1)))) := by
    apply Circuit.of_dnet L.positions (.refl _) hc
    intro x
    change bits (word (h + 1)) (Control.bitPrefix h x).2 =
      bits (word (h + 1)) (Lookup.bits (h + 1) (Control.histogram (L.read x) true none))
    rw [(Control.prefix_eq h x _ (hL _)).2]
  refine ⟨_, hr, ?_⟩
  rw [Format.width_vec, Format.width_bit, Format.width_addr]
  simp only [wd, wd_word, wd_tree]
  have hh := Nat.mul_le_mul_right (h + 1) (Nat.one_le_pow h 2 (by decide))
  ring_nf at hh ⊢
  omega

private abbrev masks (h : ℕ) := Format.pair (.pair (.vec h .bit) (.vec h .bit)) (.vec h .bit)
abbrev Triple := Format.pair (.pair .bit .bit) .bit

private def marked (b : Bool) (x : Triple.obj) : Bool :=
  decide (x.1.1 = true ∧ x.1.2 = true ∧ x.2 = b)

theorem cheap_triple (h : ℕ) (f : Triple.obj → Bool) : Cheap F 0 h Triple .bit f 2 := by
  refine ⟨_, small (F := F) (A := Triple) (by simp [Triple]) _, ?_⟩
  simp only [Format.width_pair]
  rw [Format.width_bit]
  ring_nf
  omega

private theorem cheap_cmp (h : ℕ) :
    Cheap F h h (.pair (.addr (h + 1)) (.addr (h + 1))) .bit
      (fun x => !(decide (x.1 < x.2))) 3 := by
  refine ⟨_, (numeric_lt F (h + 1)).comp (small (F := F) (A := .bit) (by simp) Bool.not), ?_⟩
  rw [Format.width_pair, Format.width_addr, Format.width_bit]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h))
  ring_nf; omega

theorem cheap_minority (h : ℕ) :
    Cheap F h h (.pair (.pair (.vec h .bit) (.vec h .bit)) (.vec h .bit)) .bit
      (fun x => minority x.1.1 x.1.2 x.2) 30 := by
  have hw : (masks h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
    simp only [Format.width_pair, Format.width_vec]
    rw [Format.width_bit, ← mul_add, ← mul_add, pow_one]
    apply Nat.mul_le_mul_left; omega
  have base := Cheap.id F hw
  have get := (base.fst.zip.pair base.snd).zip
  have hc (b : Bool) := (get.comp (Cheap.map _ (fun _ : B h => cheap_triple F h (marked b)))).comp
    (cheap_count F h)
  convert (((hc false).pair (hc true)).comp (cheap_cmp F h)).mono (d := 30) (by decide) using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [minority, count, Control.histogram_none, marked, Function.comp_def]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-!
# Halving multiplicities with bounded counters

The counters never overflow. A unit is added only at an odd edge of
the chosen colour, after dividing the previous count by two.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

abbrev Weighted (h k r : ℕ) := Format.pair (GraphInput h k) (.vec h (.addr r))

private def reduce {r : ℕ} (v : B r) (b : Bool) : B r :=
  if b then half v + 1 else half v

private theorem reduce_val {r : ℕ} (v : B r) (b : Bool) (hb : b = true → odd v = true) :
    (reduce v b).val = v.val / 2 + if b then 1 else 0 := by
  cases b
  · rfl
  · have hv : v.val % 2 = 1 := of_decide_eq_true (hb rfl)
    have := v.isLt
    change (v.val / 2 + 1 % 2 ^ r) % 2 ^ r = v.val / 2 + 1
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]

variable {h k r : ℕ}

def halveStep (x : (Weighted h k r).obj) : (Weighted h k r).obj :=
  let a := fun i => odd (x.2 i)
  let c := split x.1.1.1 x.1.1.2 a
  (x.1, fun i => reduce (x.2 i) (a i && (c i == minority x.1.2 a c)))

private theorem halve_val (x : (Weighted h k r).obj) :
    Fin.val ∘ (halveStep x).2 = halve x.1.1.1 x.1.1.2 x.1.2 (Fin.val ∘ x.2) := by
  funext i
  exact reduce_val _ _ (fun h => (Bool.and_eq_true_iff.mp h).1)

theorem halve_steps (x : (Weighted h k r).obj) (d : ℕ) :
    (halveStep^[d] x).1 = x.1 ∧
    Fin.val ∘ (halveStep^[d] x).2 = (halve x.1.1.1 x.1.1.2 x.1.2)^[d] (Fin.val ∘ x.2) := by
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, ?_⟩
    rw [halve_val, ih.1, ih.2]

variable (F : Type) [Field F]

private theorem unary {r : ℕ} {A : Format} {f : B r → A.obj}
    (hw : A.width ≤ 1 + r) (hc : Circuit F (.addr r) A f (1000 * (1 + r))) :
    Cheap F 0 r (.addr r) A f 3 := by
  refine ⟨_, hc, ?_⟩
  rw [Format.width_addr]
  ring_nf
  omega

private theorem cheap_reduce (r : ℕ) :
    Cheap F 0 r (.pair (.addr r) .bit) (.addr r) (fun x => reduce x.1 x.2) 10 := by
  have hw : (Format.pair (.addr r) .bit).width ≤ 2 ^ 0 * (100 + r) ^ 1 := by
    rw [Format.width_pair, Format.width_addr, Format.width_bit]; simp
  have haddr : (Format.addr r).width ≤ 1 + r := by simp
  have base := Cheap.id F hw
  have a := base.fst.comp (unary F haddr (numeric_half F r))
  have b := a.comp (unary F haddr (numeric_inc F r))
  exact (((b.pair a).pair base.snd).comp (cheap_select F r)).mono (by decide)

private theorem broadcast (h t : ℕ) :
    Cheap F h t .bit (.vec h .bit) (fun b _ => b) 1 := by
  apply Cheap.project (c := 0) F _ _ Prod.snd (fun _ _ => rfl)
  · rw [Format.width_bit, pow_zero, mul_one]
    exact Nat.one_le_pow h 2 (by decide)
  · rw [Format.width_vec, Format.width_bit, pow_zero]

theorem cheap_halve (h k r : ℕ) :
    Cheap F h (h + k + r) (Weighted h k r) (Weighted h k r) halveStep 160 := by
  let t := h + k + r
  have hw : (Weighted h k r).width ≤ 2 ^ h * (100 + t) ^ 2 := by
    rw [Format.width_pair, graph_width, Format.width_vec, Format.width_addr, ← mul_add]
    apply Nat.mul_le_mul_left
    dsimp [t]; ring_nf; omega
  have base := Cheap.id F hw
  have m := base.snd
  have bit := unary F (A := .bit) (by rw [Format.width_bit]; omega) (numeric_odd F r)
  have a := m.comp (Cheap.map _ (fun _ : B h => bit.widen (l := t) (by omega)))
  have c := (base.fst.fst.pair a).comp ((cheap_split F h k).widen (l := t) (by omega))
  have hm := cheap_minority F h
  have b := ((base.fst.snd.pair a).pair c).comp (hm.widen (l := t) (by omega))
  have args := ((a.pair c).zip.pair (b.comp (broadcast F h t))).zip
  have mark := cheap_triple F t (fun x => x.1.1 && (x.1.2 == x.2))
  have flag := args.comp (Cheap.map _ (fun _ : B h => mark))
  have next := (m.pair flag).zip.comp
    (Cheap.map _ (fun _ : B h => (cheap_reduce F r).widen (l := t) (by omega)))
  exact (base.fst.pair next).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-!
# Computing a perfect matching

The degree and support are fixed. Append dummy edges, initialize bounded
counters, halve repeatedly, then retain real edges with final count one.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable (F : Type) [Field F] {h k r : ℕ}

private theorem cheap_join (A : Format) (ha : A.width ≤ r) :
    Cheap F h r (.pair (.vec h A) (.vec h A)) (.vec (h + 1) A)
      (fun x => join x.1 x.2) 3 := by
  have hw : 2 ^ h * (2 * A.width) ≤ 2 ^ h * (100 + r) ^ 2 := by
    apply Nat.mul_le_mul_left; nlinarith
  let p (ij : B (h + 1) × A.pins) :=
    Sum.map (fun i => (i, ij.2)) (fun i => (i, ij.2)) ((halves h).symm ij.1)
  apply Cheap.project (c := 2) F _ _ p
  · intro x ⟨i, j⟩
    obtain ⟨i | i, rfl⟩ := (halves h).surjective i <;>
      simp only [p, Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr] <;>
      change A.code (join x.1 x.2 _) j = _ <;>
      simp only [join, Function.comp_apply, Equiv.symm_apply_apply] <;> rfl
  · rw [Format.width_pair, Format.width_vec, ← mul_add, ← two_mul]
    exact hw
  · rw [Format.width_vec, pow_succ, mul_assoc]; exact hw

private theorem cheap_from_bit {A : Format} (ha : A.width ≤ r) (f : Bool → A.obj) :
    Cheap F 0 r .bit A f 2 := by
  have t : Install.Depends (A.code ∘ f ∘ Format.bit.code.symm) 1 := by
    intro i
    exact ⟨Finset.univ, by rfl, fun x y he => by rw [funext (fun j => he j (Finset.mem_univ _))]⟩
  refine ⟨_, t.bnet F, ?_⟩
  change 1 + A.width + (1 + 34 * A.width) ≤ _
  nlinarith

private def coeff (h d : ℕ) (rem : Bool) : B (h + 2) :=
  ⟨if rem then 2 ^ (h + 1) % d else 2 ^ (h + 1) / d, by
    have he : 2 ^ (h + 1) < 2 ^ (h + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    split
    · exact (Nat.mod_le ..).trans_lt he
    · exact (Nat.div_le_self ..).trans_lt he⟩

private abbrev extent (h k : ℕ) := (h + 1) + k + (h + 2)
private abbrev enlarged (h k : ℕ) := Weighted (h + 1) k (h + 2)

private def init (S : Finset (B k)) (d : ℕ) (x : (GraphInput h k).obj) : (enlarged h k).obj :=
  (((join x.1.1 (dummyLabel S), join x.1.2 (dummyLabel S)), dummy h),
    join (fun i => if x.2 i then coeff h d false else 0)
      (fun i => if i.val < S.card then coeff h d true else 0))

private theorem init_val (S : Finset (B k)) (d : ℕ) (x : (GraphInput h k).obj) :
    Fin.val ∘ (init S d x).2 = weights S d x.2 := by
  funext i
  obtain ⟨i | i, rfl⟩ := (halves h).surjective i <;>
    simp only [init, weights, join, Function.comp_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr] <;> split <;> rfl

private theorem cheap_init (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (extent h k) (GraphInput h k) (enlarged h k) (init S d) 20 := by
  let r := extent h k
  have ha : (Format.addr k).width ≤ r := by rw [Format.width_addr]; unfold r extent; omega
  have hz : (Format.addr (h + 2)).width ≤ r := by rw [Format.width_addr]; unfold r extent; omega
  have hw : (GraphInput h k).width ≤ 2 ^ h * (100 + r) ^ 2 := by
    rw [graph_width]
    apply Nat.mul_le_mul_left
    dsimp [r, extent]; ring_nf; omega
  have vec (A : Format) (ha : A.width ≤ r) : (Format.vec h A).width ≤ 2 ^ h * (100 + r) ^ 2 := by
    rw [Format.width_vec]; apply Nat.mul_le_mul_left; nlinarith
  have flag : (Format.vec (h + 1) .bit).width ≤ 2 ^ h * (100 + r) ^ 2 := by
    rw [Format.width_vec, Format.width_bit, mul_one, pow_succ]
    apply Nat.mul_le_mul_left; nlinarith
  have base := Cheap.id F hw
  have label := Cheap.const F hw (vec _ ha) (dummyLabel S)
  have add := cheap_join (h := h) F (.addr k) ha
  have left := (base.fst.fst.pair label).comp add
  have right := (base.fst.snd.pair label).comp add
  have graph := (left.pair right).pair (Cheap.const F hw flag (dummy h))
  have pick := cheap_from_bit F hz (fun b => if b then coeff h d false else 0)
  have real := base.snd.comp (Cheap.map _ (fun _ : B h => pick))
  have fill := Cheap.const F hw (vec _ hz) (fun i => if i.val < S.card then coeff h d true else 0)
  have nums := (real.pair fill).comp (cheap_join (h := h) F (.addr (h + 2)) hz)
  exact (graph.pair nums).mono (by decide)

private theorem cheap_one (r : ℕ) :
    Cheap F 0 r (.addr r) .bit (fun i => decide (i.val = 1)) 3 := by
  refine ⟨10 * r + 1, ?_, by rw [Format.width_addr, Format.width_bit]; ring_nf; omega⟩
  apply Circuit.of_dnet (.refl _) (.refl _) (Control.quotient_test F r 0 1)
  intro i
  simp only [Equiv.coe_refl, Function.comp_id, pow_zero, Nat.div_one]
  exact congrArg (fun j : B r => bits .bit (decide (j.val = 1))) (decode_addr r i).symm

private def finish (x : (enlarged h k).obj) (i : B h) : Bool :=
  decide ((x.2 (halves h (.inl i))).val = 1)

private theorem cheap_finish (h k : ℕ) :
    Cheap F h (extent h k) (enlarged h k) (.vec h .bit) finish 5 := by
  let A := Format.vec h (.addr (h + 2))
  have hw : (enlarged h k).width ≤ 2 ^ h * (100 + extent h k) ^ 2 := by
    rw [Format.width_pair, graph_width, Format.width_vec, Format.width_addr,
      ← mul_add, pow_succ, mul_assoc]
    apply Nat.mul_le_mul_left
    dsimp [extent]; ring_nf; omega
  have hv : A.width ≤ 2 ^ h * (100 + extent h k) ^ 2 := by
    rw [Format.width_vec, Format.width_addr]
    apply Nat.mul_le_mul_left
    dsimp [extent]; ring_nf; omega
  have extract := Cheap.project (A := enlarged h k) (D := A) F hw hv (f := fun x i => x.2 (halves h (.inl i)))
    (fun ij => Sum.inr (halves h (.inl ij.1), ij.2)) (fun _ _ => rfl)
  have test := (cheap_one F (h + 2)).widen (l := extent h k) (by unfold extent; omega)
  exact (extract.comp (Cheap.map _ (fun _ : B h => test))).mono (by decide)

private theorem recost {A D : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F (h + 1) r A D f c) : Cheap F h r A D f (c + 1) := by
  obtain ⟨m, hm, hw⟩ := hf
  refine ⟨m, hm, hw.trans ?_⟩
  rw [pow_succ, pow_succ', mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

private theorem extent_cost {A D : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F h (extent h k) A D f c) : Cheap F h (h + k) A D f (2 * c) := by
  obtain ⟨m, hm, hw⟩ := hf
  refine ⟨m, hm, hw.trans ?_⟩
  rw [pow_mul]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  dsimp [extent]; ring_nf; omega

theorem cheap_matching (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (h + k) (GraphInput h k) (.vec h .bit)
      (fun x => matching S d x.1.1 x.1.2 x.2) 400 := by
  have hc := cheap_halve F (h + 1) k (h + 2)
  have it := recost F (hc.iterate (r := h + 1) (by omega))
  have t := ((cheap_init F h k S d).comp it).comp (cheap_finish F h k)
  convert (extent_cost F t).mono (d := 400) (by decide) using 1
  funext x i
  have hv := (halve_steps (init S d x) (h + 1)).2
  rw [init_val] at hv
  exact congrArg (fun y : B (h + 1) → ℕ => decide (y (halves h (.inl i)) = 1)) hv.symm

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-!
# Circuits for the full edge colouring

Both halves of a bisection occupy one array. The circuit carries
only the two decision bits per edge around the recursive call. Each
level adds one bounded polynomial overhead to the total cost.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable (F : Type) [Field F]

private abbrev Mask (h : ℕ) := Format.vec h .bit
private abbrev Flags (h : ℕ) := Format.pair (Mask h) (Mask h)
private abbrev Local (h : ℕ) := Format.pair (.pair .bit .bit) (.addr h)
private abbrev Final (h : ℕ) := Format.pair (Flags h) (Perm h)

private theorem cheap_combine (h d : ℕ) : Cheap F 0 h (Local h) (.addr h)
    (fun x => combine d x.1.1 x.1.2 x.2) 30 := by
  have hw : (Local h).width ≤ 2 ^ 0 * (100 + h) ^ 1 := by simp [Local]
  have hw' : (Format.addr h).width ≤ 2 ^ 0 * (100 + h) ^ 1 := by simp
  have inp := Cheap.id F hw
  let z : B h := ⟨(d - 1) % 2 ^ h, Nat.mod_lt _ (Nat.two_pow_pos h)⟩
  have fixed := Cheap.const F hw hw' z
  have add : Cheap F 0 h (.pair (.addr h) (.addr h)) (.addr h) (fun x => x.1 + x.2) 3 :=
    ⟨_, numeric_add F h, by simp only [Format.width_pair, Format.width_addr]; ring_nf; omega⟩
  have inc : Cheap F 0 h (.addr h) (.addr h) (fun x => x + 1) 3 :=
    ⟨_, numeric_inc F h, by simp only [Format.width_addr]; ring_nf; omega⟩
  have dbl := (inp.snd.pair inp.snd).comp add
  have c := (((dbl.comp inc).pair dbl).pair inp.fst.snd).comp (cheap_select F h)
  have t := ((fixed.pair c).pair inp.fst.fst).comp (cheap_select F h)
  convert t.mono (d := 30) (by decide) using 1
  funext ⟨⟨p, q⟩, j⟩
  change combine d p q j = if p then z else if q then j + j + 1 else j + j
  cases p <;> cases q <;> apply Fin.ext <;> simp [combine, z, Fin.add_def, two_mul]

private def collect (h d : ℕ) (x : (Final h).obj) (i : B h) : B h :=
  combine d (x.1.1 i) (x.1.2 i) (x.2 i)

private theorem cheap_collect (h d : ℕ) :
    Cheap F h h (Final h) (Perm h) (collect h d) 32 := by
  have hw : (Final h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
    simp only [Format.width_pair, Format.width_vec, Format.width_addr,
      pow_one, ← mul_add]
    rw [Format.width_bit]
    gcongr
    omega
  have inp := Cheap.id F hw
  have args := (inp.fst.zip.pair inp.snd).zip
  exact (args.comp (Cheap.map _ (fun _ : B h => cheap_combine F h d))).mono (by decide)

private theorem cheap_rest : Cheap F 0 0 (.pair .bit .bit) .bit
    (fun x => x.1 && !x.2) 1 := by
  have h := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && !x.2) (by decide)
  exact ⟨1, Circuit.of_dnet (.refl _) (.refl _) h (by intro x; rfl), by simp⟩

private theorem cheap_double (k : ℕ) : Cheap F 0 k (.pair (.addr k) .bit) (.addr (k + 1))
    (fun x => double x.1 x.2) 3 :=
  ⟨_, numeric_double F k, by
    rw [Format.width_pair, Format.width_addr, Format.width_addr, Format.width_bit]; ring_nf; omega⟩

private noncomputable def prepare (h k : ℕ) (S : Finset (B k)) (d : ℕ)
    (x : (GraphInput h k).obj) : (Flags h).obj × (GraphInput h (k + 1)).obj :=
  let y := retired S d x.1.1 x.1.2 x.2
  let a := rest x.2 y
  let b := split x.1.1 x.1.2 a
  ((y, b), (nextEnd x.1.1 b, nextEnd x.1.2 b), a)

private theorem width_input (h k : ℕ) : (GraphInput h k).width ≤ 2 ^ h * (100 + (h + k)) ^ 2 := by
  rw [graph_width]
  gcongr
  ring_nf
  omega

private theorem cheap_prepare (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (h + k) (GraphInput h k) (.pair (Flags h) (GraphInput h (k + 1)))
      (prepare h k S d) 415 := by
  have hw := width_input h k
  have mask : (Mask h).width ≤ 2 ^ h * (100 + (h + k)) ^ 2 := by
    rw [Format.width_vec, Format.width_bit]
    gcongr
    ring_nf
    omega
  have inp := Cheap.id F hw
  have y : Cheap F h (h + k) (GraphInput h k) (Mask h)
      (fun x => retired S d x.1.1 x.1.2 x.2) 400 := by
    by_cases he : d % 2 = 0
    · simp only [retired, he, ite_true]
      exact (Cheap.const F hw mask (fun _ => false)).mono (by decide)
    · simp only [retired, he, ite_false]
      exact cheap_matching F h k S d
  have a := ((inp.snd.pair y).zip).comp
    (Cheap.map _ (fun _ : B h => (cheap_rest F).widen (l := h + k) (by omega)))
  have b := (inp.fst.pair a).comp (cheap_split F h k)
  have ext := Cheap.map _ (fun _ : B h => (cheap_double F k).widen (l := h + k) (by omega))
  have left := ((inp.fst.fst.pair b).zip).comp ext
  have right := ((inp.fst.snd.pair b).zip).comp ext
  exact ((y.pair b).pair ((left.pair right).pair a)).mono (by decide)

private theorem recurse_cost (fuel h k K : ℕ) (hk : h + k + fuel ≤ K) (S : Finset (B k)) (d : ℕ) :
    ∃ m, Circuit F (GraphInput h k) (Perm h) (fun x => recurse fuel S d x.1.1 x.1.2 x.2) m ∧
      (GraphInput h k).width + (Perm h).width + m ≤ (2 * fuel + 1) * (2 ^ h * (100 + K) ^ 415) := by
  induction fuel generalizing k d with
  | zero =>
    have ho : (Perm h).width ≤ 2 ^ h * (100 + (h + k)) ^ 2 := by
      rw [Format.width_vec, Format.width_addr]
      gcongr
      ring_nf
      omega
    have c := Cheap.const F (width_input h k) ho (fun _ => 0)
    obtain ⟨m, hm, le⟩ := (c.widen (l := K) (by omega)).mono (d := 415) (by decide)
    exact ⟨m, hm, by simpa only [mul_zero, zero_add, one_mul] using le⟩
  | succ n ih =>
    obtain ⟨a, ha, la⟩ := (cheap_prepare F h k S d).widen (l := K) (by omega)
    obtain ⟨b, hb, lb⟩ := ih (k + 1) (by omega) (enlarge S) (d / 2)
    obtain ⟨c, hc, lc⟩ := ((cheap_collect F h d).widen (l := K) (by omega)).mono
      (d := 415) (by decide)
    have net := (ha.comp ((Circuit.id F (Flags h)).par hb)).comp hc
    refine ⟨a + ((Flags h).width + b) + c, ?_, ?_⟩
    · simp only [recurse]
      exact net
    · rw [Format.width_pair (Flags h) _] at la
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, add_mul]
      omega

private theorem total_cost (h k c d : ℕ) (le : 2 + 2 * c ≤ d) :
    (2 * (h + 1) + 1) * (2 ^ h * (100 + (h + k + (h + 1))) ^ c) ≤ 2 ^ h * (100 + (h + k)) ^ d := by
  let x := 100 + (h + k)
  have ha : 100 + (h + k + (h + 1)) ≤ x ^ 2 := by unfold x; ring_nf; omega
  have hb : 2 * (h + 1) + 1 ≤ x ^ 2 := by unfold x; ring_nf; omega
  have hx : 0 < x := by omega
  calc
    _ ≤ x ^ 2 * (2 ^ h * (x ^ 2) ^ c) := Nat.mul_le_mul hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
    _ = 2 ^ h * x ^ (2 + 2 * c) := by rw [pow_add, pow_mul, mul_left_comm]
    _ ≤ 2 ^ h * x ^ d := Nat.mul_le_mul_left (2 ^ h) (Nat.pow_le_pow_right hx le)

theorem cheap_colours (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (h + k) (GraphInput h k) (Perm h)
      (fun x => colours S d x.1.1 x.1.2 x.2) 860 := by
  obtain ⟨m, hm, hc⟩ := recurse_cost F (h + 1) h k (h + k + (h + 1)) le_rfl S d
  refine ⟨m, hm, hc.trans ?_⟩
  exact total_cost h k 415 860 (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-!
# Cost of the three permutation controllers

Fixed chart tables are read in parallel. A colour determines an offset
in a fiber. Two permutation inversions and two more reads suffice to
construct all three factor lists.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private theorem cheap_add (F : Type) [Field F] (h : ℕ) :
    Cheap F 0 h (.pair (.addr h) (.addr h)) (.addr h) (fun x => x.1 + x.2) 4 := by
  refine ⟨_, numeric_add F h, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  ring_nf
  omega

namespace Chart

variable (F : Type) [Field F] {h : ℕ} (p : Chart h)

private theorem width_perm : (Perm h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
  simp [Perm]

private theorem width_mask : (Format.vec h .bit).width ≤ 2 ^ h * (100 + h) ^ 1 := by
  rw [Format.width_vec, Format.width_bit, pow_one]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem read_table (h : ℕ) : Cheap F h h (.pair (Perm h) (Perm h)) (Perm h)
    (fun x => x.1 ∘ x.2) 8 :=
  Cheap.lookup F h h (.addr h) le_rfl (by rw [Format.width_addr])

private theorem route_cheap {b c : (Perm h).obj → (Perm h).obj} {n : ℕ}
    (hb : Cheap F h h (Perm h) (Perm h) b n) (hc : Cheap F h h (Perm h) (Perm h) c n) :
    Cheap F h h (Perm h) (Perm h) (fun y => p.route (b y) (c y)) (n + 20) := by
  have add := Cheap.map _ (fun _ : B h => cheap_add F h)
  have pos := ((hb.pair hc).zip).comp add
  have table := Cheap.const F (width_perm (h := h)) width_perm p.location
  have self := Cheap.const F (width_perm (h := h)) width_perm id
  have mask := Cheap.const F (width_perm (h := h)) width_mask p.mask
  have get := (table.pair pos).comp (read_table F h)
  have data := ((get.pair self).zip.pair mask).zip
  exact (data.comp (Cheap.map _ (fun _ : B h => cheap_select F h))).mono (by omega)

private theorem twice_height (h n m : ℕ) (hm : m = 2 * n) : (100 + (h + h)) ^ n ≤ (100 + h) ^ m := by
  rw [hm, pow_mul]
  exact Nat.pow_le_pow_left (by ring_nf; omega) n

theorem run_cheap (inv : (B h → B h) → (B h → B h))
    (hi : Cheap F h h (Perm h) (Perm h) inv 100)
    (hl : Cheap F h (h + h) (GraphInput h h) (Perm h)
      (fun x => colours p.support p.degree x.1.1 x.1.2 x.2) 860) :
    Cheap F h h (Perm h) (.pair (Perm h) (.pair (Perm h) (Perm h))) (p.run inv) 1800 := by
  have cheapLabel : Cheap F h h (GraphInput h h) (Perm h)
      (fun x => colours p.support p.degree x.1.1 x.1.2 x.2) 1720 := by
    obtain ⟨m, hm, hc⟩ := hl
    refine ⟨m, hm, hc.trans (Nat.mul_le_mul_left _ ?_)⟩
    exact twice_height h 860 1720 rfl
  have y := Cheap.id F (width_perm (h := h))
  have mask := Cheap.const F (width_perm (h := h)) width_mask p.mask
  have a := Cheap.const F (width_perm (h := h)) width_perm p.base
  have b := (a.pair y).comp (read_table F h)
  have c : Cheap F h h (Perm h) (Perm h) p.label 1721 :=
    ((a.pair b).pair mask).comp cheapLabel
  have L := route_cheap F p (a.mono (d := 1721) (by decide)) c
  have R := route_cheap F p (b.mono (d := 1721) (by decide)) c
  have u := (y.pair (R.comp hi)).comp (read_table F h)
  have v := (R.pair (L.comp hi)).comp (read_table F h)
  exact (u.pair (v.pair L)).mono (by decide)

end Chart

theorem factors (F : Type) [Field F] : Factors F 1800 := by
  intro h X C A D _ _ _ _ s e
  obtain ⟨inv, hcost, hi⟩ := cheap_inverse F h
  obtain ⟨p, hp⟩ := chart_exists h X C A D s e inv hi
  exact ⟨p.run inv, p.run_cheap F inv hcost (cheap_colours F h h p.support p.degree), hp⟩

end OAI.LinearAlgebra.MatrixExponent.Coloring
end


