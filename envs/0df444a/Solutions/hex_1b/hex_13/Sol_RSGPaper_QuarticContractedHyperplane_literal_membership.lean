-- Prove2me | solution 1 for RSGPaper.QuarticContractedHyperplane.literal_membership
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:09:00.071174+00:00
-- url     : https://prove2.me/submissions/bb0ff336-1e33-49b6-b629-100228f17a0a

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField

section

set_option autoImplicit false

namespace RSGPaper.BooleanMonomials

variable {k : ℕ}

theorem monomial_indicator (A B : Finset (Fin k)) :
    monomial A (indicator B) = if A ⊆ B then 1 else 0 := by
  classical
  by_cases subset : A ⊆ B
  · rw [if_pos subset]
    apply Finset.prod_eq_one
    intro i inside
    simp [indicator,subset inside]
  · rw [if_neg subset]
    obtain ⟨i,inside,outside⟩ := Finset.not_subset.mp subset
    apply Finset.prod_eq_zero inside
    simp [indicator,outside]

theorem eval_indicator (coeff : Coefficients k) (B : Finset (Fin k)) :
    eval coeff (indicator B) = ∑ A ∈ B.powerset, coeff A := by
  classical
  have regions : (Finset.univ.filter fun A : Finset (Fin k) => A ⊆ B) = B.powerset := by
    ext A
    simp [Finset.mem_powerset]
  simp only [eval, monomial_indicator, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, regions]

def flip (j : Fin k) (x : Cube k) : Cube k := x + indicator {j}

theorem flip_other (j i : Fin k) (distinct : i ≠ j) (x : Cube k) : flip j x i = x i := by
  simp [flip, indicator, distinct]

theorem flip_here (j : Fin k) (x : Cube k) : flip j x j = x j + 1 := by
  simp [flip, indicator]

theorem monomial_erase (A : Finset (Fin k)) (j : Fin k) (inside : j ∈ A) (x : Cube k) :
    monomial A x = x j * monomial (A.erase j) x := by
  unfold monomial
  exact (Finset.mul_prod_erase A x inside).symm

theorem monomial_flip (A : Finset (Fin k)) (j : Fin k) (x : Cube k) :
    monomial A (flip j x) + monomial A x =
      if j ∈ A then monomial (A.erase j) x else 0 := by
  classical
  have twice : ∀ b : Bit, b + b = 0 := by decide
  by_cases inside : j ∈ A
  · rw [if_pos inside, monomial_erase A j inside, monomial_erase A j inside, flip_here]
    have same : monomial (A.erase j) (flip j x) = monomial (A.erase j) x := by
      unfold monomial
      apply Finset.prod_congr rfl
      intro i belongs
      exact flip_other j i (Finset.ne_of_mem_erase belongs) x
    rw [same]
    calc
      _ = (x j + x j) * monomial (A.erase j) x + monomial (A.erase j) x := by ring
      _ = _ := by rw [twice, zero_mul, zero_add]
  · rw [if_neg inside]
    have same : monomial A (flip j x) = monomial A x := by
      unfold monomial
      apply Finset.prod_congr rfl
      intro i belongs
      exact flip_other j i (fun h => inside (h ▸ belongs)) x
    rw [same, twice]

theorem eval_flip_formula (c : Coefficients k) (j : Fin k) (x : Cube k) :
    eval c (flip j x) + eval c x =
      ∑ A : Finset (Fin k), if j ∈ A then c A * monomial (A.erase j) x else 0 := by
  simp only [eval, ← Finset.sum_add_distrib, ← mul_add, monomial_flip, mul_ite, mul_zero]

theorem derivative_eval (j : Fin k) (c : Coefficients k) (x : Cube k) :
    eval (derivative j c) x = eval c (flip j x) + eval c x := by
  classical
  rw [eval_flip_formula, ← Finset.sum_filter]
  have second : eval (derivative j c) x =
      ∑ T ∈ (Finset.univ.filter fun T : Finset (Fin k) => j ∉ T), c (insert j T) * monomial T x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    by_cases mem : j ∈ T <;> simp [derivative, mem]
  rw [second]
  symm
  refine Finset.sum_nbij' (fun A : Finset (Fin k) => A.erase j) (insert j) ?_ ?_ ?_ ?_ ?_
  · intro A _
    simp
  · intro A _
    simp
  · intro A h
    exact Finset.insert_erase ((Finset.mem_filter.mp h).2)
  · intro A h
    exact Finset.erase_insert ((Finset.mem_filter.mp h).2)
  · intro A h
    rw [Finset.insert_erase ((Finset.mem_filter.mp h).2)]

end RSGPaper.BooleanMonomials

end

section

set_option autoImplicit false

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem dot_swap (u v : Cube m) : dot u v = dot v u := by
  simp only [dot]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dot_left_add (u v z : Cube m) : dot (u+v) z = dot u z+dot v z := by
  rw [dot_swap (u+v),dot_right_add,dot_swap z u,dot_swap z v]

theorem dot_right_smul (u v : Cube m) (w : Bit) : dot u (w•v) = w*dot u v := by
  have scalar : ∀ w : Bit, w = 0 ∨ w = 1 := by decide
  rcases scalar w with rfl | rfl
  · simp [dot]
  · simp

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticChannelLayout

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticPrimaryLayout

theorem real_support {side : ℕ} (slot : Slot side) (negative : Bool) (g : Group) :
    realCoord g (slot g) ∈ literalSupport slot negative :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))

end RSGPaper.QuarticChannelLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticComplementPairs

open QuarticChannelLayout

theorem entries_injective : Function.Injective entries := by
  rintro ⟨⟨a,b⟩,ab⟩ ⟨⟨c,d⟩,cd⟩ same
  have first : a ∈ entries ⟨(c,d),cd⟩ := by rw [← same]; simp [entries]
  have other : c ∈ entries ⟨(a,b),ab⟩ := by rw [same]; simp [entries]
  have second : b ∈ entries ⟨(c,d),cd⟩ := by rw [← same]; simp [entries]
  simp only [entries,Finset.mem_insert,Finset.mem_singleton] at first other second
  have ac : a = c := by
    rcases first with equal | high
    · exact equal
    · rcases other with equal | low
      · exact equal.symm
      · have ba : b < a := by
          calc
            b = c := low.symm
            _ < d := cd
            _ = a := high.symm
        exact False.elim ((lt_irrefl a) (ab.trans ba))
  have bd : b = d := second.resolve_left (fun eq => (ne_of_gt ab) (eq.trans ac.symm))
  exact Subtype.ext (Prod.ext ac bd)

theorem opposite_entries (p : Pair) : entries (opposite p) = remaining p := by
  have included : entries (opposite p) ⊆ remaining p := by
    intro x member
    rcases Finset.mem_insert.mp member with h | h
    · exact h ▸ Finset.min'_mem (remaining p) (remaining_nonempty p)
    · exact (Finset.mem_singleton.mp h) ▸ Finset.max'_mem (remaining p) (remaining_nonempty p)
  apply Finset.eq_of_subset_of_card_le included
  rw [remaining_card,entries_card]

theorem opposite_involutive : Function.Involutive opposite := by
  intro p
  apply entries_injective
  rw [opposite_entries,remaining,opposite_entries]
  ext x
  simp [remaining]

end RSGPaper.QuarticComplementPairs

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticSliceLayout

open QuarticChannelLayout
open QuarticComplementPairs

variable {side : ℕ}

theorem slice_card (t : SliceTerm side) : (sliceSupport t).card = 4 := by
  have separate : (opposite t.allocation).val.1 ≠ (opposite t.allocation).val.2 := ne_of_lt (opposite t.allocation).property
  have left : leftCore t ∉ ({rightCore t} : Finset (DataIndex side)) := by
    simp [leftCore,rightCore,separate]
  have aux : auxiliary t.allocation t.squared t.aux ∉ ({leftCore t,rightCore t} : Finset (DataIndex side)) := by
    simp [auxiliary,leftCore,rightCore]
  have select : selector t.allocation ∉ ({auxiliary t.allocation t.squared t.aux,leftCore t,rightCore t} : Finset (DataIndex side)) := by
    simp [selector,auxiliary,leftCore,rightCore]
  rw [sliceSupport,Finset.card_insert_of_notMem select,Finset.card_insert_of_notMem aux,
    Finset.card_insert_of_notMem left,Finset.card_singleton]

theorem sliceSupport_injective : Function.Injective (@sliceSupport side) := by
  rintro ⟨p,b,a,x,y⟩ ⟨p',b',a',x',y'⟩ equal
  have select : selector (side := side) p ∈ sliceSupport ⟨p',b',a',x',y'⟩ := by
    rw [← equal]
    simp [sliceSupport]
  have shared : p = p' := by
    simpa [sliceSupport,selector,auxiliary,leftCore,rightCore] using select
  subst p'
  have aux : auxiliary p b a ∈ sliceSupport ⟨p,b',a',x',y'⟩ := by
    rw [← equal]
    simp [sliceSupport]
  have same_aux : b = b' ∧ a = a' := by simpa [sliceSupport,selector,auxiliary,leftCore,rightCore] using aux
  obtain ⟨rfl,rfl⟩ := same_aux
  have distinct : (opposite p).val.1 ≠ (opposite p).val.2 := ne_of_lt (opposite p).property
  have first : leftCore (⟨p,b,a,x,y⟩ : SliceTerm side) ∈ sliceSupport ⟨p,b,a,x',y'⟩ := by
    rw [← equal]
    simp [sliceSupport]
  have second : rightCore (⟨p,b,a,x,y⟩ : SliceTerm side) ∈ sliceSupport ⟨p,b,a,x',y'⟩ := by
    rw [← equal]
    simp [sliceSupport]
  have xeq : x = x' := by simpa [sliceSupport,selector,auxiliary,leftCore,rightCore,distinct] using first
  have yeq : y = y' := by simpa [sliceSupport,selector,auxiliary,leftCore,rightCore,Ne.symm distinct] using second
  rw [xeq,yeq]

theorem real_and_fixed_disjoint (slot : Slot side) (t : SliceTerm side) : realSupport slot ≠ sliceSupport t := by
  intro equal
  have present : selector (side := side) t.allocation ∈ realSupport slot := by
    rw [equal]
    simp [sliceSupport]
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp present
  cases eq

end RSGPaper.QuarticSliceLayout

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticField

variable {F : Type} [Field F]

section Trace

variable [Finite F] [Algebra (ZMod 2) F]

local notation "trace" => Algebra.trace (ZMod 2) F

lemma frobenius_square : Function.Bijective (fun a : F => a ^ 2) := by
  have identity := FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod 2) F
  rw [ZMod.card] at identity
  rw [← identity]
  exact (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F).bijective

lemma trace_square (a : F) : trace (a ^ 2) = trace a := by
  have identity := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod 2) F) a
  rw [ZMod.card] at identity
  rw [← identity, Algebra.trace_eq_of_algEquiv]

end Trace

end RSGPaper.QuarticField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticSliceCoefficients

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticFieldCoordinates

variable {side : ℕ}

theorem fixed_read (term : SliceTerm side) : fixedQuartic (sliceSupport term) = traceValue term := by
  classical
  unfold fixedQuartic
  rw [Finset.sum_eq_single term]
  · simp
  · intro other _ distinct
    exact if_neg fun same => distinct (sliceSupport_injective same)
  · simp

theorem fixed_vanishes {support : Finset (DataIndex side)}
    (absent : ∀ term : SliceTerm side, sliceSupport term ≠ support) : fixedQuartic support = 0 := by
  simp [fixedQuartic,absent]

theorem real_vanishes (weight : Slot side → Bit) {support : Finset (DataIndex side)}
    (absent : ∀ slot : Slot side, realSupport slot ≠ support) : realQuartic weight support = 0 := by
  simp [realQuartic,absent]

theorem polarity_card (side : ℕ) : (polarityTags side).card = 3 := by
  unfold polarityTags
  have inj : Function.Injective (tagCoord side) := by
    intro i j equal
    exact congrArg dataGroup equal
  rw [Finset.card_image_of_injective _ inj]
  decide

theorem slice_read (weight : Slot side → Bit) (term : SliceTerm side) :
    channelCoefficients weight (sliceSupport term) = traceValue term := by
  have diff : sliceSupport term ≠ polarityTags side := by
    intro equal
    have sizes := congrArg Finset.card equal
    rw [slice_card,polarity_card] at sizes
    omega
  rw [channelCoefficients,fixedCubic,if_neg diff,zero_add,fixed_read,
    real_vanishes weight (fun slot => real_and_fixed_disjoint slot term),add_zero]

end RSGPaper.QuarticSliceCoefficients

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticTripleGuard

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

theorem direction_join (a b : Cube k) (f : Cube k → Bit) (x : Cube k) :
    direction (a+b) f x = direction a f x+direction b f x+direction a (direction b f) x := by
  simp only [direction,add_assoc]
  symm
  calc
    _ = f (x+(a+b))+f x+(f x+f x)+(f (x+a)+f (x+a))+(f (x+b)+f (x+b)) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

end RSGPaper.QuarticTripleGuard

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticDifferenceDegree

open BooleanMonomials

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

def Kills : ℕ → (A → Bit) → Prop
  | 0,f => f = 0
  | n+1,f => ∀ a, Kills n (QuarticJointGuards.delta a f)

def shift (a : A) (f : A → Bit) : A → Bit := fun x => f (x+a)

theorem delta_zero (a : A) : QuarticJointGuards.delta a (0 : A → Bit) = 0 := by
  funext x
  change (0 : Bit)+0=0
  simp

theorem kills_zero (n : ℕ) : Kills n (0 : A → Bit) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    intro a
    rw [delta_zero]
    exact ih

theorem kills_later (n : ℕ) (f : A → Bit) (h : Kills n f) : Kills (n+1) f := by
  induction n generalizing f with
  | zero =>
    change f = 0 at h
    rw [h]
    exact kills_zero _
  | succ n ih =>
    intro a
    exact ih _ (h a)

theorem kills_mono (n m : ℕ) (h : n ≤ m) (f : A → Bit) (hf : Kills n f) : Kills m f := by
  induction m, h using Nat.le_induction with
  | base => exact hf
  | succ m _ ih => exact kills_later m f ih

theorem delta_add (a : A) (f g : A → Bit) : QuarticJointGuards.delta a (f+g) = QuarticJointGuards.delta a f+QuarticJointGuards.delta a g := by
  funext x
  change f (x+a)+g (x+a)+(f x+g x) = f (x+a)+f x+(g (x+a)+g x)
  abel

theorem kills_add (n : ℕ) (f g : A → Bit) (hf : Kills n f) (hg : Kills n g) : Kills n (f+g) := by
  induction n generalizing f g with
  | zero =>
    change f = 0 at hf
    change g = 0 at hg
    change f+g=0
    simp [hf,hg]
  | succ n ih =>
    intro a
    rw [delta_add]
    exact ih _ _ (hf a) (hg a)

theorem delta_shift (a b : A) (f : A → Bit) : QuarticJointGuards.delta b (shift a f) = shift a (QuarticJointGuards.delta b f) := by
  funext x
  simp only [QuarticJointGuards.delta,shift,add_assoc,add_comm a b]

theorem kills_shift (n : ℕ) (a : A) (f : A → Bit) (hf : Kills n f) : Kills n (shift a f) := by
  induction n generalizing f with
  | zero =>
    change f=0 at hf
    subst f
    rfl
  | succ n ih =>
    intro b
    rw [delta_shift]
    exact ih _ (hf b)

theorem delta_product (a : A) (f g : A → Bit) :
    QuarticJointGuards.delta a (f*g) = QuarticJointGuards.delta a f * shift a g + f * QuarticJointGuards.delta a g := by
  funext x
  change f (x+a)*g (x+a)+f x*g x =
    (f (x+a)+f x)*g (x+a)+f x*(g (x+a)+g x)
  calc
    _ = f (x+a)*g (x+a)+f x*g x+(f x*g (x+a)+f x*g (x+a)) := by
      rw [QuarticCayley.double,add_zero]
    _ = _ := by ring

theorem kills_product (m n : ℕ) (f g : A → Bit) (hf : Kills (m+1) f) (hg : Kills (n+1) g) :
    Kills (m+n+1) (f*g) := by
  have bound (total : ℕ) : ∀ m n : ℕ, m+n = total → ∀ f g : A → Bit,
      Kills (m+1) f → Kills (n+1) g → Kills (m+n+1) (f*g) := by
    induction total using Nat.strong_induction_on with
    | h total smaller =>
      intro p q sum u v hu hv a
      rw [delta_product]
      apply kills_add
      · cases p with
        | zero =>
          have vanish : QuarticJointGuards.delta a u = 0 := hu a
          rw [vanish,zero_mul]
          exact kills_zero _
        | succ p =>
          have lower := smaller (p+q) (by omega) p q rfl (QuarticJointGuards.delta a u)
            (shift a v) (hu a) (kills_shift _ a v hv)
          simpa only [Nat.succ_add] using lower
      · cases q with
        | zero =>
          have vanish : QuarticJointGuards.delta a v = 0 := hv a
          rw [vanish,mul_zero]
          exact kills_zero _
        | succ q => exact smaller (p+q) (by omega) p q rfl u (QuarticJointGuards.delta a v) hu (hv a)
  exact bound (m+n) m n rfl f g hf hg

theorem kills_constant (c : Bit) : Kills 1 (fun _ : A => c) := by
  intro a
  funext x
  exact QuarticCayley.double c

theorem kills_linear (f : A →ₗ[Bit] Bit) : Kills 2 f := by
  intro a
  have constant : QuarticJointGuards.delta a f = fun _ => f a := by
    funext x
    simp only [QuarticJointGuards.delta,map_add]
    rw [add_right_comm,QuarticCayley.double,zero_add]
  rw [constant]
  exact kills_constant _

theorem kills_smul (n : ℕ) (c : Bit) (f : A → Bit) (h : Kills n f) : Kills n (c•f) := by
  have bit : ∀ b : Bit, b=0 ∨ b=1 := by decide
  rcases bit c with rfl | rfl
  · rw [zero_smul]
    exact kills_zero _
  · rwa [one_smul]

theorem kills_sum {I : Type} (n : ℕ) (s : Finset I) (f : I → A → Bit)
    (h : ∀ i ∈ s, Kills n (f i)) : Kills n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (kills_zero n : Kills n (0 : A → Bit))
  | @insert i s outside ih =>
    rw [Finset.sum_insert outside]
    exact kills_add n _ _ (h i (Finset.mem_insert_self _ _)) (ih fun j mem => h j (Finset.mem_insert_of_mem mem))

theorem kills_product_linear {I : Type} (s : Finset I) (forms : I → A →ₗ[Bit] Bit) :
    Kills (s.card+1) (∏ i ∈ s, (forms i : A → Bit)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_add,Finset.prod_empty]
    change Kills 1 (fun _ : A => (1 : Bit))
    exact kills_constant 1
  | @insert i s outside ih =>
    rw [Finset.prod_insert outside,Finset.card_insert_of_notMem outside]
    simpa only [Nat.one_add] using kills_product 1 s.card _ _ (kills_linear (forms i)) ih

variable {k : ℕ}

theorem kills_monomial (s : Finset (Fin k)) : Kills (s.card+1) (monomial s) := by
  have expand : monomial s = ∏ i ∈ s, (LinearMap.proj i : Cube k →ₗ[Bit] Bit).toFun := by
    funext x
    simp [monomial,Finset.prod_apply,LinearMap.proj_apply]
  rw [expand]
  exact kills_product_linear s (fun i => LinearMap.proj i)

theorem kills_eval (c : Coefficients k) (degree : ℕ) (bound : ∀ s, degree < s.card → c s = 0) :
    Kills (degree+1) (eval c) := by
  have expand : eval c = ∑ s : Finset (Fin k), c s • monomial s := by
    funext x
    simp [eval,Finset.sum_apply,smul_eq_mul]
  rw [expand]
  apply kills_sum
  intro s _
  by_cases good : s.card ≤ degree
  · exact kills_smul _ _ _ (kills_mono _ _ (Nat.add_le_add_right good 1) _ (kills_monomial s))
  · rw [bound s (Nat.lt_of_not_ge good),zero_smul]
    exact kills_zero _

theorem kills_gradient (c : Coefficients k) (degree : ℕ) (bound : ∀ s, degree+1 < s.card → c s = 0)
    (i : Fin k) : Kills (degree+1) (fun x => CubicGauge.gradient c x i) := by
  change Kills (degree+1) (eval (derivative i c))
  apply kills_eval
  intro s large
  unfold derivative
  split
  · rfl
  · rename_i outside
    apply bound
    rw [Finset.card_insert_of_notMem outside]
    omega

end RSGPaper.QuarticDifferenceDegree

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticThirdDerivatives

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree
open QuarticTripleGuard

variable {k : ℕ}

theorem first_add (f : Cube k → Bit) (degree : Kills 4 f) (a a' b c : Cube k) :
    value f (a+a') b c = value f a b c + value f a' b c := by
  have vanish : direction a (direction a' (direction b (direction c f))) = 0 := degree c b a' a
  unfold value mixed
  rw [direction_join,vanish] <;> simp

theorem second_add (f : Cube k → Bit) (degree : Kills 4 f) (a b b' c : Cube k) :
    value f a (b+b') c = value f a b c+value f a b' c := by
  rw [first_comm f a (b+b') c,first_add f degree,first_comm f b a c,first_comm f b' a c]

theorem third_add (f : Cube k → Bit) (degree : Kills 4 f) (a b c c' : Cube k) :
    value f a b (c+c') = value f a b c+value f a b c' := by
  rw [last_comm f a b (c+c'),second_add f degree,last_comm f a c b,last_comm f a c' b]

theorem first_zero (f : Cube k → Bit) (b c : Cube k) : value f 0 b c = 0 := by
  unfold value mixed direction
  rw [add_zero,QuarticCayley.double]

theorem second_zero (f : Cube k → Bit) (a c : Cube k) : value f a 0 c = 0 := by
  rw [first_comm f a 0 c,first_zero]

theorem third_zero (f : Cube k → Bit) (a b : Cube k) : value f a b 0 = 0 := by
  rw [last_comm f a b 0,second_zero]

/-- The mixed third differences of a degree-three coordinate form a trilinear functional. -/
def functional (f : Cube k → Bit) (degree : Kills 4 f) :
    Cube k →ₗ[Bit] Cube k →ₗ[Bit] Cube k →ₗ[Bit] Bit where
  toFun a := {
    toFun b := {
      toFun c := value f a b c
      map_add' c c' := third_add f degree a b c c'
      map_smul' t c := by
        have bit : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
        change value f a b (t•c) = t • value f a b c
        rcases bit t with rfl | rfl <;> simp [third_zero]
    }
    map_add' b b' := by
      apply DFunLike.ext
      intro c
      exact second_add f degree a b b' c
    map_smul' t b := by
      apply DFunLike.ext
      intro c
      have bit : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
      change value f a (t•b) c = t • value f a b c
      rcases bit t with rfl | rfl <;> simp [second_zero]
  }
  map_add' a a' := by
    apply DFunLike.ext
    intro b
    apply DFunLike.ext
    intro c
    exact first_add f degree a a' b c
  map_smul' t a := by
    apply DFunLike.ext
    intro b
    apply DFunLike.ext
    intro c
    have bit : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
    change value f (t•a) b c = t • value f a b c
    rcases bit t with rfl | rfl <;> simp [first_zero]

end RSGPaper.QuarticThirdDerivatives

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticDataTensor

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree
open QuarticThirdDerivatives

variable {k : ℕ}

def form (p : Coefficients k) (u a b c : Cube k) : Bit := dot u (tensor p a b c)

theorem coordinate_degree (p : Coefficients k) (bound : HomogeneousBound p) (i : Fin k) :
    Kills 4 (coordinate (gradient p) i) := kills_gradient p 3 bound i

theorem dot_basis (x : Cube k) (i : Fin k) : dot (e i) x = x i := by
  change (∑ j, indicator {i} j * x j) = _
  simp [indicator,eq_comm]

theorem basis_entry (p : Coefficients k) (i j l q : Fin k) :
    form p (e i) (e j) (e l) (e q) =
      if i ≠ j ∧ i ≠ l ∧ i ≠ q ∧ j ≠ l ∧ j ≠ q ∧ l ≠ q then p {i,q,l,j} else 0 := by
  rw [form,dot_basis]
  have reads (t : Fin k) (c : Coefficients k) : direction (e t) (eval c) = eval (derivative t c) :=
    funext (fun x => (derivative_eval t c x).symm)
  have eval_origin (c : Coefficients k) : eval c 0 = c ∅ := by
    have point : indicator (∅ : Finset (Fin k)) = 0 := by funext i; simp [indicator]
    simpa only [point,Finset.powerset_empty,Finset.sum_singleton] using eval_indicator c ∅
  change direction (e j) (direction (e l) (direction (e q) (eval (derivative i p)))) 0 = _
  rw [reads q,reads l,reads j,eval_origin]
  by_cases ij : i = j <;> by_cases il : i = l <;> by_cases iq : i = q <;>
    by_cases jl : j = l <;> by_cases jq : j = q <;> by_cases lq : l = q <;>
    simp_all [derivative,eq_comm]

def linearFirst (p : Coefficients k) (bound : HomogeneousBound p) (b c : Cube k) :
    Cube k →ₗ[Bit] Cube k :=
  LinearMap.pi fun i =>
    LinearMap.flip (LinearMap.flip (functional (coordinate (gradient p) i) (coordinate_degree p bound i)) b) c

def contraction (u : Cube k) : Cube k →ₗ[Bit] Bit where
  toFun := dot u
  map_add' := QuarticFirstPolar.dot_right_add u
  map_smul' t v := QuarticFirstPolar.dot_right_smul u v t

def firstForm (p : Coefficients k) (a b c : Cube k) : Cube k →ₗ[Bit] Bit where
  toFun u := form p u a b c
  map_add' u v := QuarticFirstPolar.dot_left_add u v _
  map_smul' t u := by
    change dot (t • u) (tensor p a b c) = t * dot u (tensor p a b c)
    rw [QuarticFirstPolar.dot_swap (t • u),QuarticFirstPolar.dot_right_smul,
      QuarticFirstPolar.dot_swap (tensor p a b c)]

def secondForm (p : Coefficients k) (bound : HomogeneousBound p) (u b c : Cube k) : Cube k →ₗ[Bit] Bit :=
  (contraction u).comp (linearFirst p bound b c)

theorem form_swap_inputs (p : Coefficients k) (u a b c : Cube k) :
    form p u a b c = form p u b a c := by
  rw [form,form,tensor_comm_first]

theorem form_cycle_inputs (p : Coefficients k) (u a b c : Cube k) :
    form p u a b c = form p u c a b := by
  rw [form,form,tensor_comm_last p a b c,tensor_comm_first p a c b]

theorem linear_ext (f g : Cube k →ₗ[Bit] Bit) (same : ∀ i, f (e i) = g (e i)) : f = g := by
  apply (Pi.basisFun Bit (Fin k)).ext
  intro i
  have point : Pi.basisFun Bit (Fin k) i = e i := by
    funext j
    simp [Pi.basisFun_apply,e,indicator,Pi.single_apply,eq_comm]
  rw [point,same]

theorem form_swap (p : Coefficients k) (bound : HomogeneousBound p) (u a b c : Cube k) :
    form p u a b c = form p a u b c := by
  have points (i j : Fin k) : form p (e i) (e j) b c = form p (e j) (e i) b c := by
    let left := secondForm p bound (e i) (e j) c
    let right := secondForm p bound (e j) (e i) c
    have same : left = right := by
      apply linear_ext
      intro l
      change form p (e i) (e l) (e j) c = form p (e j) (e l) (e i) c
      rw [form_cycle_inputs p (e i),form_cycle_inputs p (e j)]
      change secondForm p bound (e i) (e l) (e j) c = secondForm p bound (e j) (e l) (e i) c
      have sameLast : secondForm p bound (e i) (e l) (e j) = secondForm p bound (e j) (e l) (e i) := by
        apply linear_ext
        intro q
        change form p (e i) (e q) (e l) (e j) = form p (e j) (e q) (e l) (e i)
        rw [basis_entry,basis_entry]
        have sets : ({i,j,l,q} : Finset (Fin k)) = {j,i,l,q} := by ext; simp [or_left_comm]
        rw [sets]
        congr 1
        apply propext
        constructor <;> intro h <;> aesop
      rw [sameLast]
    have equal := DFunLike.congr_fun same b
    exact (form_swap_inputs p _ _ _ _).trans (equal.trans (form_swap_inputs p _ _ _ _).symm)
  have extend_first (j : Fin k) : firstForm p (e j) b c = secondForm p bound (e j) b c := by
    apply linear_ext
    exact fun i => points i j
  have extend_second : secondForm p bound u b c = firstForm p u b c := by
    apply linear_ext
    intro j
    exact DFunLike.congr_fun (extend_first j) u
  exact DFunLike.congr_fun extend_second a

theorem form_repeated (p : Coefficients k) (bound : HomogeneousBound p) (a b c : Cube k) :
    form p a a b c = 0 := by
  let q : Cube k →ₗ[Bit] Bit := {
    toFun := fun x => form p x x b c
    map_add' x y := by
      change firstForm p (x+y) b c (x+y) = _
      rw [map_add]
      change secondForm p bound x b c (x+y) + secondForm p bound y b c (x+y) = _
      rw [map_add,map_add]
      change form p x x b c + form p x y b c + (form p y x b c + form p y y b c) = _
      rw [form_swap p bound y x]
      calc
        _ = form p x x b c + form p y y b c + (form p x y b c + form p x y b c) := by abel
        _ = _ := by rw [QuarticCayley.double,add_zero]
    map_smul' t x := by
      have bit : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
      change form p (t•x) (t•x) b c = t • form p x x b c
      rcases bit t with rfl | rfl
      · simp [form,CubicGauge.dot]
      · simp }
  have basis_zero (i : Fin k) : q (e i) = 0 := by
    let e₀ := e i
    have at_second (j : Fin k) : secondForm p bound e₀ e₀ (e j) = 0 := by
      apply linear_ext
      intro l
      change form p e₀ (e l) e₀ (e j) = 0
      rw [form_swap_inputs]
      simp [e₀,basis_entry]
    have outer : secondForm p bound e₀ c e₀ = 0 := by
      apply linear_ext
      intro j
      change form p e₀ (e j) c e₀ = 0
      rw [form_cycle_inputs]
      have h := DFunLike.congr_fun (at_second j) c
      exact (form_cycle_inputs p _ _ _ _).trans h
    change form p e₀ e₀ b c = 0
    rw [form_cycle_inputs,form_cycle_inputs]
    exact DFunLike.congr_fun outer b
  have zero : q = 0 := linear_ext q 0 basis_zero
  exact DFunLike.congr_fun zero a

end RSGPaper.QuarticDataTensor

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

noncomputable section

namespace RSGPaper.QuarticPairSlices

open QuarticField

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F] [Finite F]

local notation "K" => ZMod 2
local notation "Tr" => Algebra.trace (ZMod 2) F

def first (u v a : F) : F × F := (a * v, a * u)

def second (u v b : F) : F × F := (b, b ^ 2 * u ^ 2 / v)

def form (u v : F) : F × F →ₗ[K] K :=
  ((Algebra.traceForm K F) u).comp (LinearMap.fst K F F) +
    ((Algebra.traceForm K F) v).comp (LinearMap.snd K F F)

theorem form_read (u v x y : F) : form u v (x,y) = Tr (u*x + v*y) := by
  simp only [form, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    Algebra.traceForm_apply, map_add]

theorem form_surjective (f : F × F →ₗ[K] K) : ∃ u v : F, form u v = f := by
  let tracePair := (Algebra.traceForm K F).toDual (traceForm_nondegenerate K F)
  obtain ⟨u,hU⟩ := tracePair.surjective (f.comp (LinearMap.inl K F F))
  obtain ⟨v,hV⟩ := tracePair.surjective (f.comp (LinearMap.inr K F F))
  refine ⟨u,v,?_⟩
  apply DFunLike.ext
  rintro ⟨x,y⟩
  have readU : Tr (u*x) = f (x,0) := DFunLike.congr_fun hU x
  have readV : Tr (v*y) = f (0,y) := DFunLike.congr_fun hV y
  rw [form_read, map_add, readU, readV, ← map_add]
  simp

theorem trace_pair_zero (z : F) (h : ∀ a, Tr (z*a) = 0) : z = 0 := by
  apply (traceForm_nondegenerate K F).1
  exact h

theorem trace_square_cancel (z : F) (h : ∀ a, Tr (z*a^2) = 0) : z = 0 := by
  apply trace_pair_zero z
  intro b
  obtain ⟨a,rfl⟩ := (frobenius_square (F := F)).surjective b
  exact h a

theorem first_vanishes (u v : F) (a : F) : form u v (first u v a) = 0 := by
  rw [first, form_read]
  have regroup : u * (a * v) + v * (a * u) = (a*u*v) + (a*u*v) := by ring
  rw [regroup, CharTwo.add_self_eq_zero, map_zero]

theorem second_vanishes (u v : F) (hv : v ≠ 0) (b : F) : form u v (second u v b) = 0 := by
  rw [second, form_read, map_add]
  have regroup : v * (b^2*u^2/v) = (u*b)^2 := by field_simp
  rw [regroup, trace_square, CharTwo.add_self_eq_zero]

theorem annihilators {u v α β : F} (hu : u ≠ 0) (hv : v ≠ 0)
    (left : ∀ a, form α β (first u v a) = 0)
    (right : ∀ b, form α β (second u v b) = 0) :
    (α = 0 ∧ β = 0) ∨ (α = u ∧ β = v) := by
  let s := α/u
  have alpha : α = s*u := by rw [div_mul_cancel₀ α hu]
  have cancellation : α*v + β*u = 0 := by
    apply trace_pair_zero
    intro a
    have h := left a
    rw [first, form_read] at h
    convert h using 1 <;> ring
  have beta : β = s*v := by
    apply mul_right_cancel₀ hu
    have h : β*u = α*v := by
      have h' := eq_neg_of_add_eq_zero_right cancellation
      simpa only [CharTwo.neg_eq] using h'
    rw [h,alpha]
    ring
  have equation : α^2 + β*u^2/v = 0 := by
    apply trace_square_cancel
    intro a
    have h := right a
    rw [second, form_read, map_add, ← trace_square (α*a)] at h
    have group : (α^2 + β*u^2/v)*a^2 =
        (α*a)^2 + β*(a^2*u^2/v) := by field_simp
    rwa [group, map_add]
  have eqs : s^2 + s = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    rw [zero_mul]
    calc
      _ = α^2 + β*u^2/v := by rw [alpha,beta]; field_simp
      _ = 0 := equation
  have cases : s = 0 ∨ s = 1 := by
    have factor : s * (s+1) = 0 := by rw [mul_add,mul_one,← pow_two,eqs]
    rcases mul_eq_zero.mp factor with zero | one
    · exact Or.inl zero
    · exact Or.inr (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left one)
  rcases cases with s0 | s1
  · exact Or.inl ⟨by rw [alpha,s0,zero_mul], by rw [beta,s0,zero_mul]⟩
  · exact Or.inr ⟨by rw [alpha,s1,one_mul], by rw [beta,s1,one_mul]⟩

theorem pair_span {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    Submodule.span K (Set.range (first u v) ∪ Set.range (second u v)) = (form u v).ker := by
  let S : Submodule K (F × F) := Submodule.span K (Set.range (first u v) ∪ Set.range (second u v))
  change S = _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ (⟨a,rfl⟩ | ⟨b,rfl⟩)
    · exact first_vanishes _ _ _
    · exact second_vanishes _ _ hv _
  · intro x inHyperplane
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S x).mp
    intro f hf
    obtain ⟨α,β,rfl⟩ := form_surjective f
    have annihilates := (Submodule.mem_dualAnnihilator (W := S) (form α β)).mp hf
    have left (a : F) : form α β (first u v a) = 0 := by
      exact annihilates _ (Submodule.subset_span (Or.inl ⟨a,rfl⟩))
    have right (b : F) : form α β (second u v b) = 0 := by
      exact annihilates _ (Submodule.subset_span (Or.inr ⟨b,rfl⟩))
    rcases annihilators hu hv left right with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases x with ⟨x,y⟩
      simp [form_read]
    · exact inHyperplane

end RSGPaper.QuarticPairSlices

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticCoreSpan

open QuarticPairSlices

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [CharP F 2]
  [Algebra (ZMod 2) F] [Finite F]

local notation "K" => ZMod 2
local notation "Tr" => Algebra.trace (ZMod 2) F

def insertPair (i j : I) (z : F × F) : I → F := Pi.single i z.1 + Pi.single j z.2

def pairing (u : I → F) : (I → F) →ₗ[K] K :=
  ∑ i, ((Algebra.traceForm K F) (u i)).comp (LinearMap.proj i)

theorem pairing_read (u x : I → F) : pairing u x = ∑ i, Tr (u i * x i) := by
  simp only [pairing,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,Algebra.traceForm_apply]

theorem pairing_single (u : I → F) (i : I) (p : F) : pairing u (Pi.single i p) = Tr (u i*p) := by
  rw [pairing_read,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne,mul_zero,map_zero]
  · simp

theorem pairing_pair (u : I → F) (i j : I) (z : F × F) :
    pairing u (insertPair i j z) = form (u i) (u j) z := by
  rcases z with ⟨p,q⟩
  rw [insertPair,map_add,pairing_single,pairing_single,form_read,map_add]

def slices (u : I → F) : Set (I → F) :=
  {x | ∃ i j : I, i ≠ j ∧ ∃ a : F,
    x = insertPair i j (first (u i) (u j) a) ∨ x = insertPair i j (second (u i) (u j) a)}

theorem core_hyperplane [Nontrivial I] (u : I → F) (nonzero : ∀ i, u i ≠ 0) :
    Submodule.span K (slices u) = (pairing u).ker := by
  classical
  let S := Submodule.span K (slices u)
  change S = _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,j,ne,a,rfl | rfl⟩
    · exact (pairing_pair u i j _).trans (first_vanishes _ _ _)
    · exact (pairing_pair u i j _).trans (second_vanishes _ _ (nonzero j) _)
  · intro x zero
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S x).mp
    intro ℓ hℓ
    have annihilates := (Submodule.mem_dualAnnihilator (W := S) ℓ).mp hℓ
    let tracePair := (Algebra.traceForm K F).toDual (traceForm_nondegenerate K F)
    have has (i : I) : ∃ a : F, tracePair a = ℓ.comp (LinearMap.single K (fun _ : I => F) i) :=
      tracePair.surjective _
    choose α coefficients using has
    have reads (i : I) (y : F) : ℓ (Pi.single i y) = Tr (α i*y) :=
      (DFunLike.congr_fun (coefficients i) y).symm
    have pair (i j : I) (p : F × F) : ℓ (insertPair i j p) = form (α i) (α j) p := by
      rcases p with ⟨left,right⟩
      rw [insertPair,map_add,reads,reads,form_read,map_add]
    have relation (i j : I) (ne : i ≠ j) :
        (α i = 0 ∧ α j = 0) ∨ (α i = u i ∧ α j = u j) := by
      apply annihilators (nonzero i) (nonzero j)
      · intro a
        rw [← pair]
        exact annihilates _ (Submodule.subset_span ⟨i,j,ne,a,Or.inl rfl⟩)
      · intro a
        rw [← pair]
        exact annihilates _ (Submodule.subset_span ⟨i,j,ne,a,Or.inr rfl⟩)
    obtain ⟨i₀,j₀,ne⟩ := exists_pair_ne I
    rcases relation i₀ j₀ ne with ⟨isZero,_⟩ | ⟨original,_⟩
    · have allZero (i : I) : α i = 0 := by
        by_cases same : i = i₀
        · simpa only [same] using isZero
        · rcases relation i i₀ same with ⟨yes,_⟩ | ⟨_,bad⟩
          · exact yes
          · exact (nonzero i₀ (bad.symm.trans isZero)).elim
      have same : ℓ = 0 := by
        apply LinearMap.pi_ext
        intro i y
        rw [reads,allZero,zero_mul,map_zero,LinearMap.zero_apply]
      rw [same,LinearMap.zero_apply]
    · have allSame (i : I) : α i = u i := by
        by_cases same : i = i₀
        · simpa only [same] using original
        · rcases relation i i₀ same with ⟨_,bad⟩ | ⟨yes,_⟩
          · exact (nonzero i₀ (original.symm.trans bad)).elim
          · exact yes
      have same : ℓ = pairing u := by
        apply LinearMap.pi_ext
        intro i y
        rw [reads,allSame,pairing_single]
      rw [same]
      exact zero

end RSGPaper.QuarticCoreSpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

noncomputable section

namespace RSGPaper.QuarticTraceSlice

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F] [Finite F]

local notation "K" => ZMod 2
local notation "Tr" => Algebra.trace (ZMod 2) F

def traceSlice (selector : K) (fields : F × F) (x y : F) : K :=
  selector * Tr (fields.1*x*y + fields.2*x^2*y)

private theorem bit_cases (b : K) : b=0 ∨ b=1 := by revert b; decide

private theorem square_add (a b : F) : (a+b)^2 = a^2+b^2 := by
  calc
    _ = a^2+b^2+(a*b+a*b) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

def fieldInputs (s : K) (x y : F) : F × F →ₗ[K] K where
  toFun fields := traceSlice s fields x y
  map_add' p q := by
    rcases p with ⟨p₁,p₂⟩
    rcases q with ⟨q₁,q₂⟩
    have eq : (p₁+q₁)*x*y + (p₂+q₂)*x^2*y =
        (p₁*x*y+p₂*x^2*y)+(q₁*x*y+q₂*x^2*y) := by ring
    change s*Tr ((p₁+q₁)*x*y + (p₂+q₂)*x^2*y) =
      s*Tr (p₁*x*y+p₂*x^2*y) + s*Tr (q₁*x*y+q₂*x^2*y)
    rw [eq,map_add,mul_add]
  map_smul' a p := by
    rcases bit_cases a with rfl | rfl <;> simp [traceSlice]

def firstCore (s : K) (fields : F × F) (y : F) : F →ₗ[K] K where
  toFun x := traceSlice s fields x y
  map_add' x z := by
    have eq : fields.1*(x+z)*y+fields.2*(x+z)^2*y =
        (fields.1*x*y+fields.2*x^2*y)+(fields.1*z*y+fields.2*z^2*y) := by
      rw [square_add]
      ring
    unfold traceSlice
    rw [eq,map_add,mul_add]
  map_smul' a x := by
    rcases bit_cases a with rfl | rfl <;> simp [traceSlice]

def secondCore (s : K) (fields : F × F) (x : F) : F →ₗ[K] K where
  toFun y := traceSlice s fields x y
  map_add' y z := by
    have eq : fields.1*x*(y+z)+fields.2*x^2*(y+z) =
        (fields.1*x*y+fields.2*x^2*y)+(fields.1*x*z+fields.2*x^2*z) := by ring
    unfold traceSlice
    rw [eq,map_add,mul_add]
  map_smul' a y := by
    rcases bit_cases a with rfl | rfl <;> simp [traceSlice]

end RSGPaper.QuarticTraceSlice

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticSliceRead

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticFieldCoordinates
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticTraceSlice

variable {side : ℕ}

abbrev FieldAt (side : ℕ) := BinaryField (side+1)

def named (i : DataIndex side) : Data side := e (index side i)

theorem named_entry (p : Potential side) (i j l q : DataIndex side)
    (ij : i ≠ j) (il : i ≠ l) (iq : i ≠ q) (jl : j ≠ l) (jq : j ≠ q) (lq : l ≠ q) :
    form p (named i) (named j) (named l) (named q) =
      p (({i,q,l,j} : Finset (DataIndex side)).map (index side).toEmbedding) := by
  unfold named
  rw [basis_entry,if_pos ⟨
    fun eq => ij ((index side).injective eq),
    fun eq => il ((index side).injective eq),
    fun eq => iq ((index side).injective eq),
    fun eq => jl ((index side).injective eq),
    fun eq => jq ((index side).injective eq),
    fun eq => lq ((index side).injective eq)⟩]
  simp [Finset.map_insert]

def core (g : Group) : FieldAt side →ₗ[Bit] Data side :=
  (coreBasis side).constr Bit (fun i => named (.inl (g,i)))

def copy (p : Pair) (squared : Bool) : FieldAt side →ₗ[Bit] Data side :=
  (coreBasis side).constr Bit (fun i => named (auxiliary p squared i))

theorem core_basis (g : Group) (i : Fin (side+1)) :
    core g (coreBasis side i) = named (.inl (g,i)) := by
  simp [core]

theorem copy_basis (p : Pair) (squared : Bool) (i : Fin (side+1)) :
    copy p squared (coreBasis side i) = named (auxiliary p squared i) := by
  simp [copy]

private theorem four_coordinates (p : Potential side) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (term : SliceTerm side) :
    form p (named (auxiliary term.allocation term.squared term.aux)) (named (leftCore term))
      (named (rightCore term)) (named (selector term.allocation)) = traceValue term := by
  have left_ne : leftCore term ≠ rightCore term := by
    intro same
    exact (ne_of_lt (opposite term.allocation).property) (congrArg dataGroup same)
  rw [named_entry p _ _ _ _ (by intro h; cases h) (by intro h; cases h)
    (by intro h; cases h) left_ne (by intro h; cases h) (by intro h; cases h)]
  have sets : ({auxiliary term.allocation term.squared term.aux,selector term.allocation,
      rightCore term,leftCore term} : Finset (DataIndex side)) = sliceSupport term := by
    ext i
    simp [sliceSupport,or_left_comm,or_comm]
  rw [sets,entries _ (slice_card term),slice_read]

def copies (squared : Bool) : FieldAt side →ₗ[Bit] FieldAt side × FieldAt side :=
  if squared then LinearMap.inr _ _ _ else LinearMap.inl _ _ _

theorem copies_apply (squared : Bool) (z : FieldAt side) :
    copies squared z = if squared then (0,z) else (z,0) := by
  cases squared <;> rfl

theorem trace_basis (term : SliceTerm side) :
    traceSlice 1 (copies term.squared (coreBasis side term.aux)) (coreBasis side term.left)
      (coreBasis side term.right) = traceValue term := by
  unfold traceValue
  rw [copies_apply]
  cases term.squared <;> simp [traceSlice]

theorem slice_form (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (squared : Bool) (z x y : FieldAt side) :
    form p (copy allocation squared z) (core (opposite allocation).val.1 x)
      (core (opposite allocation).val.2 y) (named (selector allocation)) =
      traceSlice 1 (copies squared z) x y := by
  let A := copy (side := side) allocation squared
  let X := core (side := side) (opposite allocation).val.1
  let Y := core (side := side) (opposite allocation).val.2
  let s := named (selector (side := side) allocation)
  let b := coreBasis side
  have on_left (i j : Fin (side+1)) :
      (secondForm p degree (A (b i)) (X (b j)) s).comp Y =
        secondCore 1 (copies squared (b i)) (b j) := by
    apply b.ext
    intro l
    change form p (A (b i)) (Y (b l)) (X (b j)) s =
      traceSlice 1 (copies squared (b i)) (b j) (b l)
    rw [form_swap_inputs,show A (b i) = _ by exact copy_basis allocation squared i,
      show X (b j) = _ by exact core_basis _ j,show Y (b l) = _ by exact core_basis _ l]
    exact (four_coordinates p weight entries ⟨allocation,squared,i,j,l⟩).trans
      (trace_basis ⟨allocation,squared,i,j,l⟩).symm
  have on_core (i : Fin (side+1)) :
      (secondForm p degree (A (b i)) (Y y) s).comp X = firstCore 1 (copies squared (b i)) y := by
    apply b.ext
    intro j
    exact (form_swap_inputs p _ _ _ _).trans (DFunLike.congr_fun (on_left i j) y)
  have on_aux : (firstForm p (X x) (Y y) s).comp A = (fieldInputs 1 x y).comp (copies squared) := by
    apply b.ext
    intro i
    exact DFunLike.congr_fun (on_core i) x
  exact DFunLike.congr_fun on_aux z

end RSGPaper.QuarticSliceRead

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.QuarticSliceIsolation

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead

variable {side : ℕ}

theorem has_selector (t : SliceTerm side) (p : Pair) :
    selector p ∈ sliceSupport t ↔ p = t.allocation := by
  simp [sliceSupport,selector,auxiliary,leftCore,rightCore]

theorem has_core (t : SliceTerm side) (g : Group) (i : Fin (side+1)) :
    (Sum.inl (g,i) : DataIndex side) ∈ sliceSupport t ↔
      (g = (opposite t.allocation).val.1 ∧ i = t.left) ∨
      (g = (opposite t.allocation).val.2 ∧ i = t.right) := by
  simp [sliceSupport,selector,auxiliary,leftCore,rightCore]

theorem named_aux_entry_zero (p : Potential side) (weight : Slot side → Bit) (entries : QuarticEntries p weight)
    (i j l : DataIndex side) (aux : Pair ⊕ (Pair × Bool × Fin (side+1)))
    (absent : ∀ t : SliceTerm side, sliceSupport t ≠ {i,.inr aux,l,j}) :
    form p (named i) (named j) (named l) (named (.inr aux)) = 0 := by
  classical
  by_cases distinct : i ≠ j ∧ i ≠ l ∧ i ≠ .inr aux ∧ j ≠ l ∧ j ≠ .inr aux ∧ l ≠ .inr aux
  · obtain ⟨ij,il,ip,jl,jp,lp⟩ := distinct
    let S : Finset (DataIndex side) := {i,.inr aux,l,j}
    have card : S.card = 4 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem (by simp [ij,il,ip]),
        Finset.card_insert_of_notMem (by simp [Ne.symm lp,Ne.symm jp]),
        Finset.card_insert_of_notMem (by simp [Ne.symm jl]),Finset.card_singleton]
    have not_real : ∀ slot : Slot side, realSupport slot ≠ S := by
      intro slot equal
      have in_set : (.inr aux : DataIndex side) ∈ realSupport slot := by rw [equal]; simp [S]
      obtain ⟨g,_,equal⟩ := Finset.mem_image.mp in_set
      cases equal
    have not_cubic : S ≠ polarityTags side := by
      intro eq
      have h := congrArg Finset.card eq
      rw [card,polarity_card] at h
      omega
    rw [named_entry p i j l (.inr aux) ij il ip jl jp lp,entries S card,
      channelCoefficients,fixedCubic,if_neg not_cubic,fixed_vanishes absent,real_vanishes weight not_real]
    simp
  · have not_distinct : ¬ (index side i ≠ index side j ∧ index side i ≠ index side l ∧
        index side i ≠ index side (.inr aux) ∧ index side j ≠ index side l ∧
        index side j ≠ index side (.inr aux) ∧ index side l ≠ index side (.inr aux)) := by
      rintro ⟨ij,il,ip,jl,jp,lp⟩
      exact distinct ⟨fun e => ij (congrArg (index side) e),fun e => il (congrArg (index side) e),
        fun e => ip (congrArg (index side) e),fun e => jl (congrArg (index side) e),
        fun e => jp (congrArg (index side) e),fun e => lp (congrArg (index side) e)⟩
    unfold named
    rw [basis_entry,if_neg not_distinct]

theorem named_entry_zero (p : Potential side) (weight : Slot side → Bit) (entries : QuarticEntries p weight)
    (i j l : DataIndex side) (allocation : Pair)
    (absent : ∀ t : SliceTerm side, sliceSupport t ≠ {i,selector allocation,l,j}) :
    form p (named i) (named j) (named l) (named (selector allocation)) = 0 :=
  named_aux_entry_zero p weight entries i j l (.inl allocation) absent

theorem slice_entry_zero_outside_pair (p : Potential side) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (i : DataIndex side) (allocation : Pair) (squared : Bool)
    (a x : Fin (side+1)) (g : Group) (h :
      ¬ ((g = (opposite allocation).val.1 ∧ ∃ y : Fin (side+1), i = .inl ((opposite allocation).val.2,y)) ∨
         (g = (opposite allocation).val.2 ∧ ∃ y : Fin (side+1), i = .inl ((opposite allocation).val.1,y)))) :
    form p (named i) (named (.inl (g,x))) (named (auxiliary allocation squared a)) (named (selector allocation)) = 0 := by
  apply named_entry_zero p weight entries
  intro t equal
  have allocated : t.allocation = allocation := by
    have seen := show selector allocation ∈ sliceSupport t from by rw [equal]; simp
    exact ((has_selector t allocation).mp seen).symm
  have core_mem : (Sum.inl (g,x) : DataIndex side) ∈ sliceSupport t := by rw [equal]; simp
  have options := (has_core t g x).mp core_mem
  rw [allocated] at options
  rcases options with ⟨left,indexEq⟩ | ⟨right,indexEq⟩
  · apply h
    refine Or.inl ⟨left,t.right,?_⟩
    have opposite_mem : rightCore t ∈ ({i,selector allocation,auxiliary allocation squared a,.inl (g,x)} :
        Finset (DataIndex side)) := equal ▸ (by simp [sliceSupport])
    have unlike : (opposite allocation).val.2 ≠ g := by
      rw [left]
      exact (ne_of_lt (opposite allocation).property).symm
    have seen : (.inl ((opposite allocation).val.2,t.right) : DataIndex side) = i := by
      simpa [rightCore,allocated,selector,auxiliary,unlike] using opposite_mem
    exact seen.symm
  · apply h
    refine Or.inr ⟨right,t.left,?_⟩
    have opposite_mem : leftCore t ∈ ({i,selector allocation,auxiliary allocation squared a,.inl (g,x)} :
        Finset (DataIndex side)) := equal ▸ (by simp [sliceSupport])
    have unlike : (opposite allocation).val.1 ≠ g := by
      rw [right]
      exact ne_of_lt (opposite allocation).property
    have seen : (.inl ((opposite allocation).val.1,t.left) : DataIndex side) = i := by
      simpa [leftCore,allocated,selector,auxiliary,unlike] using opposite_mem
    exact seen.symm

theorem cross_core_zero (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (i : DataIndex side) (allocation : Pair) (squared : Bool)
    (g : Group) (x z : FieldAt side) (h :
      ¬ ((g = (opposite allocation).val.1 ∧ ∃ y : Fin (side+1), i = .inl ((opposite allocation).val.2,y)) ∨
         (g = (opposite allocation).val.2 ∧ ∃ y : Fin (side+1), i = .inl ((opposite allocation).val.1,y)))) :
    form p (named i) (core g x) (copy allocation squared z) (named (selector allocation)) = 0 := by
  let s := named (selector (side := side) allocation)
  let C := core (side := side) g
  let A := copy (side := side) allocation squared
  let B := coreBasis side
  have inner (j : Fin (side+1)) : (secondForm p degree (named i) (C (B j)) s).comp A = 0 := by
    apply B.ext
    intro k
    change form p (named i) (A (B k)) (C (B j)) s = 0
    rw [form_swap_inputs p,show C (B j) = _ by exact core_basis g j,show A (B k) = _ by exact copy_basis allocation squared k]
    exact slice_entry_zero_outside_pair p weight entries i allocation squared k j g h
  have outer : (secondForm p degree (named i) (A z) s).comp C = 0 := by
    apply B.ext
    intro j
    have eq := DFunLike.congr_fun (inner j) z
    exact (form_swap_inputs p _ _ _ _).trans eq
  exact DFunLike.congr_fun outer x

end RSGPaper.QuarticSliceIsolation

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCoreCoordinates

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead

variable {side : ℕ}

def coreRead (g : Group) (i : DataIndex side) : FieldAt side →ₗ[Bit] Bit :=
  match i with
  | .inl (h,j) => if h = g then (coreBasis side).dualBasis j else 0
  | .inr _ => 0

theorem read_named (i j : DataIndex side) : named i (index side j) = if i = j then 1 else 0 := by
  unfold named
  simp [indicator,eq_comm]

theorem read_core (g : Group) (i : DataIndex side) (x : FieldAt side) :
    core g x (index side i) = coreRead g i x := by
  let B := coreBasis side
  have same : (LinearMap.proj (index side i)).comp (core g) = coreRead g i := by
    apply B.ext
    intro q
    change core g (B q) (index side i) = coreRead g i (B q)
    rw [core_basis,read_named]
    rcases i with ⟨h,j⟩ | aux
    · by_cases same : h = g
      · subst h
        simp [coreRead,B,Finsupp.single_apply]
      · simp [coreRead,Ne.symm same,same]
    · simp [coreRead]
  exact DFunLike.congr_fun same x

def dualField (side : ℕ) : FieldAt side ≃ₗ[Bit] FieldAt side :=
  ((Algebra.traceForm Bit (FieldAt side)).toDual
    (traceForm_nondegenerate Bit (FieldAt side))).trans
    ((dualCoordinates (side+1) (Nat.succ_ne_zero side)).symm.trans
      (coordinates (side+1) (Nat.succ_ne_zero side)))

def dualCore (g : Group) : FieldAt side →ₗ[Bit] Data side :=
  (core g).comp (dualField side).toLinearMap

theorem dual_repr (x : FieldAt side) (i : Fin (side+1)) :
    (coreBasis side).dualBasis i (dualField side x) =
      Algebra.trace Bit (FieldAt side) (x * coreBasis side i) := by
  let B := coreBasis side
  let f := (Algebra.traceForm Bit (FieldAt side)).toDual (traceForm_nondegenerate Bit (FieldAt side)) x
  let v := (dualCoordinates (side+1) (Nat.succ_ne_zero side)).symm f
  have rhs : f (B i) = Algebra.trace Bit (FieldAt side) (x * B i) := rfl
  have read_repr := congrFun (B.equivFun.apply_symm_apply v) i
  change B.dualBasis i (B.equivFun.symm v) = _
  rw [Module.Basis.dualBasis_apply,show B.repr (B.equivFun.symm v) i = v i from read_repr]
  change (B.dualBasis.repr f) i = _
  exact (Module.Basis.dualBasis_repr B f i).trans rhs

theorem dual_read (g h : Group) (x : FieldAt side) (i : Fin (side+1)) :
    dualCore g x (index side (.inl (h,i))) =
      if h = g then Algebra.trace Bit (FieldAt side) (x*coreBasis side i) else 0 := by
  change core g (dualField side x) (index side (.inl (h,i))) = _
  rw [read_core,coreRead]
  split
  · exact dual_repr x i
  · rfl

theorem dual_off_core (g : Group) (x : FieldAt side)
    (i : Pair ⊕ (Pair × Bool × Fin (side+1))) :
    dualCore g x (index side (.inr i)) = 0 := by
  change core g (dualField side x) (index side (.inr i)) = _
  rw [read_core]
  rfl

def coreVectors (v : Group → FieldAt side) : Data side := ∑ g, core g (v g)
def dualVectors (v : Group → FieldAt side) : Data side := ∑ g, dualCore g (v g)

theorem dual_vectors_read (v : Group → FieldAt side) (h : Group) (i : Fin (side+1)) :
    dualVectors v (index side (.inl (h,i))) = Algebra.trace Bit (FieldAt side) (v h * coreBasis side i) := by
  rw [dualVectors,Finset.sum_apply,Finset.sum_eq_single h]
  · simp [dual_read]
  · intro j _ distinct
    simp [dual_read,Ne.symm distinct]
  · simp

theorem core_vectors_read (v : Group → FieldAt side) (h : Group) (i : Fin (side+1)) :
    coreVectors v (index side (.inl (h,i))) = (coreBasis side).dualBasis i (v h) := by
  rw [coreVectors,Finset.sum_apply,Finset.sum_eq_single h]
  · simp [read_core,coreRead]
  · intro j _ distinct
    simp [read_core,coreRead,Ne.symm distinct]
  · simp

end RSGPaper.QuarticCoreCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1950000

noncomputable section

namespace RSGPaper.QuarticSlicePairTensor

open BooleanMonomials
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead
open QuarticSliceIsolation
open QuarticCoreCoordinates

variable {side : ℕ}

def traceRoot (x : FieldAt side) : FieldAt side :=
  (Equiv.ofBijective (fun a : FieldAt side => a^2) QuarticField.frobenius_square).symm x

theorem traceRoot_pow (x : FieldAt side) : (traceRoot x)^2 = x :=
  (Equiv.ofBijective (fun a : FieldAt side => a^2) QuarticField.frobenius_square).apply_symm_apply x

def leftValue (squared : Bool) (z y : FieldAt side) : FieldAt side :=
  if squared then traceRoot (z*y) else z*y

def rightValue (squared : Bool) (z x : FieldAt side) : FieldAt side :=
  if squared then z*x^2 else z*x

theorem contraction_left (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (squared : Bool)
    (i : Fin (side+1)) (z y : FieldAt side) :
    form p (named (.inl ((opposite allocation).val.1,i))) (core (opposite allocation).val.2 y)
      (copy allocation squared z) (named (selector allocation)) =
      Algebra.trace Bit (FieldAt side) (leftValue squared z y * coreBasis side i) := by
  rw [form_swap_inputs p,form_swap p degree,← core_basis]
  rw [slice_form p degree weight entries,QuarticSliceRead.copies_apply]
  cases squared
  · simp [QuarticTraceSlice.traceSlice,leftValue]
    congr 1
    ring
  · simp [QuarticTraceSlice.traceSlice,leftValue]
    calc
      _ = Algebra.trace Bit (FieldAt side) (((traceRoot (z*y))*coreBasis side i)^2) := by
        congr 1
        rw [mul_pow,traceRoot_pow]
        ring
      _ = _ := QuarticField.trace_square _

theorem contraction_right (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (squared : Bool)
    (i : Fin (side+1)) (z x : FieldAt side) :
    form p (named (.inl ((opposite allocation).val.2,i))) (core (opposite allocation).val.1 x)
      (copy allocation squared z) (named (selector allocation)) =
      Algebra.trace Bit (FieldAt side) (rightValue squared z x * coreBasis side i) := by
  rw [form_swap_inputs p,form_swap p degree,form_swap_inputs p,← core_basis]
  rw [slice_form p degree weight entries,QuarticSliceRead.copies_apply]
  cases squared <;> simp [QuarticTraceSlice.traceSlice,rightValue]

theorem from_core (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (allocation : Pair) (squared : Bool)
    (u : Group → FieldAt side) (z : FieldAt side) :
    tensor p (coreVectors u) (copy allocation squared z) (named (selector allocation)) =
      dualCore (opposite allocation).val.1 (leftValue squared z (u (opposite allocation).val.2)) +
      dualCore (opposite allocation).val.2 (rightValue squared z (u (opposite allocation).val.1)) := by
  classical
  let l := (opposite allocation).val.1
  let r := (opposite allocation).val.2
  have lr : l ≠ r := ne_of_lt (opposite allocation).property
  let A := copy (side := side) allocation squared z
  let s := named (selector (side := side) allocation)
  have coordinate (i : DataIndex side) :
      tensor p (coreVectors u) A s (index side i) = ∑ g, form p (named i) (core g (u g)) A s := by
    change (linearFirst p degree A s (coreVectors u)) (index side i) = _
    rw [coreVectors,map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro g _
    change tensor p (core g (u g)) A s (index side i) =
      CubicGauge.dot (CubicGauge.e (index side i)) (tensor p (core g (u g)) A s)
    exact (dot_basis _ _).symm
  ext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  change tensor p (coreVectors u) A s (index side i) =
      (dualCore l (leftValue squared z (u r))) (index side i) +
      (dualCore r (rightValue squared z (u l))) (index side i)
  rw [coordinate]
  rcases i with ⟨g,k⟩ | i
  · by_cases at_left : g = l
    · subst g
      rw [Finset.sum_eq_single r]
      · simpa [dual_read,lr] using contraction_left p degree weight entries allocation squared k z (u r)
      · intro g _ distinct
        apply cross_core_zero p degree weight entries
        rintro (⟨_,idx,eq⟩ | ⟨at_right,_⟩)
        · exact lr (Prod.mk.inj (Sum.inl.inj eq)).1
        · exact distinct at_right
      · simp
    · by_cases at_right : g = r
      · subst g
        rw [Finset.sum_eq_single l]
        · simpa [dual_read,lr,Ne.symm lr] using contraction_right p degree weight entries allocation squared k z (u l)
        · intro g _ distinct
          apply cross_core_zero p degree weight entries
          rintro (⟨at_left,_⟩ | ⟨_,idx,eq⟩)
          · exact distinct at_left
          · exact lr (Prod.mk.inj (Sum.inl.inj eq)).1.symm
        · simp
      · rw [dual_read,dual_read,if_neg at_left,if_neg at_right,add_zero]
        apply Finset.sum_eq_zero
        intro g' _
        apply cross_core_zero p degree weight entries
        rintro (⟨_,idx,eq⟩ | ⟨_,idx,eq⟩)
        · exact at_right (Prod.mk.inj (Sum.inl.inj eq)).1
        · exact at_left (Prod.mk.inj (Sum.inl.inj eq)).1
  · rw [dual_off_core,dual_off_core,add_zero]
    apply Finset.sum_eq_zero
    intro g _
    apply cross_core_zero p degree weight entries
    rintro (⟨_,idx,eq⟩ | ⟨_,idx,eq⟩) <;> cases eq

end RSGPaper.QuarticSlicePairTensor

end

section

set_option autoImplicit false
set_option maxHeartbeats 700000

noncomputable section

namespace RSGPaper.QuarticCoreHyperplane

open BooleanMonomials
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead
open QuarticCoreCoordinates
open QuarticSlicePairTensor

variable {side : ℕ}

def dualMap : (Group → FieldAt side) →ₗ[Bit] Data side :=
  ∑ g, (dualCore g).comp (LinearMap.proj g)

theorem dualMap_read (v : Group → FieldAt side) : dualMap v = dualVectors v := by
  simp [dualMap,dualVectors,LinearMap.sum_apply]

theorem dualMap_single (g : Group) (x : FieldAt side) : dualMap (Pi.single g x) = dualCore g x := by
  rw [dualMap_read,dualVectors,Finset.sum_eq_single g]
  · rw [Pi.single_eq_same]
  · intro h _ distinct
    rw [Pi.single_eq_of_ne distinct,map_zero]
  · simp

theorem dualMap_pair (i j : Group) (z : FieldAt side × FieldAt side) :
    dualMap (QuarticCoreSpan.insertPair i j z) = dualCore i z.1 + dualCore j z.2 := by
  rw [QuarticCoreSpan.insertPair,map_add,dualMap_single,dualMap_single]

theorem first_in (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (u : Group → FieldAt side)
    (g : Pair) (z : FieldAt side) :
    dualMap (QuarticCoreSpan.insertPair g.val.1 g.val.2
      (QuarticPairSlices.first (u g.val.1) (u g.val.2) z)) ∈ contracted p (coreVectors u) := by
  apply Submodule.subset_span
  refine ⟨copy (opposite g) false z,named (selector (opposite g)),?_⟩
  have h := from_core p degree weight entries (opposite g) false u z
  rw [opposite_involutive g] at h
  rw [dualMap_pair]
  exact h.symm

theorem second_in (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (u : Group → FieldAt side) (g : Pair)
    (nonzero : u g.val.2 ≠ 0) (z : FieldAt side) :
    dualMap (QuarticCoreSpan.insertPair g.val.1 g.val.2
      (QuarticPairSlices.second (u g.val.1) (u g.val.2) z)) ∈ contracted p (coreVectors u) := by
  apply Submodule.subset_span
  let f := z^2 / u g.val.2
  refine ⟨copy (opposite g) true f,named (selector (opposite g)),?_⟩
  have h := from_core p degree weight entries (opposite g) true u f
  rw [opposite_involutive g] at h
  rw [h,dualMap_pair]
  have combine : f * u g.val.2 = z^2 := div_mul_cancel₀ _ nonzero
  have root : traceRoot (z^2) = z := by
    apply (QuarticField.frobenius_square (F := FieldAt side)).injective
    exact traceRoot_pow (z^2)
  have right : f * (u g.val.1)^2 = z^2 * (u g.val.1)^2 / u g.val.2 := by
    exact div_mul_eq_mul_div _ _ _
  change dualCore g.val.1 z + dualCore g.val.2 (z^2 * (u g.val.1)^2 / u g.val.2) =
    dualCore g.val.1 (traceRoot (f * u g.val.2)) + dualCore g.val.2 (f * (u g.val.1)^2)
  rw [combine,root,right]

def liftPair (i j : Group) : FieldAt side × FieldAt side →ₗ[Bit] Data side :=
  (dualCore i).comp (LinearMap.fst _ _ _) + (dualCore j).comp (LinearMap.snd _ _ _)

theorem liftPair_read (i j : Group) (z : FieldAt side × FieldAt side) :
    liftPair i j z = dualMap (QuarticCoreSpan.insertPair i j z) := (dualMap_pair i j z).symm

theorem ordered (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (u : Group → FieldAt side) (nonzero : ∀ g, u g ≠ 0)
    (g : Pair) (z : FieldAt side × FieldAt side)
    (ann : QuarticPairSlices.form (u g.val.1) (u g.val.2) z = 0) :
    dualMap (QuarticCoreSpan.insertPair g.val.1 g.val.2 z) ∈ contracted p (coreVectors u) := by
  let C := contracted p (coreVectors u)
  have inside : z ∈ Submodule.span Bit (Set.range (QuarticPairSlices.first (u g.val.1) (u g.val.2)) ∪
      Set.range (QuarticPairSlices.second (u g.val.1) (u g.val.2))) := by
    rw [QuarticPairSlices.pair_span (nonzero _) (nonzero _)]
    exact ann
  have pulled : Submodule.span Bit (Set.range (QuarticPairSlices.first (u g.val.1) (u g.val.2)) ∪
      Set.range (QuarticPairSlices.second (u g.val.1) (u g.val.2))) ≤ C.comap (liftPair g.val.1 g.val.2) := by
    apply Submodule.span_le.mpr
    rintro _ (⟨f,rfl⟩ | ⟨f,rfl⟩)
    · change liftPair g.val.1 g.val.2 _ ∈ C
      rw [liftPair_read]
      exact first_in p degree weight entries u g f
    · change liftPair g.val.1 g.val.2 _ ∈ C
      rw [liftPair_read]
      exact second_in p degree weight entries u g (nonzero _) f
  have target : liftPair g.val.1 g.val.2 z ∈ C := pulled inside
  rwa [liftPair_read] at target

theorem pair (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (u : Group → FieldAt side) (nonzero : ∀ g, u g ≠ 0)
    (i j : Group) (distinct : i ≠ j) (z : FieldAt side × FieldAt side)
    (ann : QuarticPairSlices.form (u i) (u j) z = 0) :
    dualMap (QuarticCoreSpan.insertPair i j z) ∈ contracted p (coreVectors u) := by
  rcases lt_or_gt_of_ne distinct with ij | ji
  · exact ordered p degree weight entries u nonzero ⟨(i,j),ij⟩ z ann
  · rcases z with ⟨x,y⟩
    have opposite : QuarticPairSlices.form (u j) (u i) (y,x) = 0 := by
      rw [QuarticPairSlices.form_read] at ann ⊢
      exact (congrArg (Algebra.trace Bit (FieldAt side)) (add_comm (u j*y) (u i*x))).trans ann
    have switched := ordered p degree weight entries u nonzero ⟨(j,i),ji⟩ (y,x) opposite
    have same : QuarticCoreSpan.insertPair j i (y,x) = QuarticCoreSpan.insertPair i j (x,y) := by
      unfold QuarticCoreSpan.insertPair
      exact add_comm (Pi.single j y : Group → FieldAt side) (Pi.single i x : Group → FieldAt side)
    exact same ▸ switched

theorem contains_core_hyperplane (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (u : Group → FieldAt side) (nonzero : ∀ g, u g ≠ 0)
    (z : Group → FieldAt side) (vanishes : QuarticCoreSpan.pairing u z = 0) :
    dualMap z ∈ contracted p (coreVectors u) := by
  have z_span : z ∈ Submodule.span Bit (QuarticCoreSpan.slices u) := by
    rw [QuarticCoreSpan.core_hyperplane u nonzero]
    exact vanishes
  have image : Submodule.span Bit (QuarticCoreSpan.slices u) ≤ (contracted p (coreVectors u)).comap dualMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,distinct,f,rfl | rfl⟩
    · exact pair p degree weight entries u nonzero i j distinct _ (QuarticPairSlices.first_vanishes _ _ _)
    · exact pair p degree weight entries u nonzero i j distinct _ (QuarticPairSlices.second_vanishes _ _ (nonzero _) _)
  exact image z_span

end RSGPaper.QuarticCoreHyperplane

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticMask

open BooleanMonomials
open CubicGauge
open QuarticFirstPolar

variable {k : ℕ}

theorem project_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    project keep x i = if keep i then x i else 0 := by
  cases h : keep i <;> simp [project,h]

end RSGPaper.QuarticMask

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticCoreProjection

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceRead
open QuarticCoreCoordinates
open QuarticSliceCoefficients

variable {side : ℕ}

theorem corePart_read (x : Data side) (i : DataIndex side) :
    corePart side x (index side i) = if hasCore i then x (index side i) else 0 := by
  rw [corePart,QuarticMask.project_read,(index side).symm_apply_apply]

theorem core_split (x : Data side) : corePart side x + auxPart side x = x := by
  change corePart side x+(x+corePart side x) = x
  rw [add_comm x (corePart side x), QuarticCayley.cancel_twice]

theorem core_vectors_off (v : Group → FieldAt side)
    (i : Pair ⊕ (Pair × Bool × Fin (side+1))) : coreVectors v (index side (.inr i)) = 0 := by
  rw [coreVectors,Finset.sum_apply]
  exact Finset.sum_eq_zero fun g _ => (read_core g (.inr i) (v g)).trans rfl

def values (x : Data side) (g : Group) : FieldAt side :=
  coordinates (side+1) (Nat.succ_ne_zero side) (fun i => x (index side (.inl (g,i))))

theorem values_read (x : Data side) (g : Group) (i : Fin (side+1)) :
    (coreBasis side).dualBasis i (values x g) = x (index side (.inl (g,i))) := by
  rw [Module.Basis.dualBasis_apply]
  exact congrFun ((coreBasis side).equivFun.apply_symm_apply _) i

theorem corePart_values (x : Data side) : corePart side x = coreVectors (values x) := by
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  cases i with
  | inl i =>
    obtain ⟨g,q⟩ := i
    rw [core_vectors_read,values_read,corePart_read]
    rfl
  | inr i =>
    rw [core_vectors_off,corePart_read]
    rfl

theorem core_trace_values (x : Data side) :
    corePart side x = dualVectors (fun g => (dualField side).symm (values x g)) := by
  rw [corePart_values,dualVectors,coreVectors]
  apply Finset.sum_congr rfl
  intro g _
  change core g (values x g) = core g ((dualField side) ((dualField side).symm (values x g)))
  rw [LinearEquiv.apply_symm_apply]

theorem literal_core {side : ℕ} (slot : Slot side) (negative : Bool) :
    coreVectors (values (QuarticLiteralDirection.literal slot negative)) = QuarticLiteralDirection.literal slot negative := by
  rw [← corePart_values]
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  rw [corePart_read]
  cases i with
  | inl i => rfl
  | inr i =>
    have absent : (.inr i : DataIndex side) ∉ literalSupport slot negative := by
      intro has
      rcases Finset.mem_union.mp has with real | tag
      · obtain ⟨g,_,equal⟩ := Finset.mem_image.mp real
        cases equal
      · have inside : (.inr i : DataIndex side) ∈ polarityTags side := by
          cases negative <;> simp at tag
          exact tag
        obtain ⟨g,_,equal⟩ := Finset.mem_image.mp inside
        cases equal
    change 0 = indicator ((literalSupport slot negative).map (index side).toEmbedding) (index side (.inr i))
    have not_mapped : index side (.inr i) ∉ (literalSupport slot negative).map (index side).toEmbedding := by
      intro seen
      obtain ⟨h,member,equal⟩ := Finset.mem_map.mp seen
      exact absent ((index side).injective equal ▸ member)
    simp only [indicator,if_neg not_mapped]

theorem literal_nonzero (slot : Slot side) (negative : Bool) (g : Group) :
    values (QuarticLiteralDirection.literal slot negative) g ≠ 0 := by
  intro zero
  have at_coord := values_read (QuarticLiteralDirection.literal slot negative) g (slot g).castSucc
  rw [zero,map_zero] at at_coord
  have mem : index side (realCoord g (slot g)) ∈ (literalSupport slot negative).map (index side).toEmbedding :=
    Finset.mem_map.mpr ⟨_,real_support slot negative g,rfl⟩
  change 0 = indicator ((literalSupport slot negative).map (index side).toEmbedding) (index side (realCoord g (slot g))) at at_coord
  rw [indicator,if_pos mem] at at_coord
  exact (by decide : (0 : Bit) ≠ 1) at_coord

end RSGPaper.QuarticCoreProjection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

noncomputable section

namespace RSGPaper.QuarticContractedHyperplane

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticCoreProjection
open QuarticCoreCoordinates
open QuarticCoreHyperplane
open QuarticDataTensor

variable {side : ℕ}

theorem trace_pairing (u z : Group → FieldAt side) :
    dot (coreVectors u) (dualVectors z) = QuarticCoreSpan.pairing u z := by
  rw [QuarticCoreSpan.pairing_read,dot,Fintype.sum_equiv (index side).symm _
    (fun i => coreVectors u (index side i) * dualVectors z (index side i)) (fun i => by simp)]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have zero : ∑ i : Pair ⊕ (Pair × Bool × Fin (side+1)),
      coreVectors u (index side (.inr i)) * dualVectors z (index side (.inr i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [core_vectors_off,zero_mul]
  rw [zero,add_zero]
  apply Finset.sum_congr rfl
  intro g _
  let b := coreBasis side
  let ℓ := (Algebra.traceForm Bit (FieldAt side)) (z g)
  have evaluated := congrArg ℓ (b.sum_repr (u g))
  simp only [map_sum,map_smul,smul_eq_mul] at evaluated
  calc
    _ = ∑ i, b.repr (u g) i * ℓ (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [core_vectors_read,dual_vectors_read,Module.Basis.dualBasis_apply]
      rfl
    _ = ℓ (u g) := evaluated
    _ = _ := congrArg (Algebra.trace Bit (FieldAt side)) (mul_comm _ _)

theorem core_pairing (u : Group → FieldAt side) (x : Data side) :
    dot (coreVectors u) (corePart side x) = dot (coreVectors u) x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨j,rfl⟩ := (index side).surjective i
  cases j with
  | inl j => rw [corePart_read]; rfl
  | inr j => rw [core_vectors_off,zero_mul,zero_mul]

theorem alternation_of_contracted (p : Potential side) (degree : HomogeneousBound p) (u : Data side)
    (x : Data side) (member : x ∈ contracted p u) : dot u x = 0 := by
  have le : contracted p u ≤ (contraction u).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,c,rfl⟩
    exact form_repeated p degree u b c
  exact le member

theorem normalized_core (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (u : Group → FieldAt side) (nonzero : ∀ g, u g ≠ 0)
    (x : Data side) (vanish : dot (coreVectors u) x = 0) :
    corePart side x ∈ contracted p (coreVectors u) := by
  let z := fun g => (dualField side).symm (values x g)
  have eq : corePart side x = dualVectors z := core_trace_values x
  rw [eq,← dualMap_read]
  apply contains_core_hyperplane p degree weight entries u nonzero
  rw [← trace_pairing,← eq,core_pairing]
  exact vanish

theorem membership (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (u : Group → FieldAt side) (nonzero : ∀ g, u g ≠ 0)
    (x : Data side) :
    x ∈ contracted p (coreVectors u) ↔
      dot (coreVectors u) x = 0 ∧ auxPart side x ∈ contracted p (coreVectors u) := by
  constructor
  · intro h
    have vanish := alternation_of_contracted p degree _ x h
    exact ⟨vanish,Submodule.add_mem _ h (normalized_core p degree weight entries u nonzero x vanish)⟩
  · rintro ⟨vanish,aux⟩
    rw [← core_split x]
    exact Submodule.add_mem _ (normalized_core p degree weight entries u nonzero x vanish) aux

theorem literal_membership (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (slot : Slot side) (negative : Bool) (x : Data side) :
    let u := QuarticLiteralDirection.literal slot negative
    x ∈ contracted p u ↔ dot u x = 0 ∧ auxPart side x ∈ contracted p u := by
  let u := QuarticLiteralDirection.literal slot negative
  change x ∈ contracted p u ↔ dot u x = 0 ∧ auxPart side x ∈ contracted p u
  simpa only [u,literal_core slot negative] using
    membership p degree weight entries (values u) (literal_nonzero slot negative) x

end RSGPaper.QuarticContractedHyperplane

end

theorem solution :
∀ {side : ℕ} (p : RSGPaper.QuarticSliceRead.Potential side),
  RSGPaper.QuarticDataTensor.HomogeneousBound p →
    ∀ (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit),
      RSGPaper.QuarticSliceRead.QuarticEntries p weight →
        ∀ (slot : RSGPaper.QuarticChannelLayout.Slot side) (negative : Bool) (x : RSGPaper.QuarticSliceRead.Data side),
          have u := RSGPaper.QuarticLiteralDirection.literal slot negative;
          x ∈ RSGPaper.QuarticCoreHyperplane.contracted p u ↔
            RSGPaper.CubicGauge.dot u x = 0 ∧
              (RSGPaper.QuarticCoreProjection.auxPart side) x ∈ RSGPaper.QuarticCoreHyperplane.contracted p u := RSGPaper.QuarticContractedHyperplane.literal_membership
#print axioms solution
