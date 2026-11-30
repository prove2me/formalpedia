-- Prove2me | solution 1 for RSGPaper.QuarticSufficiency.satisfiable_has_system
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:29:01.978429+00:00
-- url     : https://prove2.me/submissions/988c71a9-382c-417b-953a-72361012b920

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Theorems.hex_98.hex_a0.Thm_RSGPaper_QuarticCanonicalWitness_vertex_witness
import Theorems.hex_9e.hex_81.Thm_RSGPaper_QuarticLocalStabilizer_clause_epsilon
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
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Theorems.hex_f4.hex_37.Thm_RSGPaper_thm_3_2_supporting_subgroup_criterion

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
set_option maxHeartbeats 1250000

namespace RSGPaper.ColorRemovalWitnesses

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))
variable (H : Subgroup (Equiv.Perm U)) (coloredH : H ≤ colored B)

theorem colored_base : colored B ≤ GraphAut (baseGraph B) := by
  intro g preserves u v
  change (∃ i, B.color (g u) (g v) = some i) ↔ ∃ i, B.color u v = some i
  rw [preserves u v]

end RSGPaper.ColorRemovalWitnesses

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.ColorRemovalWitnesses

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

variable {V : Type}

theorem valid_swap (G : SimpleGraph V) {u v : V} (adj : G.Adj u v)
    (f : GraphAut G) (square : f*f = 1) (forward : f.val u = v) (backward : f.val v = u) :
    ValidAt G (.inr ⟨s(u,v),adj⟩) f := by
  refine ⟨square, ?_, ?_⟩
  · intro identity
    have same := congrArg (fun h : GraphAut G => h.val u) identity
    exact (G.ne_of_adj adj) (same.symm.trans forward)
  · intro a b pair
    rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨forward,backward⟩
    · exact ⟨backward,forward⟩

theorem setwise (G : SimpleGraph V) {u v : V} (adj : G.Adj u v) (g : GraphAut G)
    (h : edgeImage G g ⟨s(u,v),adj⟩ = ⟨s(u,v),adj⟩) :
    (g.val u = u ∧ g.val v = v) ∨ (g.val u = v ∧ g.val v = u) :=
  Sym2.eq_iff.mp (congrArg Subtype.val h)

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))
variable (H : Subgroup (Equiv.Perm U)) (coloredH : H ≤ colored B)

end RSGPaper.ColorRemovalWitnesses

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

theorem dotLinear_read (a b : Cube k) : dotLinear a b = dot a b := by
  simp [dotLinear, dot, LinearMap.sum_apply, smul_eq_mul]

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace RSGPaper.QuarticCayley

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalAction

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable {c : ℕ}

theorem translation_preserves (classify : V → Option (Fin c)) (loopless : classify 0 = none)
    (a : V) : translation a ∈ colored (palette classify loopless) := by
  intro u v
  change classify ((a+u)+(a+v)) = classify (u+v)
  congr 1
  calc
    _ = (a+a)+(u+v) := by abel
    _ = _ := by rw [double,zero_add]

end RSGPaper.QuarticCayley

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

private theorem distribute_quadratic {A : Type} [AddCommGroup A] [Module Bit A] (x y : A) (s t : Bit) :
    (s+t) • (x+y) + s•x + t•y = s•y + t•x := by
  rw [add_smul,smul_add,smul_add]
  calc
    _ = s•y+t•x+(s•x+s•x)+(t•y+t•y) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero]

theorem polar_eq (a b : Position m) : quadratic (a+b) + quadratic a + quadratic b = polar a b := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change ((s+t)•(v+y)+s•v+t•y, (s+t)•(u+x)+s•u+t•x,
    dot (u+x) (v+y)+dot u v+dot x y) = (s•y+t•v,s•x+t•u,dot u y+dot x v)
  rw [distribute_quadratic,distribute_quadratic,dot_left_add,dot_right_add,dot_right_add]
  have repeats : ∀ z : Bit, z+z=0 := by decide
  have last : dot u v + dot u y + (dot x v + dot x y) + dot u v + dot x y =
      dot u y + dot x v := by
    calc
      _ = dot u y+dot x v+(dot u v+dot u v)+(dot x y+dot x y) := by abel
      _ = _ := by rw [repeats,repeats,add_zero,add_zero]
  rw [last]

theorem geometry_offset (M : Cube m →ₗ[Bit] Cube m)
    (symmetric : ∀ u v, dot u (M v) = dot v (M u)) (a : Position m) (geom : a ∈ geometry) :
    pairing a (profile M a) = 1 := by
  rcases a with ⟨u,v,w⟩
  have hi : w=1 := geom.1
  have dotOne : dot u v = 1 := geom.2
  subst w
  change dot u (1•v+M v)+dot v (1•u+M u)+1*(dot u v+0) = 1
  simp only [one_smul,one_mul,add_zero,dot_right_add,dot_swap v u,← symmetric u v]
  calc
    _ = dot u v+(dot u v+dot u v)+(dot u (M v)+dot u (M v)) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero,dotOne]

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticGuardRows

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

variable {m : ℕ}

def firstPolarMap (a : Position m) : Position m →ₗ[Bit] Position m where
  toFun := polar a
  map_add' b c := by
    change
      (a.2.2 • (b.2.1+c.2.1) + (b.2.2+c.2.2) • a.2.1,
        a.2.2 • (b.1+c.1) + (b.2.2+c.2.2) • a.1,
        CubicGauge.dot a.1 (b.2.1+c.2.1) + CubicGauge.dot (b.1+c.1) a.2.1) = _
    rw [dot_right_add,dot_left_add]
    simp only [smul_add,add_smul,polar,Prod.mk_add_mk,Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel⟩
  map_smul' z b := by
    have cases : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
    rcases cases z with rfl | rfl <;> simp [polar,CubicGauge.dot]

end RSGPaper.QuarticGuardRows

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticJointGuards

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem delta_zero (a : A) (f : A → B) (origin : f 0 = 0) : delta a f 0 = f a := by
  simp [delta,origin]

theorem delta_period (a : A) (f : A → B) (x : A) : delta a f (x+a) = delta a f x := by
  rw [delta,delta,add_assoc,QuarticCayley.double,add_zero,add_comm]

variable {m : ℕ}

end RSGPaper.QuarticJointGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticAffineDifference

open BooleanMonomials
open QuarticJointGuards

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem adding (f g : A → B) (a x : A) :
    QuarticJointGuards.delta a (f+g) x = QuarticJointGuards.delta a f x + QuarticJointGuards.delta a g x := by
  simp only [QuarticJointGuards.delta,Pi.add_apply]
  abel

end RSGPaper.QuarticAffineDifference

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticDerivatives

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

theorem read_delta (a : Pos d) (f : Profile d r) (p : Pos d) (i : Fin r) :
    delta a f p i = f p i + f (p+a) i := rfl

theorem double_zero (g : Profile d r) : g+g = 0 := by
  funext p
  exact add_self (g p)

theorem delta_zero_direction (f : Profile d r) : delta (0 : Pos d) f = 0 := by
  funext p i
  rw [read_delta,add_zero]
  exact congrFun (add_self (f p)) i

theorem delta_join (a b : Pos d) (f : Profile d r) :
    delta (a+b) f = delta a f + delta b f + delta a (delta b f) := by
  funext p i
  simp only [Pi.add_apply,read_delta,add_assoc]
  have twice : ∀ b : ZMod 2, b+b = 0 := by decide
  calc
    _ = f p i + f (p+(a+b)) i + (f p i+f p i) +
        (f (p+a) i+f (p+a) i) + (f (p+b) i+f (p+b) i) := by
      simp only [twice,add_zero]
    _ = _ := by abel

def secondSpan (f : Profile d r) : Submodule (ZMod 2) (Profile d r) :=
  Submodule.span _ (Set.range fun p : Pos d × Pos d => delta p.1 (delta p.2 f))

def firstReduction (f : Profile d r) (D : Submodule (ZMod 2) (Profile d r))
    (includes : secondSpan f ≤ D) : Submodule (ZMod 2) (Profile d r) where
  carrier := {g | ∃ a : Pos d, g + delta a f ∈ D}
  zero_mem' := by
    refine ⟨0,?_⟩
    simp only [zero_add,delta_zero_direction,Submodule.zero_mem]
  add_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    rw [delta_join]
    have add : (g+h) + (delta a f + delta b f + delta a (delta b f)) =
        (g+delta a f) + (h+delta b f) + delta a (delta b f) := by abel
    rw [add]
    exact D.add_mem (D.add_mem ha hb) (includes (Submodule.subset_span ⟨(a,b),rfl⟩))
  smul_mem' := by
    intro c g h
    have binary : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
    rcases binary c with rfl | rfl
    · refine ⟨0,?_⟩
      simp only [zero_smul,zero_add,delta_zero_direction,Submodule.zero_mem]
    · simpa only [one_smul] using h

theorem first_in_reduction (f : Profile d r) (D : Submodule (ZMod 2) (Profile d r))
    (includes : secondSpan f ≤ D) (a : Pos d) : delta a f ∈ firstReduction f D includes := by
  refine ⟨a,?_⟩
  rw [double_zero]
  exact D.zero_mem

end RSGPaper.QuarticDerivatives

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticNormalizeProfile

open RSGRecognition
open QuarticDerivatives
open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

def polarization {A B : Type} [Add A] [Add B] (f : A → B) (a b : A) : B :=
  f (a+b)+f a+f b

variable {k : ℕ}

def crossMap (M : Cube k →ₗ[Bit] Cube k) : Position k →ₗ[Bit] Position k where
  toFun p := (M p.2.1, M p.1, 0)
  map_add' p q := by
    change (M (p.2.1+q.2.1), M (p.1+q.1), (0 : Bit)) =
      (M p.2.1+M q.2.1,M p.1+M q.1,(0 : Bit)+0)
    rw [map_add,map_add,add_zero]
  map_smul' a p := by
    change (M (a•p.2.1),M (a•p.1),(0 : Bit)) = (a•M p.2.1,a•M p.1,a•(0 : Bit))
    rw [map_smul,map_smul,smul_zero]

theorem profile_polar (M : Cube k →ₗ[Bit] Cube k) (a b : Position k) :
    polarization (profile M) a b = polar a b := by
  change quadratic (a+b)+crossMap M (a+b)+(quadratic a+crossMap M a)+
    (quadratic b+crossMap M b) = _
  rw [map_add]
  calc
    _ = (quadratic (a+b)+quadratic a+quadratic b) +
        (crossMap M a+crossMap M a)+(crossMap M b+crossMap M b) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero,polar_eq]

end RSGPaper.QuarticNormalizeProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace RSGPaper.QuarticGraphSteps

open RSGPaper
open RSGRecognition

variable {d r : Channel → ℕ}

@[simp] theorem primary_at (j : Channel) (copy : Bool) (a : Pos (d j)) :
    primaryGeometry j copy a (primary j copy) = a := Pi.single_eq_same _ _

theorem primary_away (j : Channel) (copy : Bool) (a : Pos (d j)) (i : Factor)
    (ne : i ≠ primary j copy) : primaryGeometry j copy a i = 0 := Pi.single_eq_of_ne ne _

@[simp] theorem binary_at (extra : Bool) :
    binaryGeometry (d := d) extra (.inr extra) = (1 : Pos 1) := Pi.single_eq_same _ _

theorem binary_away (extra : Bool) (i : Factor) (ne : i ≠ .inr extra) :
    binaryGeometry (d := d) extra i = 0 := Pi.single_eq_of_ne ne _

@[simp] theorem binary_at_primary (extra : Bool) (j : Channel) (copy : Bool) :
    binaryGeometry (d := d) extra (primary j copy) = 0 := binary_away _ _ (by simp)

@[simp] theorem primary_at_extra (j : Channel) (copy : Bool) (a : Pos (d j)) (extra : Bool) :
    primaryGeometry j copy a (.inr extra) = 0 := primary_away _ _ _ _ (by simp)

end RSGPaper.QuarticGraphSteps

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticStepUniqueness

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors

variable {d r : Channel → ℕ}

def activePrimaries (p : Positions d) : Finset (Channel × Bool) :=
  Finset.univ.filter fun i => p (primary i.1 i.2) ≠ 0

theorem active_primary (j : Channel) (copy : Bool) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (primaryGeometry j copy a) = {(j,copy)} := by
  ext ⟨k,other⟩
  by_cases eq : (k,other) = (j,copy)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp [activePrimaries,nz]
  · have ne : primary k other ≠ primary j copy := fun h => eq (Sum.inl.inj h)
    simp [activePrimaries,primary_away j copy a _ ne,eq]

theorem active_binary (extra : Bool) : activePrimaries (binaryGeometry (d := d) extra) = ∅ := by
  ext ⟨_,_⟩
  simp [activePrimaries]

theorem active_clause (a : (j : Channel) → Pos (d j)) (nz : ∀ j, a j ≠ 0) :
    activePrimaries (clause a) = Finset.univ.image (fun j : Channel => (j,false)) := by
  ext ⟨j,copy⟩
  simp only [activePrimaries,Finset.mem_filter,Finset.mem_univ,true_and]
  cases copy
  · change a j ≠ 0 ↔ (j,false) ∈ Finset.univ.image (fun k : Channel => (k,false))
    simp [nz j]
  · change (0 : Pos (d j)) ≠ 0 ↔ (j,true) ∈ Finset.univ.image (fun k : Channel => (k,false))
    simp

theorem active_comparison (j : Channel) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (comparison j a) = {(j,false),(j,true)} := by
  ext ⟨k,copy⟩
  by_cases eq : k = j
  · subst k
    cases copy <;> simp [activePrimaries,comparison,Pi.add_apply,primary_away,nz]
  · cases copy <;> simp [activePrimaries,comparison,Pi.add_apply,primary_away,eq]

theorem active_guard (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit) (j : Channel)
    (copy : Bool) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (guard high j copy a) = {(j,copy)} := by
  rw [← active_primary j copy a nz]
  ext ⟨k,other⟩
  simp [activePrimaries,QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply]

theorem clause_primary_count (a : (j : Channel) → Pos (d j)) (nz : ∀ j, a j ≠ 0) :
    (activePrimaries (clause a)).card = 7 := by
  rw [active_clause a nz,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

theorem compares_marker (j : Channel) (a : Pos (d j)) :
    comparison j a marker = (1 : Pos 1) := by
  simp [comparison,Pi.add_apply]

theorem guards_marker (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit) (j : Channel)
    (copy : Bool) (a : Pos (d j)) : guard high j copy a marker = (1 : Pos 1) := by
  simp [QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply,binary_away (d := d) true marker (by decide)]

theorem high_nonzero {j : Channel} (high : Pos (d j) →ₗ[Bit] Bit) {a : Pos (d j)}
    (one : high a = 1) : a ≠ 0 := by
  intro zero
  rw [zero,map_zero] at one
  exact zero_ne_one one

def constructorOf (p : Positions d) : ℕ :=
  let n := (activePrimaries p).card
  if n = 0 then 0 else if n = 7 then 1 else if n = 2 then 2 else if p marker = 0 then 3 else 4

def Step.constructor : Step d → ℕ
  | .binary _ => 0
  | .clause _ => 1
  | .comparison _ _ => 2
  | .primary _ _ _ => 3
  | .guard _ _ _ => 4

theorem constructor_read (R : Rules d r) (s : Step d) (valid : Valid R s) :
    constructorOf (position R s) = Step.constructor s := by
  cases s with
  | primary j copy a =>
    have nz := high_nonzero (R.high j) (R.geometry_high j a valid)
    simp [constructorOf,position,Step.constructor,active_primary j copy a nz]
  | binary extra => simp [constructorOf,position,Step.constructor,active_binary]
  | clause a =>
    have nz (j : Channel) := high_nonzero (R.high j) (R.clauses_high a valid j)
    simp [constructorOf,position,Step.constructor,clause_primary_count a nz]
  | comparison j a =>
    have nz : a ≠ 0 := valid
    simp [constructorOf,position,Step.constructor,active_comparison j a nz]
  | guard j copy a =>
    have nz : a ≠ 0 := valid
    simp [constructorOf,position,Step.constructor,active_guard R.high j copy a nz,guards_marker]

theorem position_injective (R : Rules d r) (s t : Step d) (validS : Valid R s) (validT : Valid R t)
    (same : position R s = position R t) : s = t := by
  have kind := (constructor_read R s validS).symm.trans
    ((congrArg constructorOf same).trans (constructor_read R t validT))
  have active := congrArg activePrimaries same
  cases s <;> cases t <;> try { simp [Step.constructor] at kind }
  case primary.primary j copy a k other b =>
    change primaryGeometry j copy a = primaryGeometry k other b at same
    change activePrimaries (primaryGeometry j copy a) = activePrimaries (primaryGeometry k other b) at active
    rw [active_primary j copy a (high_nonzero (R.high j) (R.geometry_high j a validS)),
      active_primary k other b (high_nonzero (R.high k) (R.geometry_high k b validT))] at active
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.singleton_injective active)
    have eq := congrFun same (primary j copy)
    simp only [primary_at] at eq
    rw [eq]
  case binary.binary extra other =>
    change binaryGeometry (d := d) extra = binaryGeometry (d := d) other at same
    cases extra <;> cases other <;> try rfl
    · have read := congrFun same marker
      simp [binary_away (d := d) true marker (by decide)] at read
    · have read := congrFun same marker
      simp [binary_away (d := d) true marker (by decide)] at read
  case clause.clause a b =>
    have eq : a = b := funext fun j => congrFun same (primary j false)
    rw [eq]
  case comparison.comparison j a k b =>
    change comparison j a = comparison k b at same
    change activePrimaries (comparison j a) = activePrimaries (comparison k b) at active
    rw [active_comparison j a validS,active_comparison k b validT] at active
    have mem : (j,false) ∈ ({(k,false),(k,true)} : Finset (Channel × Bool)) := by
      rw [← active]
      simp
    have eq : j = k := by simpa using mem
    subst k
    have read := congrFun same (primary j false)
    simp [comparison,Pi.add_apply,primary_away] at read
    rw [read]
  case guard.guard j copy a k other b =>
    change guard R.high j copy a = guard R.high k other b at same
    change activePrimaries (guard R.high j copy a) = activePrimaries (guard R.high k other b) at active
    rw [active_guard R.high j copy a validS,active_guard R.high k other b validT] at active
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.singleton_injective active)
    have eq := congrFun same (primary j copy)
    simp [QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply] at eq
    rw [eq]

end RSGPaper.QuarticStepUniqueness

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable section

namespace RSGPaper.QuarticPalette

open QuarticGraphSteps
open QuarticGraphColors
open QuarticStepUniqueness
open ColorRemovalGraph
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

theorem raw_at (R : Rules d r) (w : Vertex d r) (s : Step d) (fits : Matches R w s) :
    rawColor R w = some (w.1,rows R s w.2) := by
  have available : ∃ t, Matches R w t := ⟨s,fits⟩
  have equal := position_injective R available.choose s available.choose_spec.1 fits.1
    (available.choose_spec.2.1.trans fits.2.1.symm)
  rw [rawColor,dif_pos available,equal]

theorem raw_exists (R : Rules d r) (w : Vertex d r) :
    rawColor R w ≠ none ↔ ∃ s, Matches R w s := by
  constructor
  · intro h
    by_contra missing
    exact h (by rw [rawColor,dif_neg missing])
  · rintro ⟨s,fits⟩
    rw [raw_at R w s fits]
    exact Option.some_ne_none _

end RSGPaper.QuarticPalette

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticField

variable {F : Type} [Field F]

theorem cubicPolar_kernel [CharP F 2] {a b : F} (nonzero : a ≠ 0) :
    cubicPolar a b = 0 ↔ b = 0 ∨ b = a := by
  have eq : a + b = 0 ↔ b = a := by
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq, eq_comm]
  simp [cubicPolar, mul_eq_zero, nonzero, eq]

theorem cubicPolar_is_polar [CharP F 2] (a b : F) :
    (a + b) ^ 3 + a ^ 3 + b ^ 3 = cubicPolar a b := by
  unfold cubicPolar
  have sum : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    calc
      _ = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  rw [pow_succ, sum, add_mul]
  calc
    _ = a * b * (a + b) + (a ^ 3 + a ^ 3) + (b ^ 3 + b ^ 3) := by ring
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

section Trace

variable [Finite F] [Algebra (ZMod 2) F]

local notation "trace" => Algebra.trace (ZMod 2) F

end Trace

end RSGPaper.QuarticField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondPolar

open QuarticField

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

theorem squarefree_polar (linear : F →ₗ[K] F) (a b : F) :
    squarefreePart linear (a+b) + squarefreePart linear a + squarefreePart linear b =
      fieldPolar a b := by
  change ((a+b)^3+linear (a+b)) + (a^3+linear a) + (b^3+linear b) = cubicPolar a b
  rw [map_add,← cubicPolar_is_polar]
  calc
    _ = (a+b)^3+a^3+b^3+(linear a+linear a)+(linear b+linear b) := by abel
    _ = _ := by rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero,add_zero]

theorem second_polar_correct (linear : F →ₗ[K] F) (a b : Position F) :
    secondProfile linear (a+b)+secondProfile linear a+secondProfile linear b = secondPolar a b := by
  rcases a with ⟨x,f,n⟩
  rcases b with ⟨y,g,m⟩
  apply Prod.ext
  · apply DFunLike.ext
    intro z
    change (f+g) (fieldPolar (x+y) z)+f (fieldPolar x z)+g (fieldPolar y z) =
      f (fieldPolar y z)+g (fieldPolar x z)
    simp only [map_add,LinearMap.add_apply]
    calc
      _ = f (fieldPolar y z)+g (fieldPolar x z)+
        (f (fieldPolar x z)+f (fieldPolar x z))+(g (fieldPolar y z)+g (fieldPolar y z)) := by abel
      _ = _ := by simp only [CharTwo.add_self_eq_zero,add_zero]
  · apply Prod.ext
    · change (squarefreePart linear (x+y)+(n+m))+(squarefreePart linear x+n)+
        (squarefreePart linear y+m) = fieldPolar x y
      calc
        _ = squarefreePart linear (x+y)+squarefreePart linear x+squarefreePart linear y+(n+n)+(m+m) := by abel
        _ = _ := by rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero,add_zero,squarefree_polar]
    · change (0 : F)+0+0 = 0
      simp

end RSGPaper.QuarticSecondPolar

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

theorem kills_precompose (n : ℕ) (f : B → Bit) (map : A →ₗ[Bit] B) (hf : Kills n f) : Kills n (f ∘ map) := by
  induction n generalizing f with
  | zero =>
    change f=0 at hf
    subst f
    rfl
  | succ n ih =>
    intro a
    have eq : QuarticJointGuards.delta a (f ∘ map) = QuarticJointGuards.delta (map a) f ∘ map := by
      funext x
      simp [QuarticJointGuards.delta,map_add]
    rw [eq]
    exact ih _ (hf (map a))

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
set_option maxHeartbeats 1550000

noncomputable section

namespace RSGPaper.QuarticNativeCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection

variable {m : ℕ}

theorem polar_annihilates (a b : Position m) : pairing a (polar a b) = 0 := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change dot u (s•y+t•v)+dot v (s•x+t•u)+s*(dot u y+dot x v)=0
  simp only [dot_right_add,dot_right_smul,mul_add,dot_swap v x,dot_swap v u]
  calc
    _ = (s*dot u y+s*dot u y)+(s*dot x v+s*dot x v)+(t*dot u v+t*dot u v) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

theorem profile_origin (M : Cube m →ₗ[Bit] Cube m) : profile M 0 = 0 := by
  simp [profile,quadratic,dot]

theorem canonical_difference (M : Cube m →ₗ[Bit] Cube m) (a x : Position m) :
    profile M (x+a)+profile M x = profile M a+polar a x := by
  have polarRead := QuarticNormalizeProfile.profile_polar M a x
  change profile M (a+x)+profile M a+profile M x = polar a x at polarRead
  calc
    _ = profile M (x+a)+profile M x+(profile M a+profile M a) := by
      rw [QuarticCayley.double,add_zero]
    _ = profile M a+(profile M (a+x)+profile M a+profile M x) := by
      rw [add_comm x a]
      abel
    _ = _ := by rw [polarRead]

end RSGPaper.QuarticNativeCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondProfile

open QuarticField
open QuarticSecondPolar
open QuarticNativeCorrection
open QuarticFirstPolar

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

theorem difference (linear : F →ₗ[K] F) (a x : Position F) :
    secondProfile linear (x+a)+secondProfile linear x = secondProfile linear a+secondPolar a x := by
  have pol := second_polar_correct linear a x
  calc
    _ = secondProfile linear (x+a)+secondProfile linear x+(secondProfile linear a+secondProfile linear a) := by
      rw [QuarticCayley.double,add_zero]
    _ = secondProfile linear a+(secondProfile linear (a+x)+secondProfile linear a+secondProfile linear x) := by
      rw [add_comm x a]
      abel
    _ = _ := by rw [pol]

variable {m : ℕ}

theorem native_difference (P : QuarticDirectionSpan.Position m →ₗ[K] Position F)
    (embed : Gradient F →ₗ[K] QuarticDirectionSpan.Position m) (linear : F →ₗ[K] F)
    (a x : QuarticDirectionSpan.Position m) :
    native P embed linear (x+a)+native P embed linear x = native P embed linear a+embed (secondPolar (P a) (P x)) := by
  unfold native
  rw [map_add P,← map_add embed,difference,map_add embed]

end RSGPaper.QuarticSecondProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticComplementPairs

open QuarticChannelLayout

theorem opposite_entries (p : Pair) : entries (opposite p) = remaining p := by
  have included : entries (opposite p) ⊆ remaining p := by
    intro x member
    rcases Finset.mem_insert.mp member with h | h
    · exact h ▸ Finset.min'_mem (remaining p) (remaining_nonempty p)
    · exact (Finset.mem_singleton.mp h) ▸ Finset.max'_mem (remaining p) (remaining_nonempty p)
  apply Finset.eq_of_subset_of_card_le included
  rw [remaining_card,entries_card]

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

/-- All six allocations use disjoint named auxiliary slots, with one selector and two field copies per pair. -/
theorem group_image (t : SliceTerm side) : (sliceSupport t).image dataGroup = Finset.univ := by
  have first : (sliceSupport t).image dataGroup = entries t.allocation ∪ entries (opposite t.allocation) := by
    simp [sliceSupport,Finset.image_insert,entries,dataGroup,selector,auxiliary,leftCore,rightCore]
    ext g
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [first,opposite_entries,remaining]
  ext g
  simp

theorem groups_injective (t : SliceTerm side) : Set.InjOn dataGroup (sliceSupport t : Set (DataIndex side)) := by
  apply (Finset.card_image_iff.mp ?_)
  rw [group_image,slice_card]
  decide

theorem realSupport_card (slot : Slot side) : (realSupport slot).card = 4 := by
  unfold realSupport
  have inj : Function.Injective (fun g => realCoord g (slot g)) := by
    intro g h equal
    exact congrArg dataGroup equal
  rw [Finset.card_image_of_injective _ inj]
  decide

end RSGPaper.QuarticSliceLayout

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

theorem polarity_injective (side : ℕ) :
    Set.InjOn dataGroup (polarityTags side : Set (DataIndex side)) := by
  intro i hi j hj eq
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg (tagCoord side) eq

theorem real_group_injective (slot : Slot side) :
    Set.InjOn dataGroup (realSupport slot : Set (DataIndex side)) := by
  intro i hi j hj eq
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg (fun g => realCoord g (slot g)) eq

theorem allowed_support (weight : Slot side → Bit) (support : Finset (DataIndex side))
    (nonzero : channelCoefficients weight support ≠ 0) :
    (support.card = 3 ∨ support.card = 4) ∧ Set.InjOn dataGroup (support : Set (DataIndex side)) := by
  classical
  by_cases cubic : support = polarityTags side
  · subst support
    exact ⟨Or.inl (polarity_card side),polarity_injective side⟩
  by_cases fixed : ∃ term : SliceTerm side, sliceSupport term = support
  · obtain ⟨term,rfl⟩ := fixed
    exact ⟨Or.inr (slice_card term),groups_injective term⟩
  by_cases real : ∃ slot : Slot side, realSupport slot = support
  · obtain ⟨slot,rfl⟩ := real
    exact ⟨Or.inr (realSupport_card slot),real_group_injective slot⟩
  exact False.elim (nonzero (by
    rw [channelCoefficients,fixedCubic,if_neg cubic,
      fixed_vanishes (fun term same => fixed ⟨term,same⟩),
      real_vanishes weight (fun slot same => real ⟨slot,same⟩)]
    simp))

end RSGPaper.QuarticSliceCoefficients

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

theorem symmetric (keep : Fin k → Bool) (u v : Cube k) :
    dot u (project keep v) = dot v (project keep u) := by
  simp only [dot]
  apply Finset.sum_congr rfl
  intro i _
  rw [project_read,project_read]
  cases h : keep i <;> simp [h,mul_comm]

theorem geometry_with_mask (keep : Fin k → Bool) (a : QuarticDirectionSpan.Position k)
    (geom : a ∈ QuarticDirectionSpan.geometry) : pairing a (profile (project keep) a) = 1 :=
  geometry_offset (project keep) (symmetric keep) a geom

end RSGPaper.QuarticMask

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticLiteralDirection

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticSliceCoefficients

theorem blocks_first_read (data : ℕ) (u : Cube (nativeWidth data)) (i : Fin (fieldWidth data)) :
    (blocks data u).1 i = u (i.castAdd (fieldWidth data+fieldWidth data)) := rfl

end RSGPaper.QuarticLiteralDirection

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
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticProjectedData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticNativeSecond

theorem read_at (side : ℕ) (x : Position side) (i : Fin (dataWidth side)) :
    read side x i = x.1 ((layout side).dataInput i) := rfl

end RSGPaper.QuarticProjectedData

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

theorem constant (f : Cube k → Bit) (degree : Kills 4 f) (a b c x : Cube k) : mixed f a b c x = value f a b c := by
  have disappear : direction x (mixed f a b c) = 0 := degree c b a x
  have at_zero := congrFun disappear (0 : Cube k)
  change mixed f a b c (0+x)+mixed f a b c 0 = 0 at at_zero
  rw [zero_add] at at_zero
  exact add_right_cancel (at_zero.trans (QuarticCayley.double _).symm)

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

theorem tensor_representation (p : Coefficients k) (bound : HomogeneousBound p) (a b c x : Cube k) :
    (fun i => mixed (coordinate (gradient p) i) a b c x) = tensor p a b c := by
  funext i
  exact constant _ (coordinate_degree p bound i) _ _ _ _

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

variable {side : ℕ}

theorem canonical_degree (weight : Slot side → Bit) : HomogeneousBound (potential weight) := by
  intro T large
  by_contra h
  have small := (allowed_support weight (T.map (index side).symm.toEmbedding) h).1
  rw [Finset.card_map] at small
  omega

end RSGPaper.QuarticSliceRead

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticCanonicalData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData

variable {side : ℕ}

theorem profile_delta (p : Coefficients (dataWidth side)) (a x : Position side) :
    QuarticJointGuards.delta a (profile p) x =
      QuarticJointGuards.delta (read side a) (gradient p) (read side x) := by
  unfold QuarticJointGuards.delta profile
  rw [map_add]

end RSGPaper.QuarticCanonicalData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticSecondCorrection

open BooleanMonomials
open QuarticChannelLayout
open QuarticNativeSecond
open QuarticSecondPolar
open QuarticNativeCorrection

variable {F : Type} [Field F] [CharP F 2] [Algebra Bit F]

theorem canonical_difference (data : ℕ) (a x : Native data) :
    QuarticJointGuards.delta a (QuarticNativeSecond.profile data) x =
      QuarticNativeSecond.profile data a + nativePolar data a x :=
  QuarticSecondProfile.native_difference _ _ _ a x

end RSGPaper.QuarticSecondCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticGenerators

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticRootAction
open QuarticProfileKernel
open QuarticLabelAction
open QuarticPaletteGeometry
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem position_zero : positionTranslation (r := r) (0 : Positions d) = 1 := by
  apply Equiv.ext
  intro x
  exact zero_add x

theorem pure_zero : pureAut (0 : Profiles d r) = 1 := by
  apply Equiv.ext
  intro x
  exact Prod.ext rfl (add_zero x.2)

theorem pure_add (f g : Profiles d r) : pureAut (f+g) = pureAut f * pureAut g := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · rfl
  · funext i
    change x.2 i+(f i (x.1 i)+g i (x.1 i)) = (x.2 i+g i (x.1 i))+f i (x.1 i)
    abel

end RSGPaper.QuarticGenerators

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticWitnessKernel

open QuarticGraphSteps
open QuarticRootAction
open QuarticProfileKernel
open QuarticGenerators
open QuarticDerivatives

variable {d r : Channel → ℕ}

def translate {n m : ℕ} (a : Pos n) : Profile n m →ₗ[Bit] Profile n m :=
  LinearMap.funLeft Bit (Lab m) (fun x => x+a)

theorem read_translate {n m : ℕ} (a : Pos n) (f : Profile n m) :
    translate a f = f+delta a f := by
  funext x
  change f (x+a) = f x+(f x+f (x+a))
  rw [QuarticCayley.cancel_twice]

def shifted (a : Positions d) (f : Profiles d r) : Profiles d r :=
  fun i => translate (a i) (f i)

structure Residual (s : Profiles d r) where
  localSpace : (i : Factor) → Submodule Bit (Profile (width d i) (width r i))
  constants : ∀ i (v : Lab (width r i)), (fun _ => v) ∈ localSpace i
  stable : ∀ i a f, f ∈ localSpace i → translate a f ∈ localSpace i
  second : ∀ i, secondSpan (s i) ≤ localSpace i

variable {s : Profiles d r}

def admissible (R : Residual s) (f : Profiles d r) : Prop :=
  ∃ ε : Bit, ∀ i, f i + ε • s i ∈ firstReduction (s i) (R.localSpace i) (R.second i)

theorem supported_zero (R : Residual s) : admissible R 0 := by
  refine ⟨0,fun i => ?_⟩
  change (0 : Profile _ _) + (0 : Bit)•s i ∈ _
  rw [zero_smul,add_zero]
  exact Submodule.zero_mem _

theorem supported_add (R : Residual s) (f g : Profiles d r)
    (hf : admissible R f) (hg : admissible R g) : admissible R (f+g) := by
  obtain ⟨ε,hε⟩ := hf
  obtain ⟨η,hη⟩ := hg
  refine ⟨ε+η,fun i => ?_⟩
  change (f i+g i)+(ε+η)•s i ∈ _
  rw [add_smul]
  have eq : (f i+g i)+(ε•s i+η•s i) = (f i+ε•s i)+(g i+η•s i) := by abel
  rw [eq]
  exact (firstReduction (s i) (R.localSpace i) (R.second i)).add_mem (hε i) (hη i)

theorem reduce_stable (R : Residual s) (i : Factor) (a : Pos (width d i))
    (g : Profile (width d i) (width r i))
    (inside : g ∈ firstReduction (s i) (R.localSpace i) (R.second i)) :
    translate a g ∈ firstReduction (s i) (R.localSpace i) (R.second i) := by
  obtain ⟨b,hb⟩ := inside
  refine ⟨b,?_⟩
  have derivative : delta a (delta b (s i)) ∈ R.localSpace i :=
    R.second i (Submodule.subset_span ⟨(a,b),rfl⟩)
  have translated := R.stable i a _ hb
  rw [map_add,read_translate a (delta b (s i))] at translated
  have combined := (R.localSpace i).add_mem translated derivative
  have eq : translate a g + (delta b (s i)+delta a (delta b (s i)))+delta a (delta b (s i)) =
      translate a g+delta b (s i) := by
    rw [add_assoc,add_assoc,QuarticCayley.double,add_zero]
  exact eq ▸ combined

theorem supported_shift (R : Residual s) (a : Positions d) (f : Profiles d r)
    (hf : admissible R f) : admissible R (shifted a f) := by
  obtain ⟨ε,h⟩ := hf
  refine ⟨ε,fun i => ?_⟩
  let D := firstReduction (s i) (R.localSpace i) (R.second i)
  have shifted_mem : translate (a i) (f i+ε•s i) ∈ D := reduce_stable R i (a i) _ (h i)
  have derivative : ε•delta (a i) (s i) ∈ D :=
    D.smul_mem _ (first_in_reduction (s i) (R.localSpace i) (R.second i) (a i))
  have both := D.add_mem shifted_mem derivative
  rw [map_add,map_smul,read_translate (a i) (s i),smul_add,add_assoc,add_assoc,
    QuarticCayley.double,add_zero] at both
  exact both

theorem supported_constants (R : Residual s) (v : Labels r) :
    admissible R (fun i _ => v i) := by
  refine ⟨0,fun i => ⟨0,?_⟩⟩
  rw [zero_smul,add_zero,delta_zero_direction,add_zero]
  exact R.constants i (v i)

theorem supported_root (R : Residual s) : admissible R s := by
  refine ⟨1,fun i => ?_⟩
  rw [one_smul,QuarticCayley.double]
  exact Submodule.zero_mem _

theorem representation (R : Residual s) (f : Profiles d r) (inside : admissible R f) :
    ∃ ε : Bit, ∀ i, ∃ b : Pos (width d i), ∃ h ∈ R.localSpace i,
      f i = ε•s i+delta b (s i)+h := by
  obtain ⟨ε,proof⟩ := inside
  refine ⟨ε,fun i => ?_⟩
  obtain ⟨b,h⟩ := proof i
  refine ⟨b,(f i+ε•s i)+delta b (s i),h,?_⟩
  calc
    _ = f i + (ε•s i+ε•s i)+(delta b (s i)+delta b (s i)) := by
      rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero]
    _ = _ := by abel

theorem act_apply (a : Positions d) (f : Profiles d r) (x : Vertex d r) :
    act a f x = (x.1+a,x.2+evaluate f x.1) := by
  change (a+x.1,0+(x.2+evaluate f x.1)) = _
  rw [add_comm a,zero_add]

theorem act_mul (a b : Positions d) (f g : Profiles d r) :
    act a f * act b g = act (a+b) (g+shifted b f) := by
  apply Equiv.ext
  intro x
  change act a f (act b g x) = _
  rw [act_apply a f,act_apply b g,act_apply (a+b)]
  apply Prod.ext
  · change x.1+b+a = x.1+(a+b)
    rw [add_assoc,add_comm b a]
  · funext i
    change x.2 i+g i (x.1 i)+f i (x.1 i+b i) = x.2 i+(g i (x.1 i)+f i (x.1 i+b i))
    rw [add_assoc]

theorem act_inv_apply (a : Positions d) (f : Profiles d r) :
    (act a f)⁻¹ = act a (shifted a f) := by
  have shift_twice : shifted a (shifted a f) = f := by
    funext i x
    change f i (x+a i+a i) = f i x
    rw [add_assoc,QuarticCayley.double,add_zero]
  have inverse : act a f * act a (shifted a f) = 1 := by
    rw [act_mul,QuarticCayley.double,QuarticCayley.double]
    simp [act,position_zero,pure_zero]
  exact inv_eq_iff_mul_eq_one.mpr inverse

def support (R : Residual s) : Subgroup (Equiv.Perm (Vertex d r)) where
  carrier := {g | ∃ a f, admissible R f ∧ g = act a f}
  one_mem' := by
    refine ⟨0,0,supported_zero R,?_⟩
    simp [act,position_zero,pure_zero]
  mul_mem' := by
    rintro _ _ ⟨a,f,hf,rfl⟩ ⟨b,g,hg,rfl⟩
    exact ⟨a+b,g+shifted b f,supported_add R _ _ hg (supported_shift R b f hf),act_mul a b f g⟩
  inv_mem' := by
    rintro _ ⟨a,f,hf,rfl⟩
    exact ⟨a,shifted a f,supported_shift R a f hf,act_inv_apply a f⟩

theorem contains_translation (R : Residual s) (x : Vertex d r) :
    QuarticCayley.translation x ∈ support R := by
  refine ⟨x.1,fun i _ => x.2 i,supported_constants R x.2,?_⟩
  apply Equiv.ext
  intro p
  rw [act_apply]
  change (x.1+p.1,x.2+p.2) = (p.1+x.1,p.2+x.2)
  rw [add_comm x.1,add_comm x.2]

theorem contains_root (R : Residual s) : pureAut s ∈ support R := by
  refine ⟨0,s,supported_root R,?_⟩
  simp [act,position_zero]

theorem at_root (R : Residual s) (g : Equiv.Perm (Vertex d r)) (inside : g ∈ support R) (fixes : g 0 = 0) :
    ∃ f, admissible R f ∧ g = pureAut f := by
  obtain ⟨a,f,h,rfl⟩ := inside
  have position : a = 0 := by
    have eq := congrArg Prod.fst fixes
    rw [act_apply] at eq
    simpa using eq
  refine ⟨f,h,?_⟩
  simp [position,act,position_zero]

end RSGPaper.QuarticWitnessKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCanonicalProfiles

open BooleanMonomials
open CubicGauge
open QuarticRootAction
open QuarticPrimaryLayout
open QuarticGraphSteps (Channel Factor)
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticSliceCoefficients

variable {side : ℕ}

theorem decode_encode (f : Position side → Label side) : decode (encode f) = f := by
  funext x
  simp [decode,encode]

theorem decode_delta (a : Pos (posWidth side)) (f : Profile (posWidth side) (labWidth side)) :
    decode (delta a f) =
      QuarticJointGuards.delta ((layout side).position a) (decode f) := by
  funext x
  change (layout side).label (f ((layout side).position.symm x)+f ((layout side).position.symm x+a)) =
    (layout side).label (f ((layout side).position.symm (x+(layout side).position a))) +
      (layout side).label (f ((layout side).position.symm x))
  rw [map_add,map_add,LinearEquiv.symm_apply_apply]
  exact add_comm _ _

def dataOut (side : ℕ) : Lab (labWidth side) →ₗ[Bit] Data side :=
  (LinearMap.fst _ _ _).comp (layout side).label.toLinearMap

def quadOut (side : ℕ) : Lab (labWidth side) →ₗ[Bit] Position side × Position side :=
  (LinearMap.snd _ _ _).comp (layout side).label.toLinearMap

theorem read_decode (f : Profile (posWidth side) (labWidth side)) (x : Pos (posWidth side)) :
    decode f ((layout side).position x) = (layout side).label (f x) := by
  simp [decode]

end RSGPaper.QuarticCanonicalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1520000

namespace RSGPaper.QuarticResidualProfile

open QuarticGraphSteps (Bit)
open QuarticWitnessKernel
open QuarticDerivatives

variable {n m : ℕ} {V W : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup W] [Module Bit W]

def conditions (D : Lab m →ₗ[Bit] V) (Q : Lab m →ₗ[Bit] W) (f : Profile n m) : Prop :=
  (∀ a b x, D (delta a (delta b f) x) = 0) ∧ ∀ a x, Q (delta a f x) = 0

def space (D : Lab m →ₗ[Bit] V) (Q : Lab m →ₗ[Bit] W) : Submodule Bit (Profile n m) where
  carrier := {f | conditions D Q f}
  zero_mem' := by
    constructor <;> intros <;> simp only [map_zero,Pi.zero_apply]
  add_mem' := by
    intro f g hf hg
    have f_in : conditions D Q f := hf
    have g_in : conditions D Q g := hg
    constructor
    · intro a b x
      rw [map_add,map_add,Pi.add_apply,map_add,f_in.1,g_in.1,add_zero]
    · intro a x
      rw [map_add,Pi.add_apply,map_add,f_in.2,g_in.2,add_zero]
  smul_mem' := by
    intro t f entry
    have yes : conditions D Q f := entry
    constructor
    · intro a b x
      rw [map_smul,map_smul,Pi.smul_apply,map_smul,yes.1,smul_zero]
    · intro a x
      rw [map_smul,Pi.smul_apply,map_smul,yes.2,smul_zero]

theorem delta_const (a : Pos n) (v : Lab m) : delta a (fun _ => v) = 0 := by
  funext x
  exact QuarticCayley.double v

theorem constants (D : Lab m →ₗ[Bit] V) (Q : Lab m →ₗ[Bit] W) (v : Lab m) :
    (fun _ : Pos n => v) ∈ space D Q := by
  change conditions D Q _
  constructor
  · intro a b x
    rw [delta_const,map_zero,Pi.zero_apply,map_zero]
  · intro a x
    rw [delta_const,Pi.zero_apply,map_zero]

theorem delta_translate (a b : Pos n) (f : Profile n m) :
    delta a (QuarticWitnessKernel.translate b f) = QuarticWitnessKernel.translate b (delta a f) := by
  funext x i
  change f (x+b) i+f (x+a+b) i = f (x+b) i+f (x+b+a) i
  rw [add_assoc x a b,add_comm a b,← add_assoc x b a]

theorem stable (D : Lab m →ₗ[Bit] V) (Q : Lab m →ₗ[Bit] W) (a : Pos n) (f : Profile n m)
    (inside : f ∈ space D Q) : QuarticWitnessKernel.translate a f ∈ space D Q := by
  have h : conditions D Q f := inside
  change conditions D Q _
  constructor
  · intro b c x
    rw [delta_translate c a,delta_translate b a]
    exact h.1 b c (x+a)
  · intro b x
    rw [delta_translate b a]
    exact h.2 b (x+a)

theorem includes_second (D : Lab m →ₗ[Bit] V) (Q : Lab m →ₗ[Bit] W) (s : Profile n m)
    (data_deg : ∀ a b c d x, D (delta a (delta b (delta c (delta d s))) x) = 0)
    (other_deg : ∀ a b c x, Q (delta a (delta b (delta c s)) x) = 0) :
    secondSpan s ≤ space D Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact ⟨fun c d x => data_deg c d a b x,fun c x => other_deg c a b x⟩

theorem data_constant (D : Lab m →ₗ[Bit] V) (Q : Lab m →ₗ[Bit] W) (f : Profile n m)
    (inside : f ∈ space D Q) (a x : Pos n) : D (delta a f x) = D (delta a f 0) := by
  have h : conditions D Q f := inside
  have at_zero := h.1 x a 0
  change D (delta a f 0+delta a f (0+x)) = 0 at at_zero
  rw [zero_add,map_add,add_comm] at at_zero
  exact add_right_cancel (at_zero.trans (QuarticCayley.double _).symm)

def orthogonal (D : Lab m →ₗ[Bit] V) (P : Pos n → V →ₗ[Bit] Bit) : Submodule Bit (Profile n m) where
  carrier := {f | ∀ a x, P a (D (delta a f x)) = 0}
  zero_mem' := by
    intro a x
    simp only [map_zero,Pi.zero_apply]
  add_mem' := by
    intro f g hf hg a x
    have read_f : P a (D (delta a f x)) = 0 := hf a x
    have read_g : P a (D (delta a g x)) = 0 := hg a x
    change P a (D (delta a (f+g) x)) = 0
    rw [map_add,Pi.add_apply,map_add,map_add,read_f,read_g,add_zero]
  smul_mem' := by
    intro t f inside a x
    have read_f : P a (D (delta a f x)) = 0 := inside a x
    change P a (D (delta a (t•f) x)) = 0
    rw [map_smul,Pi.smul_apply,map_smul,map_smul,read_f,smul_zero]

theorem orthogonal_constants (D : Lab m →ₗ[Bit] V) (P : Pos n → V →ₗ[Bit] Bit) (v : Lab m) :
    (fun _ : Pos n => v) ∈ orthogonal D P := by
  intro a x
  change P a (D (delta a (fun _ => v) x)) = 0
  rw [delta_const,Pi.zero_apply,map_zero,map_zero]

theorem orthogonal_stable (D : Lab m →ₗ[Bit] V) (P : Pos n → V →ₗ[Bit] Bit) (a : Pos n) (f : Profile n m)
    (inside : f ∈ orthogonal D P) : QuarticWitnessKernel.translate a f ∈ orthogonal D P := by
  intro b x
  rw [delta_translate]
  exact inside b (x+a)

theorem orthogonal_second (D : Lab m →ₗ[Bit] V) (P : Pos n → V →ₗ[Bit] Bit) (s : Profile n m)
    (alternates : ∀ a b c x, P a (D (delta a (delta b (delta c s)) x)) = 0) :
    secondSpan s ≤ orthogonal D P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨b,c⟩,rfl⟩
  exact fun a x => alternates a b c x

end RSGPaper.QuarticResidualProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticLocalProfiles

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticLiteralDirection
open QuarticProjectedData
open QuarticGuardRows
open QuarticSecondCorrection

variable {side : ℕ}

def jField (x : Position side) : E (dataWidth side) := (projection (dataWidth side) x).1

def readField (y : E (dataWidth side)) : Data side :=
  fun i => (coordinates (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)).symm y (i.castAdd (dataWidth side+3))

theorem field_read (x : Position side) : readField (jField x) = read side x := by
  funext i
  change ((coordinates (fieldWidth (dataWidth side)) _).symm
    (coordinates _ _ (blocks (dataWidth side) x.1).1)) (i.castAdd (dataWidth side+3)) = _
  rw [LinearEquiv.symm_apply_apply,blocks_first_read,read_at]
  rfl

theorem field_zero : readField (0 : E (dataWidth side)) = 0 := by
  funext i
  unfold readField
  rw [map_zero]
  rfl

theorem embedding_injective (data : ℕ) : Function.Injective (embedding data) := by
  intro x y h
  apply (outputFields data).symm.injective
  exact congrArg Prod.fst h

theorem second_polar_detects {a b : Position side} (zero : nativePolar (dataWidth side) a b = 0) :
    jField a = 0 ∨ jField b = 0 ∨ jField b = jField a := by
  let P := projection (dataWidth side)
  have pure := (embedding_injective (dataWidth side))
    (zero.trans (map_zero (embedding (dataWidth side))).symm)
  change QuarticSecondPolar.secondPolar (P a) (P b) = 0 at pure
  have z := congrArg (fun p : QuarticSecondPolar.Gradient (E (dataWidth side)) => p.2.1) pure
  change QuarticField.cubicPolar (jField a) (jField b) = 0 at z
  by_cases a_zero : jField a = 0
  · exact Or.inl a_zero
  · exact Or.inr ((QuarticField.cubicPolar_kernel a_zero).mp z)

theorem delta_zero_dir {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B] (f : A → B) (x : A) :
    QuarticJointGuards.delta 0 f x = 0 := by
  simp [QuarticJointGuards.delta,QuarticCayley.double]

theorem delta_square {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]
    (f : A → B) (a x : A) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta a f) x = 0 := by
  change QuarticJointGuards.delta a f (x+a) + QuarticJointGuards.delta a f x = 0
  rw [QuarticJointGuards.delta_period a f x,QuarticCayley.double]

theorem pull_delta {A B C : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B] [AddCommGroup C]
    (P : A →ₗ[Bit] B) (f : B → C) (a x : A) :
    QuarticJointGuards.delta a (f ∘ P) x = QuarticJointGuards.delta (P a) f (P x) := by
  change f (P (x+a))+f (P x) = f (P x+P a)+f (P x)
  rw [map_add]

theorem data_double (p : Coefficients (dataWidth side)) (a b x : Position side) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta b (QuarticCanonicalData.profile p)) x =
      QuarticJointGuards.delta (read side a) (QuarticJointGuards.delta (read side b) (gradient p)) (read side x) := by
  have h : QuarticJointGuards.delta b (QuarticCanonicalData.profile p) =
      QuarticJointGuards.delta (read side b) (gradient p) ∘ read side :=
    funext (QuarticCanonicalData.profile_delta p b)
  rw [h,pull_delta]

theorem kills_data_at_second_polar (p : Coefficients (dataWidth side)) (a b x : Position side)
    (vanish : nativePolar (dataWidth side) b a = 0) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta b (QuarticCanonicalData.profile p)) x = 0 := by
  rw [data_double]
  rcases second_polar_detects vanish with bz | az | ab
  · have zero : read side b = 0 := (field_read b).symm.trans ((congrArg readField bz).trans field_zero)
    rw [zero]
    have h : QuarticJointGuards.delta 0 (gradient p) = 0 :=
      funext (delta_zero_dir (gradient p))
    rw [h]
    exact QuarticCayley.double (0 : Data side)
  · have zero : read side a = 0 := (field_read a).symm.trans ((congrArg readField az).trans field_zero)
    rw [zero,delta_zero_dir]
  · have same : read side a = read side b := (field_read a).symm.trans ((congrArg readField ab).trans (field_read b))
    rw [same,delta_square]

theorem double_of_affine {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]
    (f : A → B) (c : B) (L : A →ₗ[Bit] B) (shape : ∀ x, f x = c+L x) (a x : A) :
    QuarticJointGuards.delta a f x = L a := by
  unfold QuarticJointGuards.delta
  rw [shape (x+a),shape x,map_add]
  calc
    _ = L a+(c+c)+(L x+L x) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero]

theorem first_double (a b x : Position side) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta b (firstProfile side)) x = QuarticFirstPolar.polar b a :=
  double_of_affine _ _ (firstPolarMap b) (QuarticNativeCorrection.canonical_difference (mask side) b) a x

theorem second_double (a b x : Position side) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta b (QuarticNativeSecond.profile (dataWidth side))) x =
      nativePolar (dataWidth side) b a :=
  double_of_affine _ _ (nativePolar (dataWidth side) b) (canonical_difference (dataWidth side) b) a x

end RSGPaper.QuarticLocalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticCanonicalResidual

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticLocalProfiles
open QuarticDifferenceDegree
open QuarticProjectedData
open QuarticDataTensor
open QuarticGraphSteps (Channel Factor)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem data_fourth (p : Coefficients (dataWidth side)) (bound : HomogeneousBound p)
    (a b c d x : Position side) :
    Δ a (Δ b (Δ c (Δ d (QuarticCanonicalData.profile p)))) x = 0 := by
  funext i
  have degree : Kills 4 (fun y => gradient p (read side y) i) :=
    kills_precompose 4 (coordinate (gradient p) i) (read side) (coordinate_degree p bound i)
  exact congrFun (degree d c b a) x

theorem data_third (p : Coefficients (dataWidth side)) (bound : HomogeneousBound p) (a b c x : Position side) :
    Δ a (Δ b (Δ c (QuarticCanonicalData.profile p))) x = tensor p (read side a) (read side b) (read side c) := by
  have eq : Δ b (Δ c (QuarticCanonicalData.profile p)) =
      (Δ (read side b) (Δ (read side c) (gradient p))) ∘ read side :=
    funext (data_double p b c)
  rw [eq,pull_delta]
  exact tensor_representation p bound (read side a) (read side b) (read side c) (read side x)

theorem first_third (a b c x : Position side) : Δ a (Δ b (Δ c (firstProfile side))) x = 0 := by
  have eq : Δ b (Δ c (firstProfile side)) = fun _ => QuarticFirstPolar.polar c b :=
    funext (first_double b c)
  rw [eq]
  exact QuarticCayley.double _

theorem second_third (a b c x : Position side) :
    Δ a (Δ b (Δ c (QuarticNativeSecond.profile (dataWidth side)))) x = 0 := by
  have eq : Δ b (Δ c (QuarticNativeSecond.profile (dataWidth side))) =
      fun _ => QuarticSecondCorrection.nativePolar (dataWidth side) c b :=
    funext (second_double b c)
  rw [eq]
  exact QuarticCayley.double _

def scoreRow (a : Pos (posWidth side)) : Data side →ₗ[Bit] Bit :=
  dotLinear (read side ((layout side).position a))

def primarySpace (side : ℕ) : Submodule Bit (Profile (posWidth side) (labWidth side)) :=
  QuarticResidualProfile.space (dataOut side) (quadOut side) ⊓
    QuarticResidualProfile.orthogonal (dataOut side) scoreRow

theorem third_raw (w : Slot side → Bit) (a b c x : Pos (posWidth side)) :
    (layout side).label (delta a (delta b (delta c (primaryProfile w))) x) =
      Δ ((layout side).position a) (Δ ((layout side).position b) (Δ ((layout side).position c) (native w)))
        ((layout side).position x) := by
  have h := congrFun (decode_delta a (delta b (delta c (primaryProfile w)))) ((layout side).position x)
  rw [read_decode] at h
  simpa only [decode_delta,primaryProfile,decode_encode] using h

theorem fourth_raw (w : Slot side → Bit) (a b c d x : Pos (posWidth side)) :
    (layout side).label (delta a (delta b (delta c (delta d (primaryProfile w)))) x) =
      Δ ((layout side).position a) (Δ ((layout side).position b) (Δ ((layout side).position c)
        (Δ ((layout side).position d) (native w)))) ((layout side).position x) := by
  have h := congrFun (decode_delta a (delta b (delta c (delta d (primaryProfile w))))) ((layout side).position x)
  rw [read_decode] at h
  simpa only [decode_delta,primaryProfile,decode_encode] using h

theorem primary_second (w : Slot side → Bit) :
    QuarticDerivatives.secondSpan (primaryProfile w) ≤ primarySpace side := by
  apply le_inf
  · apply QuarticResidualProfile.includes_second
    · intro a b c d x
      have h := congrArg Prod.fst (fourth_raw w a b c d x)
      exact h.trans (data_fourth _ (QuarticSliceRead.canonical_degree w) _ _ _ _ _)
    · intro a b c x
      have h := congrArg Prod.snd (third_raw w a b c x)
      refine h.trans (Prod.ext ?_ ?_)
      · exact first_third _ _ _ _
      · exact second_third _ _ _ _
  · apply QuarticResidualProfile.orthogonal_second
    intro a b c x
    have h := congrArg Prod.fst (third_raw w a b c x)
    change scoreRow a ((layout side).label (delta a (delta b (delta c (primaryProfile w))) x)).1 = 0
    rw [h,scoreRow,dotLinear_read]
    have representations := data_third (QuarticSliceCoefficients.potential w)
      (QuarticSliceRead.canonical_degree w) ((layout side).position a) ((layout side).position b)
      ((layout side).position c) ((layout side).position x)
    change dot (read side ((layout side).position a))
      (Δ ((layout side).position a) (Δ ((layout side).position b) (Δ ((layout side).position c)
        (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w)))) ((layout side).position x)) = 0
    rw [representations]
    exact form_repeated _ (QuarticSliceRead.canonical_degree w) _ _ _

def extraSpace : Submodule Bit (Profile 1 1) :=
  QuarticResidualProfile.space (0 : Lab 1 →ₗ[Bit] Lab 1) LinearMap.id

theorem extra_delta (a x : Pos 1) : delta a (id : Profile 1 1) x = a :=
  QuarticCayley.cancel_twice x a

theorem extra_second : QuarticDerivatives.secondSpan (id : Profile 1 1) ≤ extraSpace := by
  apply QuarticResidualProfile.includes_second
  · intros
    rfl
  · intro a b c x
    have h : delta c (id : Profile 1 1) = fun _ => c := funext (extra_delta c)
    rw [h,QuarticResidualProfile.delta_const,map_zero,Pi.zero_apply,map_zero]

def residual (w : Channel → Slot side → Bit) : QuarticWitnessKernel.Residual (systemProfile w) where
  localSpace
    | .inl _ => primarySpace side
    | .inr _ => extraSpace
  constants := by
    rintro (⟨j,c⟩ | b) v
    · exact ⟨QuarticResidualProfile.constants _ _ v,QuarticResidualProfile.orthogonal_constants _ _ v⟩
    · exact QuarticResidualProfile.constants _ _ v
  stable := by
    rintro (⟨j,c⟩ | b) a f inside
    · exact ⟨QuarticResidualProfile.stable _ _ a f inside.1,QuarticResidualProfile.orthogonal_stable _ _ a f inside.2⟩
    · exact QuarticResidualProfile.stable _ _ a f inside
  second := by
    rintro (⟨j,c⟩ | b)
    · exact primary_second (w j)
    · exact extra_second

end RSGPaper.QuarticCanonicalResidual

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticCayleySupport

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses
open QuarticCayley

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {c : ℕ}
variable (classify : V → Option (Fin c)) (simple : classify 0 = none)

local notation "G" => baseGraph (palette classify simple)

def translationAut (a : V) : GraphAut G :=
  ⟨translation a, colored_base (palette classify simple) (translation_preserves classify simple a)⟩

theorem translation_read (a x : V) : (translationAut classify simple a).val x = a+x := rfl

theorem square (a : V) : translationAut classify simple a * translationAut classify simple a = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact QuarticCayley.cancel_twice a x

theorem edge_from_zero {u v : V} (edge : SimpleGraph.Adj G u v) : SimpleGraph.Adj G 0 (u+v) := by
  obtain ⟨i,h⟩ := edge
  refine ⟨i,?_⟩
  change classify (0+(u+v)) = some i
  rwa [zero_add]

theorem root_edge_valid {a : V} (edge : SimpleGraph.Adj G 0 a) :
    ValidAt G (.inr ⟨s(0,a),edge⟩) (translationAut classify simple a) := by
  apply valid_swap G edge _ (square classify simple a)
  · exact add_zero a
  · exact double a

variable (H : Subgroup (Equiv.Perm V)) (translated : ∀ a : V, translation a ∈ H)

include translated in
theorem root_edge_center {a : V} (edge : SimpleGraph.Adj G 0 a)
    (pointwise : ∀ g : GraphAut G, g.val ∈ H → g.val 0 = 0 → g.val a = a →
      translationAut classify simple a*g = g*translationAut classify simple a)
    (g : GraphAut G) (member : g.val ∈ H) (fixed : edgeImage G g ⟨s(0,a),edge⟩ = ⟨s(0,a),edge⟩) :
    translationAut classify simple a*g = g*translationAut classify simple a := by
  let t := translationAut classify simple a
  rcases setwise G edge g fixed with ⟨zero,atA⟩ | ⟨zero,atA⟩
  · exact pointwise g member zero atA
  · have inside : (t*g).val ∈ H := H.mul_mem (translated a) member
    have x : (t*g).val 0 = 0 := by
      change t.val (g.val 0) = 0
      rw [zero,translation_read,double]
    have y : (t*g).val a = a := by
      change t.val (g.val a) = a
      rw [atA,translation_read,add_zero]
    have comm := pointwise (t*g) inside x y
    apply mul_left_cancel (a := t)
    simpa only [mul_assoc] using comm

include translated in
theorem system [Finite V] (automorphisms : H ≤ GraphAut G) (σ : GraphAut G) (member : σ.val ∈ H)
    (valid : ValidAt G (.inl 0) σ)
    (rootCenter : ∀ g : GraphAut G, g.val ∈ H → g.val 0 = 0 → σ*g = g*σ)
    (edgeCenter : ∀ a : V, SimpleGraph.Adj G 0 a → ∀ g : GraphAut G, g.val ∈ H → g.val 0 = 0 → g.val a = a →
      translationAut classify simple a*g = g*translationAut classify simple a) :
    ∃ system : IdxType G .full → GraphAut G, IsSystem G .full system ∧
      ∀ i, (system i).val ∈ H := by
  have criterion : CentralWitnessCriterion G .full H := by
    intro a
    rcases a with u | e
    · let before := translationAut classify simple u
      have img : actK G .full before (.inl u) = .inl 0 := by
        exact congrArg Sum.inl (double u)
      refine ⟨before,translated u,?_⟩
      rw [img]
      exact ⟨σ,member,valid,fun g mem fixed => rootCenter g mem (Sum.inl.inj fixed)⟩
    · obtain ⟨⟨u,v⟩,edge⟩ := e
      let before := translationAut classify simple u
      let w := u+v
      have rootEdge := edge_from_zero classify simple edge
      let e' : SimpleGraph.edgeSet G := ⟨s(0,w),rootEdge⟩
      have repr : edgeImage G before ⟨s(u,v),edge⟩ = e' := by
        apply Subtype.ext
        change s(u+u,u+v) = s(0,w)
        rw [double]
      have img : actK G .full before (.inr ⟨s(u,v),edge⟩) = .inr e' := congrArg Sum.inr repr
      refine ⟨before,translated u,?_⟩
      rw [img]
      refine ⟨translationAut classify simple w,translated w,root_edge_valid classify simple rootEdge,?_⟩
      intro g inH fixed
      exact root_edge_center classify simple H translated rootEdge (edgeCenter w rootEdge) g inH
        (Sum.inr.inj fixed)
  obtain ⟨systems,works,supports⟩ := ((thm_3_2_supporting_subgroup_criterion G .full).1 H automorphisms).mpr criterion
  exact ⟨systems,works,supports.1⟩

end RSGPaper.QuarticCayleySupport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticLocalStabilizer

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticLocalProfiles
open QuarticFirstPolar
open QuarticGuardRows
open QuarticCanonicalProfiles

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem delta_smul {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B] (t : Bit) (f : A → B) (a x : A) :
    Δ a (t•f) x = t•Δ a f x := by
  simp only [QuarticJointGuards.delta,Pi.smul_apply,smul_add]

theorem delta_expression (w : Slot side → Bit) (ε : Bit) (a b x : Position side) (h : Position side → Label side) :
    Δ a (expression w ε b h) x =
      ε•Δ a (native w) x + Δ a (Δ b (native w)) x + Δ a h x := by
  unfold expression
  rw [QuarticAffineDifference.adding,QuarticAffineDifference.adding,delta_smul]

theorem polar_symm (a b : Position side) : polar a b = polar b a := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change (s•y+t•v,s•x+t•u,dot u y+dot x v) = (t•v+s•y,t•u+s•x,dot x v+dot u y)
  exact Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) (add_comm _ _))

theorem epsilon_zero (w : Slot side → Bit) (a b : Position side) (h : Position side → Label side)
    (residual : Residual h) (fixes : Δ a (expression w 0 b h) 0 = 0) (x : Position side) :
    Δ a (expression w 0 b h) x = 0 := by
  have fixed_quads := congrArg (fun y : Label side => y.2) fixes
  rw [delta_expression,zero_smul,zero_add] at fixed_quads
  change (Δ a (Δ b (firstProfile side)) 0,Δ a (Δ b (QuarticNativeSecond.profile (dataWidth side))) 0) +
    (Δ a h 0).2 = 0 at fixed_quads
  rw [first_double,second_double,residual.quadratic,add_zero] at fixed_quads
  have first : polar b a = 0 := congrArg Prod.fst fixed_quads
  have second : QuarticSecondCorrection.nativePolar (dataWidth side) b a = 0 := congrArg Prod.snd fixed_quads
  have fixed_data := congrArg (fun y : Label side => y.1) fixes
  rw [delta_expression,zero_smul,zero_add] at fixed_data
  change Δ a (Δ b (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w))) 0+(Δ a h 0).1 = 0 at fixed_data
  rw [kills_data_at_second_polar _ a b 0 second,zero_add] at fixed_data
  rw [delta_expression,zero_smul,zero_add]
  apply Prod.ext
  · change Δ a (Δ b (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w))) x+(Δ a h x).1 = 0
    rw [kills_data_at_second_polar _ a b x second,residual.constantData a x,fixed_data,add_zero]
  · change (Δ a (Δ b (firstProfile side)) x,Δ a (Δ b (QuarticNativeSecond.profile (dataWidth side))) x) +
      (Δ a h x).2 = 0
    rw [first_double,second_double,first,second,residual.quadratic,add_zero]
    rfl

theorem geometry_epsilon (w : Slot side → Bit) (ε : Bit) (a b : Position side)
    (h : Position side → Label side) (residual : Residual h)
    (geometry : a ∈ QuarticDirectionSpan.geometry) (fixes : Δ a (expression w ε b h) 0 = 0) : ε = 0 := by
  have fixed := congrArg (fun y : Label side => y.2.1) fixes
  rw [delta_expression] at fixed
  change ε•Δ a (firstProfile side) 0+Δ a (Δ b (firstProfile side)) 0+(Δ a h 0).2.1 = 0 at fixed
  have vanish : (Δ a h 0).2.1 = 0 := congrArg Prod.fst (residual.quadratic a 0)
  have origin : firstProfile side 0 = 0 := QuarticNativeCorrection.profile_origin (mask side)
  rw [QuarticJointGuards.delta_zero a _ origin,first_double,vanish,
    add_zero,polar_symm b a] at fixed
  have pairing_eq := congrArg (QuarticPrimaryLayout.pairingRow a) fixed
  rw [map_add,map_smul,map_zero] at pairing_eq
  change ε*pairing a (firstProfile side a)+pairing a (polar a b)=0 at pairing_eq
  have geometry_value : pairing a (firstProfile side a) = 1 :=
    QuarticMask.geometry_with_mask (keepFirst side) a geometry
  rw [geometry_value,
    QuarticNativeCorrection.polar_annihilates,add_zero,mul_one] at pairing_eq
  exact pairing_eq

end RSGPaper.QuarticLocalStabilizer

end

section

set_option autoImplicit false
set_option maxHeartbeats 1840000

noncomputable section

namespace RSGPaper.QuarticRawStabilizer

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticCanonicalResidual
open QuarticLocalStabilizer

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem raw_to_native (f : Profile (posWidth side) (labWidth side)) (a x : Pos (posWidth side)) :
    (layout side).label (delta a f x) =
      Δ ((layout side).position a) (decode f) ((layout side).position x) := by
  have h := congrFun (decode_delta a f) ((layout side).position x)
  rwa [read_decode] at h

theorem native_to_raw (f : Profile (posWidth side) (labWidth side)) (a x : Position side) :
    Δ a (decode f) x =
      (layout side).label (delta ((layout side).position.symm a) f ((layout side).position.symm x)) := by
  have h := raw_to_native f ((layout side).position.symm a) ((layout side).position.symm x)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem native_residual (h : Profile (posWidth side) (labWidth side))
    (belongs : h ∈ primarySpace side) : Residual (decode h) := by
  obtain ⟨degree,score⟩ := belongs
  constructor
  · intro a x
    rw [native_to_raw]
    exact (show QuarticResidualProfile.conditions (dataOut side) (quadOut side) h from degree).2 _ _
  · intro a x
    rw [native_to_raw,native_to_raw,map_zero]
    exact QuarticResidualProfile.data_constant (dataOut side) (quadOut side) h degree _ _
  · intro a x
    rw [native_to_raw]
    have tested := score ((layout side).position.symm a) ((layout side).position.symm x)
    change dotLinear (QuarticProjectedData.read side ((layout side).position ((layout side).position.symm a)))
      ((layout side).label (delta ((layout side).position.symm a) h ((layout side).position.symm x))).1 = 0 at tested
    rw [LinearEquiv.apply_symm_apply,dotLinear_read] at tested
    exact tested

theorem decode_expression (w : Slot side → Bit) (ε : Bit) (b : Pos (posWidth side))
    (h : Profile (posWidth side) (labWidth side)) :
    decode (ε•primaryProfile w + delta b (primaryProfile w)+h) =
      expression w ε ((layout side).position b) (decode h) := by
  have base : decode (primaryProfile w) = native w := decode_encode _
  have inner := decode_delta b (primaryProfile w)
  rw [base] at inner
  funext x
  change (layout side).label
      (ε•primaryProfile w ((layout side).position.symm x) +
        delta b (primaryProfile w) ((layout side).position.symm x) + h ((layout side).position.symm x)) =
    ε•native w x+Δ ((layout side).position b) (native w) x+decode h x
  rw [map_add,map_add,map_smul]
  change ε•decode (primaryProfile w) x+decode (delta b (primaryProfile w)) x+decode h x = _
  rw [base,inner]

theorem fixes_native (f : Profile (posWidth side) (labWidth side)) (a : Pos (posWidth side))
    (zero : delta a f 0 = 0) :
    Δ ((layout side).position a) (decode f) 0 = 0 := by
  have h := raw_to_native f a 0
  rw [zero,map_zero,map_zero] at h
  exact h.symm

theorem commuting_at_primary (w : Slot side → Bit) (a b : Pos (posWidth side))
    (h : Profile (posWidth side) (labWidth side)) (inside : h ∈ primarySpace side)
    (fixes : delta a ((0 : Bit)•primaryProfile w+delta b (primaryProfile w)+h) 0 = 0)
    (x : Pos (posWidth side)) :
    delta a ((0 : Bit)•primaryProfile w+delta b (primaryProfile w)+h) x = 0 := by
  let f := (0 : Bit)•primaryProfile w+delta b (primaryProfile w)+h
  have fix := fixes_native f a fixes
  have repr : decode f = expression w 0 ((layout side).position b) (decode h) := decode_expression w 0 b h
  have processed := raw_to_native f a x
  rw [repr] at fix processed
  apply (layout side).label.injective
  rw [map_zero]
  exact processed.trans (epsilon_zero w _ _ _ (native_residual h inside) fix _)

theorem extra_derivative (a b x : Pos 1) (h : Profile 1 1)
    (inside : h ∈ extraSpace) (ε : Bit) :
    delta a (ε•(id : Profile 1 1)+delta b (id : Profile 1 1)+h) x = ε•a := by
  have const : delta b (id : Profile 1 1) = fun _ => b := funext (extra_delta b)
  have no : delta a h x = 0 :=
    (show QuarticResidualProfile.conditions (0 : Lab 1 →ₗ[Bit] Lab 1) LinearMap.id h from inside).2 a x
  rw [map_add,map_add,map_smul,const,QuarticResidualProfile.delta_const,
    Pi.add_apply,Pi.add_apply,Pi.smul_apply,extra_delta,Pi.zero_apply,no,add_zero,add_zero]

end RSGPaper.QuarticRawStabilizer

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticSufficiency

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticCanonicalWitness
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticRootAction
open QuarticRawStabilizer
open QuarticCanonicalResidual
open QuarticStepUniqueness (compares_marker guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses

variable {side : ℕ}

abbrev PositionsAt (side : ℕ) := Positions (fun _ => posWidth side)

abbrev ProfilesAt (side : ℕ) := Profiles (fun _ => posWidth side) (fun _ => labWidth side)

def Representation (w : Channel → Slot side → Bit) (ε : Bit) (f : ProfilesAt side) : Prop :=
  ∀ i, ∃ b : Pos (width (fun _ => posWidth side) i), ∃ h ∈ (residual w).localSpace i,
    f i = ε•systemProfile w i+delta b (systemProfile w i)+h

theorem extra_forces_zero (w : Channel → Slot side → Bit) (ε : Bit) (f : ProfilesAt side)
    (rep : Representation w ε f) (i : Bool) (p : PositionsAt side)
    (moves : p (.inr i) = 1) (fixed : delta (p (.inr i)) (f (.inr i)) 0 = 0) : ε = 0 := by
  obtain ⟨b,h,inside,shape⟩ := rep (.inr i)
  have yes : h ∈ extraSpace := inside
  rw [shape] at fixed
  have expression : delta (p (.inr i)) (ε•(id : Profile 1 1)+delta b (id : Profile 1 1)+h) 0 = 0 := fixed
  rw [extra_derivative _ b 0 h yes ε,moves] at expression
  have coord := congrFun expression (0 : Fin 1)
  simpa only [Pi.smul_apply,Pi.one_apply,Pi.zero_apply,smul_eq_mul,mul_one] using coord

theorem epsilon_from_edge (clauses : List (Clause side)) (w : Channel → Slot side → Bit)
    (sat : Satisfies clauses w) (ε : Bit) (f : ProfilesAt side) (rep : Representation w ε f)
    (p : PositionsAt side) (s : Step (fun _ => posWidth side))
    (valid : Valid (QuarticGuardTable.rules clauses) s)
    (position_eq : p = position (QuarticGuardTable.rules clauses) s)
    (fixed : ∀ i, delta (p i) (f i) 0 = 0) : ε = 0 := by
  cases s with
  | binary i =>
    apply extra_forces_zero w ε f rep i p _ (fixed (.inr i))
    rw [position_eq]
    exact binary_at i
  | comparison j a =>
    apply extra_forces_zero w ε f rep false p _ (fixed marker)
    rw [position_eq]
    exact compares_marker j a
  | guard j copy a =>
    apply extra_forces_zero w ε f rep false p _ (fixed marker)
    rw [position_eq]
    exact guards_marker _ j copy a
  | primary j copy a =>
    have belongs : (layout side).position a ∈ QuarticDirectionSpan.geometry := valid
    have peq : p (primary j copy) = a := by
      rw [position_eq]
      exact primary_at (d := fun _ => posWidth side) j copy a
    obtain ⟨b,h,inside,shape⟩ := rep (primary j copy)
    have yes : h ∈ primarySpace side := inside
    have decoded := fixes_native (f (primary j copy)) (p (primary j copy)) (fixed (primary j copy))
    have defn : f (primary j copy) = ε•primaryProfile (w j)+delta b (primaryProfile (w j))+h := shape
    rw [peq,defn,decode_expression] at decoded
    exact QuarticLocalStabilizer.geometry_epsilon (w j) ε _ _ _ (native_residual h yes) belongs decoded
  | clause v =>
    obtain ⟨c,in_clauses,equal⟩ : ∃ c ∈ clauses, v = clauseDirections c := valid
    obtain ⟨j,slot,sign,is_at,one⟩ := sat c in_clauses
    have peq : p (primary j false) = v j := by
      rw [position_eq]
      rfl
    obtain ⟨b,h,inside,shape⟩ := rep (primary j false)
    have yes : h ∈ primarySpace side := inside
    have decoded := fixes_native (f (primary j false)) (p (primary j false)) (fixed (primary j false))
    have defn : f (primary j false) = ε•primaryProfile (w j)+delta b (primaryProfile (w j))+h := shape
    rw [peq,equal,defn,decode_expression,clauseDirections,LinearEquiv.apply_symm_apply,is_at] at decoded
    exact QuarticLocalStabilizer.clause_epsilon (w j) ε slot sign _ _ (native_residual h yes) one decoded

theorem vanishes_everywhere (w : Channel → Slot side → Bit) (f : ProfilesAt side)
    (rep : Representation w 0 f) (p : PositionsAt side) (fixed : ∀ i, delta (p i) (f i) 0 = 0) :
    ∀ i x, delta (p i) (f i) x = 0 := by
  intro i x
  obtain ⟨b,h,inside,rfl_f⟩ := rep i
  have at_zero := fixed i
  rcases i with ⟨j,copy⟩ | i
  · have normal : f (primary j copy) = (0 : Bit)•primaryProfile (w j)+delta b (primaryProfile (w j))+h := rfl_f
    rw [normal] at at_zero ⊢
    exact commuting_at_primary (w j) _ b h inside at_zero x
  · have normal : f (.inr i) = (0 : Bit)•(id : Profile 1 1)+delta b (id : Profile 1 1)+h := rfl_f
    rw [normal,extra_derivative _ b x h inside,zero_smul]

theorem translation_commutes (f : ProfilesAt side) (v : VertexAt side)
    (vanishes : ∀ i x, delta (v.1 i) (f i) x = 0) :
    QuarticCayley.translation v * pureAut f = pureAut f * QuarticCayley.translation v := by
  apply Equiv.ext
  intro q
  apply Prod.ext
  · rfl
  · funext i
    have zero := vanishes i (q.1 i)
    change f i (q.1 i)+f i (q.1 i+v.1 i) = 0 at zero
    have unchanged : f i (q.1 i) = f i (q.1 i+v.1 i) :=
      add_right_cancel (zero.trans (QuarticCayley.double _).symm)
    change v.2 i+(q.2 i+f i (q.1 i)) = v.2 i+q.2 i+f i (v.1 i+q.1 i)
    rw [add_assoc,add_comm (v.1 i),← unchanged]

theorem satisfiable_has_system (clauses : List (Clause side)) (w : Channel → Slot side → Bit)
    (sat : Satisfies clauses w) :
    let B := palette (QuarticGuardTable.rules clauses)
    let G := baseGraph B
    ∃ witness : IdxType G .full → GraphAut G, IsSystem G .full witness ∧ ∀ i, (witness i).val ∈ colored B := by
  let R := QuarticGuardTable.rules clauses
  let B := palette R
  let G := baseGraph B
  let H := QuarticWitnessKernel.support (residual w) ⊓ colored B
  let reverser (v : VertexAt side) : GraphAut G :=
    QuarticCayleySupport.translationAut (classify R) (classify_zero R) v
  have translated (v : VertexAt side) : QuarticCayley.translation v ∈ H :=
    ⟨QuarticWitnessKernel.contains_translation (residual w) v,
      QuarticCayley.translation_preserves (classify R) (classify_zero R) v⟩
  have all_aut : H ≤ GraphAut G := fun _ h => colored_base B h.2
  have active : NonemptyClauses clauses := by
    intro c inside
    obtain ⟨j,slot,sign,equal,_⟩ := sat c inside
    exact ⟨j,slot,sign,equal⟩
  obtain ⟨s,root,root_color,valid⟩ := vertex_witness clauses active w
  have s_in : s.val ∈ H := ⟨root.symm ▸ QuarticWitnessKernel.contains_root (residual w),root_color⟩
  have root_center (g : GraphAut G) (inside : g.val ∈ H) (fixes : g.val 0 = 0) : s*g = g*s := by
    obtain ⟨f,_,repr⟩ := QuarticWitnessKernel.at_root (residual w) g.val inside.1 fixes
    apply Subtype.ext
    change s.val*g.val = g.val*s.val
    rw [root,repr,← QuarticGenerators.pure_add,← QuarticGenerators.pure_add,add_comm]
  have edge_center (v : VertexAt side) (edge : G.Adj 0 v) (g : GraphAut G) (inside : g.val ∈ H)
      (fixes0 : g.val 0 = 0) (fixesV : g.val v = v) :
      reverser v*g = g*reverser v := by
    obtain ⟨f,allowed,repr⟩ := QuarticWitnessKernel.at_root (residual w) g.val inside.1 fixes0
    have point (q : VertexAt side) (eq : g.val q = q) (i : Factor) : f i (q.1 i) = 0 := by
      have h := congrArg (fun p : VertexAt side => p.2 i) eq
      rw [repr] at h
      change q.2 i+f i (q.1 i) = q.2 i at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    have fixed (i : Factor) : delta (v.1 i) (f i) 0 = 0 := by
      have at_origin : f i 0 = 0 := point 0 fixes0 i
      change f i 0+f i (0+v.1 i) = 0
      rw [zero_add,at_origin,point v fixesV i,add_zero]
    have nonempty : rawColor R v ≠ none := by
      obtain ⟨i,here⟩ := edge
      change classify R (0+v) = some i at here
      rw [zero_add] at here
      intro h
      simp [classify,h] at here
    obtain ⟨step,fit⟩ := (raw_exists R v).mp nonempty
    obtain ⟨ε,h⟩ := QuarticWitnessKernel.representation (residual w) f allowed
    have is_rep : Representation w ε f := h
    have zero : ε = 0 := epsilon_from_edge clauses w sat ε f is_rep v.1 step fit.1 fit.2.1.symm fixed
    have vanish := vanishes_everywhere w f (zero ▸ is_rep) v.1 fixed
    apply Subtype.ext
    change QuarticCayley.translation v * g.val = g.val * QuarticCayley.translation v
    rw [repr]
    exact translation_commutes f v vanish
  obtain ⟨witness,system,supports⟩ := QuarticCayleySupport.system (classify R) (classify_zero R) H translated all_aut
    s s_in valid root_center edge_center
  exact ⟨witness,system,fun i => (supports i).2⟩

end RSGPaper.QuarticSufficiency

end

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side))
  (w : RSGPaper.QuarticGraphSteps.Channel → RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
  RSGPaper.QuarticSufficiency.Satisfies clauses w →
    have B := RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses);
    have G := RSGPaper.ColorRemovalAutomorphisms.baseGraph B;
    ∃ witness,
      RSGPaper.IsSystem G RSGPaper.IndexKind.full witness ∧
        ∀ (i : RSGPaper.IdxType G RSGPaper.IndexKind.full), ↑(witness i) ∈ RSGPaper.ColorRemovalAction.colored B := RSGPaper.QuarticSufficiency.satisfiable_has_system
#print axioms solution
