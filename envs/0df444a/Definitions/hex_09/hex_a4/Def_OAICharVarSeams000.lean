-- Prove2me | Definitions.hex_09.hex_a4.Def_OAICharVarSeams000
-- name    : OAICharVarSeams000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:22:36.858254+00:00
-- url     : https://prove2.me/theorems/09a4e396-6fcf-53bf-8855-c3af53a8eced
-- title:
--   Definitions for OpenAI's character-variety seam challenge (family 027), part 000: Foundation.CutCircleIndex, Foundation.Flags, Foundation.MatrixExpressions and 41 more modules
-- statement:
--   Part of the definitions that the statement `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` reaches, with the lemmas and instances those definitions need, cut by the prove2.me carver from a port of OpenAI's modules under `lean/OAI/AlgebraicGeometry/CharacterVarieties/` (openai/math, result family 027, commit 3344da5). The code is OpenAI's, unchanged except that four uses of the newer core lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` are written `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, and two `simp` calls in `twoFlagGrid_spans` are given `iSup_of_empty` (where these occur in this bundle).
--
--   OpenAI modules drawn from: Foundation.CutCircleIndex, Foundation.Flags, Foundation.MatrixExpressions, Foundation.Incidence, Foundation.SurfacePresentation, Foundation.BoundaryCycles, Foundation.PortPatches, Foundation.FlagGalleries, Foundation.ComplementaryPatches, Foundation.RoutedFamilies, Cutting.FreshGallery, Foundation.VertexFrames, Cutting.AtomicFrames, Cutting.AtomicGallery, Cutting.Grafting, Cutting.StripForest, Cutting.DoubledStrips, Cutting.PortSurgery, Cutting.StripFacets, Cutting.BoundarySurgery, Cutting.GraftCircuits, Foundation.SplitFlags, Foundation.BoundaryFrames, Foundation.SurfaceSurgery, Foundation.BoundaryBands, Foundation.BandCycles, Foundation.VertexGauge, Foundation.GeneratorGauge, Cutting.RefinedDiagram, Cutting.BoundaryEnumeration, Cutting.GraftValues, Foundation.BandIncidence, Foundation.BandCutTopology, Foundation.BandCut, Frames.GradeMaps, Frames.Graded, Frames.BandBases, Frames.BandGauges, Frames.CutFrames, Frames.NamedSeams, Seams.CutWords, Seams.Handles, Seams.InverseSolution, Seams.ProducedDiagram.
--
--   Definitions and structures declared (511), the first 60 in file order: `extra`, `count`, `Label`, `selected`, `oldPart`, `enumeration`, `coordinatePrefix`, `coordinateGrade`, `framedPrefix`, `framedGrade`, `SameFramedFlag`, `matrixUnitEquiv`, `blockIndex`, `blockUnit`, `mapUnit`, `Term`, `Term.eval`, `Data`, `Holds`, `Solution`, `Side`, `Germ`, `positive`, `start`, `finish`, `Corners`, `boundaryNext`, `VertexTable`, `passage`, `Passage`, `permutation`, `table`, `SplitPort`, `splitChild`, `splitMate`, `splitEndpoint`, `split`, `reverse`, `splitPortEquiv`, `Kind`, `Kind.table`, `LocalEnd`, `localMate`, `VertexAssembly`, `corners`, `Kind.arity`, `unitFin`, `beforeEnum`, `afterEnum`, `Kind.childEnumeration`, `LocalPort`, `PortAssembly`, `childEquiv`, `localBundleEquiv`, `bundleGermEquiv`, `realize`, `vertexAssembly`, `Diagram`, `seamDim`, `childDim`, ....
--
--   It also holds 648 lemma(s) and 12 instance(s) that these or later definitions need.
--
--   Imports the bundles none (Mathlib only); imported by Def_OAICharVarSeams001, Def_OAICharVarSeams002, Def_OAICharVarSeams003, Def_OAICharVarSeams004, Def_OAICharVarSeams010.
--
--   Source: OpenAI's openai/math, result family 027; accompanying preprint OpenAI, "Integral points on character varieties of curves" (September 25, 2026), [PDF](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf).
-- source:
--   OpenAI, "Integral points on character varieties of curves" (preprint, September 25, 2026), https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; openai/math (https://github.com/openai/math), result family 027, comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CharacterVarietiesAllSeamsSupport.lean, Apache License 2.0

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.ModularLattice
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_CutCircleIndex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical

namespace IntegralCharacterVarieties.CutCircleIndex
open scoped Classical
variable {F G : Type} (n : F → ℕ) (p : F)
def extra (f : F) : ℕ := if f=p then 1 else 0
def count : F ⊕ G → ℕ := Sum.elim (fun f => n f+extra p f) (fun _ => 1)
abbrev Label := ((f : F) × Fin (n f)) ⊕ (Unit ⊕ G)
def selected : ((f : F) × Fin (extra p f)) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨p,⟨0,by simp [extra]⟩⟩
  left_inv := by
    rintro ⟨f,i⟩
    have h : f=p := by
      by_contra hn
      have hi := i.isLt
      simp [extra,hn] at hi
    subst f
    have he : (⟨0,by simp [extra]⟩ : Fin (extra p p))=i := by
      apply Fin.ext
      have hi := i.isLt
      have hh : extra p p=1 := by simp [extra]
      have hz : i.val < 1 := lt_of_lt_of_le hi hh.le
      change 0=i.val
      omega
    exact congrArg (fun j : Fin (extra p p) => (⟨p,j⟩ : (f : F) × Fin (extra p f))) he
  right_inv _ := rfl

def oldPart : ((f : F) × Fin (n f+extra p f)) ≃ (((f : F) × Fin (n f)) ⊕ Unit) :=
  (Equiv.sigmaCongrRight (fun _ => finSumFinEquiv.symm)).trans
    ((Equiv.sigmaSumDistrib (fun f => Fin (n f)) (fun f => Fin (extra p f))).trans
      (Equiv.sumCongr (Equiv.refl _) (selected p)))

/-- Indexed boundary order: all old circles remain in their old order, the single mirror circle is appended at the selected parent, and every newly created strip disk has exactly one boundary. -/
def enumeration : ((f : F ⊕ G) × Fin (count (G:=G) n p f)) ≃ Label (G:=G) n :=
  (Equiv.sumSigmaDistrib (fun f => Fin (count n p f))).trans
    ((Equiv.sumCongr (oldPart n p) (Equiv.sigmaUnique G (fun _ => Fin 1))).trans
      (Equiv.sumAssoc _ _ _))
lemma enumeration_old (f : F) (i : Fin (n f)) :
    enumeration (G:=G) n p ⟨.inl f,i.castAdd (extra p f)⟩=.inl ⟨f,i⟩ := by
  change (Equiv.sumAssoc _ _ _) (.inl (oldPart n p ⟨f,i.castAdd (extra p f)⟩))=_
  simp only [oldPart,Equiv.trans_apply,Equiv.sigmaCongrRight_apply,
    finSumFinEquiv_symm_apply_castAdd]
  rfl
lemma enumeration_mirror :
    enumeration (G:=G) n p ⟨.inl p,⟨n p,by simp [count,extra]⟩⟩=.inr (.inl ()) := by
  change (Equiv.sumAssoc _ _ _) (.inl (oldPart n p ⟨p,⟨n p,_⟩⟩))=_
  have he : (⟨n p,by simp [extra]⟩ : Fin (n p+extra p p))=Fin.natAdd (n p) ⟨0,by simp [extra]⟩ := rfl
  rw [he]
  simp only [oldPart,Equiv.trans_apply,Equiv.sigmaCongrRight_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl
lemma enumeration_fresh (g : G) :
    enumeration n p ⟨.inr g,⟨0,by exact Nat.zero_lt_one⟩⟩=.inr (.inr g) := rfl
end IntegralCharacterVarieties.CutCircleIndex

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_Flags
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Split flags and their matrix equations, following *Integral points on character varieties of curves*. -/

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties
open scoped Classical Matrix

/-- The coordinate prefix attached to a split finite filtration. -/
def coordinatePrefix (R : Type*) [CommRing R] {α : Type*}
    (a : α → ℕ) (k : ℕ) : Submodule R (α → R) where
  carrier := {u | ∀ t, k ≤ a t → u t = 0}
  add_mem' hu hv t ht := by simp [hu t ht,hv t ht]
  zero_mem' t ht := rfl
  smul_mem' r u hu t ht := by simp [hu t ht]

def coordinateGrade (R : Type*) [CommRing R] {α : Type*}
    (a : α → ℕ) (k : ℕ) : (α → R) →ₗ[R] ({t // a t = k} → R) where
  toFun u t := u t.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


end IntegralCharacterVarieties
namespace IntegralCharacterVarieties
open scoped Classical
variable {R : Type*} [CommRing R] {α : Type*} (a : α → ℕ)

lemma prefix_zero_eq_bot : coordinatePrefix R a 0=⊥ := by
  ext v
  constructor
  · intro hv
    change v=0
    ext i
    exact hv i (Nat.zero_le _)
  · intro hv
    have hv0 : v=0 := hv
    subst v
    exact (coordinatePrefix R a 0).zero_mem

lemma prefix_mono {k l : ℕ} (hkl : k ≤ l) :
    coordinatePrefix R a k ≤ coordinatePrefix R a l := by
  intro v hv i hi
  exact hv i (hkl.trans hi)

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- A freely split flag with its named quotient identifications. -/
def framedPrefix (e : (α → R) ≃ₗ[R] V) (k : ℕ) : Submodule R V :=
  (coordinatePrefix R a k).map e.toLinearMap

def framedGrade (e : (α → R) ≃ₗ[R] V) (k : ℕ) : V →ₗ[R] ({i // a i=k} → R) :=
  (coordinateGrade R a k).comp e.symm.toLinearMap

/-- Equality includes the quotient maps, not just the underlying flag. -/
def SameFramedFlag (e f : (α → R) ≃ₗ[R] V) : Prop :=
  (∀ k, framedPrefix a e k=framedPrefix a f k) ∧
  ∀ k v, v ∈ framedPrefix a e (k+1) → framedGrade a e k v=framedGrade a f k v

end IntegralCharacterVarieties
namespace IntegralCharacterVarieties.HomTransport
open scoped Classical Matrix
variable {R : Type*} [CommRing R] {α β : Type*}
variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Linear equivalence defined by a transport and its inverse. -/
def matrixUnitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι R)ˣ) : (ι → R) ≃ₗ[R] (ι → R) where
  toLinearMap := Matrix.toLin' (U : Matrix ι ι R)
  invFun := fun v => (↑U⁻¹ : Matrix ι ι R) *ᵥ v
  left_inv v := by
    change (↑U⁻¹ : Matrix ι ι R) *ᵥ ((U : Matrix ι ι R) *ᵥ v)=v
    rw [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
  right_inv v := by
    change (U : Matrix ι ι R) *ᵥ ((↑U⁻¹ : Matrix ι ι R) *ᵥ v)=v
    rw [Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]

end IntegralCharacterVarieties.HomTransport
open scoped Classical Matrix

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_MatrixExpressions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixExpression
open scoped Classical Matrix
variable {R : Type*} [CommRing R]

/-- Fixed coordinate identification for a rank sum. The choice is retained uniformly throughout the finite incidence presentation. -/
def blockIndex {k : ℕ} (d : Fin k → ℕ) : Fin (∑ j, d j) ≃ ((j : Fin k) × Fin (d j)) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).symm

/-- Direct-sum transport, with all summand indices retained. -/
def blockUnit {k : ℕ} (d : Fin k → ℕ) (g : (j : Fin k) → (Matrix (Fin (d j)) (Fin (d j)) R)ˣ) :
    (Matrix (Fin (∑ j, d j)) (Fin (∑ j, d j)) R)ˣ where
  val := (Matrix.blockDiagonal' (fun j => (g j : Matrix _ _ R))).submatrix (blockIndex d) (blockIndex d)
  inv := (Matrix.blockDiagonal' (fun j => (↑(g j)⁻¹ : Matrix _ _ R))).submatrix (blockIndex d) (blockIndex d)
  val_inv := by
    rw [Matrix.submatrix_mul_equiv]
    rw [← Matrix.blockDiagonal'_mul]
    simp only [Units.mul_inv]
    change (Matrix.blockDiagonal' (1 : (j : Fin k) → Matrix (Fin (d j)) (Fin (d j)) R)).submatrix
      (blockIndex d) (blockIndex d) = 1
    rw [Matrix.blockDiagonal'_one]
    exact Matrix.submatrix_one_equiv _
  inv_val := by
    rw [Matrix.submatrix_mul_equiv]
    rw [← Matrix.blockDiagonal'_mul]
    simp only [Units.inv_mul]
    change (Matrix.blockDiagonal' (1 : (j : Fin k) → Matrix (Fin (d j)) (Fin (d j)) R)).submatrix
      (blockIndex d) (blockIndex d) = 1
    rw [Matrix.blockDiagonal'_one]
    exact Matrix.submatrix_one_equiv _

/-- Ring change on an GL transport. -/
def mapUnit {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) R)ˣ) : (Matrix (Fin n) (Fin n) S)ˣ :=
  Units.map (RingHom.mapMatrix φ).toMonoidHom g

@[simp] lemma mapUnit_val {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) R)ˣ) :
    (mapUnit φ g : Matrix (Fin n) (Fin n) S)=(g : Matrix (Fin n) (Fin n) R).map φ := rfl

variable (R) (E : Type*) (rank : E → ℕ)

/-- Concrete words used at seams, corners, coarsened swaps, split vertices and surface relations. A block is an direct sum, not an abstract map between unnamed quotient modules. All inverses are the preserved GL inverse variables. -/
inductive Term : ℕ → Type _
  | generator (e : E) : Term (rank e)
  | constant {n : ℕ} (g : (Matrix (Fin n) (Fin n) R)ˣ) : Term n
  | mul {n : ℕ} (x y : Term n) : Term n
  | inv {n : ℕ} (x : Term n) : Term n
  | block {k : ℕ} (d : Fin k → ℕ) (x : (j : Fin k) → Term (d j)) : Term (∑ j, d j)

variable {R E rank}

def Term.eval {S : Type*} [CommRing S] (φ : R →+* S)
    (g : (e : E) → (Matrix (Fin (rank e)) (Fin (rank e)) S)ˣ) :
    {n : ℕ} → Term R E rank n → (Matrix (Fin n) (Fin n) S)ˣ
  | _, .generator e => g e
  | _, .constant h => mapUnit φ h
  | _, .mul x y => x.eval φ g * y.eval φ g
  | _, .inv x => (x.eval φ g)⁻¹
  | _, .block d x => blockUnit d (fun j => (x j).eval φ g)

end IntegralCharacterVarieties.MatrixExpression
namespace IntegralCharacterVarieties.FlagCircuit
open scoped Classical Matrix
open MatrixExpression HomTransport
variable (R : Type*) [CommRing R] (E : Type*) (rank : E → ℕ) (J : Type*)

/-- An incidence constraint compares transported flags with their named quotients. Constant grade zero imposes full equality (e.g. a surface relation). Coarsening the grade imposes the unchanged direct-sum block at an interchange. -/
structure Data where
  dim : J → ℕ
  grade : (j : J) → Fin (dim j) → ℕ
  left : (j : J) → Term R E rank (dim j)
  right : (j : J) → Term R E rank (dim j)

namespace Data
variable {R E rank J} (D : Data R E rank J)

variable {S : Type*} [CommRing S] [Algebra R S]

/-- Geometric meaning, including the grade identifications, not just ranks or underlying flag subspaces. It is meaningful over full integer rings as well. -/
def Holds (g : (e : E) → (Matrix (Fin (rank e)) (Fin (rank e)) S)ˣ) : Prop :=
  ∀ j, SameFramedFlag (D.grade j)
    (matrixUnitEquiv ((D.left j).eval (algebraMap R S) g))
    (matrixUnitEquiv ((D.right j).eval (algebraMap R S) g))

abbrev Solution (S : Type*) [CommRing S] [Algebra R S] :=
  {g : (e : E) → (Matrix (Fin (rank e)) (Fin (rank e)) S)ˣ // D.Holds g}

end Data
end IntegralCharacterVarieties.FlagCircuit


open scoped Classical

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_Incidence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.OccurrenceIncidence

/-- A side is an occurrence, not a facet: `none` denotes the parent and `some j` the j-th ordered child. The same facet may appear arbitrarily often. -/
abbrev Side (S : Type*) (arity : S → ℕ) := (s : S) × Option (Fin (arity s))
abbrev Germ (S : Type*) (arity : S → ℕ) := Side S arity × Bool

/-- The positive boundary orientation follows the seam parameter on the parent and goes against it on every child. -/
def positive {S : Type*} {arity : S → ℕ} (a : Side S arity) : Bool := a.2.isNone

def start {S : Type*} {arity : S → ℕ} (a : Side S arity) : Germ S arity := (a,!(positive a))
def finish {S : Type*} {arity : S → ℕ} (a : Side S arity) : Germ S arity := (a,positive a)

/-- Frame-independent incidence data before imposing the allowed vertex tables. Facets and germs stay separate. Corner maps cannot accidentally identify two occurrences merely because they sit on the same facet. -/
structure Corners (F S : Type*) (arity : S → ℕ) where
  facet : Side S arity → F
  mate : Germ S arity → Germ S arity
  involutive : Function.Involutive mate
  sameFacet : ∀ g, facet (mate g).1=facet g.1
  orientation : ∀ g, (mate g).2=positive (mate g).1 ↔ g.2 ≠ positive g.1

namespace Corners
variable {F S : Type*} {arity : S → ℕ} (D : Corners F S arity)

lemma mate_finish (a : Side S arity) :
    D.mate (finish a)=start (D.mate (finish a)).1 := by
  apply Prod.ext
  · rfl
  apply Bool.eq_not_iff.mpr
  intro h
  have hh := (D.orientation (finish a)).mp h
  exact hh rfl

lemma mate_start (a : Side S arity) :
    D.mate (start a)=finish (D.mate (start a)).1 := by
  apply Prod.ext
  · rfl
  apply (D.orientation (start a)).mpr
  exact Bool.eq_not_iff.mp rfl

/-- The next-side permutation of the oriented facet boundaries. All finite cycles, in particular self-incidences and one-side circles, are retained. -/
def boundaryNext : Equiv.Perm (Side S arity) where
  toFun a := (D.mate (finish a)).1
  invFun a := (D.mate (start a)).1
  left_inv a := by
    change (D.mate (start (D.mate (finish a)).1)).1=a
    rw [← D.mate_finish,D.involutive]
    rfl
  right_inv a := by
    change (D.mate (finish (D.mate (start a)).1)).1=a
    rw [← D.mate_start,D.involutive]
    rfl

@[simp] lemma boundaryNext_facet (a : Side S arity) :
    D.facet (D.boundaryNext a)=D.facet a := D.sameFacet (finish a)

@[simp] lemma boundaryPrev_facet (a : Side S arity) :
    D.facet (D.boundaryNext.symm a)=D.facet a := D.sameFacet (start a)

lemma boundaryNext_iterate_facet (a : Side S arity) (n : ℕ) :
    D.facet ((D.boundaryNext^[n]) a)=D.facet a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',D.boundaryNext_facet,ih]

end Corners
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical

/-- One local vertex table. Every endpoint port has its own full ordered side list. A mate is a pairing of occurrences, not an identification of facets. -/
structure VertexTable where
  Port : Type
  Child : Port → Type
  endpoint : Port → Bool
  mate : ((p : Port) × Option (Child p)) → ((p : Port) × Option (Child p))
  involutive : Function.Involutive mate
  orientation : ∀ s, (endpoint (mate s).1=(mate s).2.isNone) ↔
    endpoint s.1 ≠ s.2.isNone

namespace VertexTable
/-- A continuation or interchange has precisely two ports. -/
def passage {C : Type} (σ : Equiv.Perm C) : VertexTable where
  Port := Bool
  Child := fun _ => C
  endpoint := Bool.not
  mate := fun ⟨b,c⟩ => ⟨!b,if b then c.map σ.symm else c.map σ⟩
  involutive := by
    rintro ⟨b,c⟩
    cases b <;> cases c <;> simp
  orientation := by
    rintro ⟨b,c⟩
    cases b <;> cases c <;> simp

/-- Only these two passage permutations are allowed in a surface diagram. An arbitrary permutation is factored into several vertices, never one vertex. -/
inductive Passage (m : ℕ) where
  | continuation
  | interchange (i : Fin (m-1))

namespace Passage
variable {m : ℕ}
def permutation : Passage m → Equiv.Perm (Fin m)
  | .continuation => Equiv.refl _
  | .interchange i => Equiv.swap ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩

def table (t : Passage m) : VertexTable := passage t.permutation
end Passage

inductive SplitPort where | before | after | branch
  deriving DecidableEq

/-- Ordered child lists: prefix, the split block, suffix; and then prefix, its ordered subblocks, suffix. The third seam carries just those subblocks. -/
def splitChild (A B C : Type) : SplitPort → Type
  | .before => A ⊕ (Unit ⊕ C)
  | .after => A ⊕ (B ⊕ C)
  | .branch => B

/-- Germ matching at a split. In particular the child W and the parent W are different occurrences; each subblock is also used twice, not collapsed. -/
def splitMate {A B C : Type} : ((p : SplitPort) × Option (splitChild A B C p)) →
    ((p : SplitPort) × Option (splitChild A B C p))
  | ⟨.before,none⟩ => ⟨.after,none⟩
  | ⟨.after,none⟩ => ⟨.before,none⟩
  | ⟨.before,some (.inl a)⟩ => ⟨.after,some (.inl a)⟩
  | ⟨.after,some (.inl a)⟩ => ⟨.before,some (.inl a)⟩
  | ⟨.before,some (.inr (.inl _))⟩ => ⟨.branch,none⟩
  | ⟨.branch,none⟩ => ⟨.before,some (.inr (.inl ()))⟩
  | ⟨.before,some (.inr (.inr c))⟩ => ⟨.after,some (.inr (.inr c))⟩
  | ⟨.after,some (.inr (.inr c))⟩ => ⟨.before,some (.inr (.inr c))⟩
  | ⟨.after,some (.inr (.inl b))⟩ => ⟨.branch,some b⟩
  | ⟨.branch,some b⟩ => ⟨.after,some (.inr (.inl b))⟩

def splitEndpoint : SplitPort → Bool | .before => true | .after => false | .branch => true

lemma splitMate_involutive {A B C : Type} : Function.Involutive (splitMate (A:=A) (B:=B) (C:=C)) := by
  rintro ⟨p,c⟩
  cases p <;> cases c with
  | none => rfl
  | some c =>
    first | exact rfl | (rcases c with a|b|c <;> rfl)

lemma splitMate_orientation {A B C : Type} (s : (p : SplitPort) × Option (splitChild A B C p)) :
    (splitEndpoint (splitMate s).1=(splitMate s).2.isNone) ↔
      splitEndpoint s.1 ≠ s.2.isNone := by
  rcases s with ⟨p,c⟩
  cases p <;> cases c with
  | none => simp [splitEndpoint,splitMate,Option.isNone]
  | some c =>
    first | (solve | simp [splitEndpoint,splitMate,Option.isNone]) |
      (rcases c with a|b|c <;> simp [splitEndpoint,splitMate,Option.isNone])

/-- A split or its orientation-reversed merge, with all three port lists. -/
def split (A B C : Type) : VertexTable where
  Port := SplitPort
  Child := splitChild A B C
  endpoint := splitEndpoint
  mate := splitMate
  involutive := splitMate_involutive
  orientation := splitMate_orientation

/-- Reversal changes every seam endpoint, and nothing in the occurrence table. -/
def reverse (t : VertexTable) : VertexTable where
  Port := t.Port
  Child := t.Child
  endpoint p := !(t.endpoint p)
  mate := t.mate
  involutive := t.involutive
  orientation s := by
    have h := t.orientation s
    cases he : t.endpoint (t.mate s).1 <;>
      cases hp : (t.mate s).2.isNone <;>
      cases hf : t.endpoint s.1 <;>
      cases hq : s.2.isNone <;> simp_all

end VertexTable
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
namespace VertexTable

def splitPortEquiv : SplitPort ≃ Fin 3 where
  toFun | .before => 0 | .after => 1 | .branch => 2
  invFun i := if i=0 then .before else if i=1 then .after else .branch
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeSplitPort : Fintype SplitPort := Fintype.ofEquiv (Fin 3) splitPortEquiv.symm

/-- Exactly the allowed vertex list, including reversal of splitting. The nonnegative numbers include every zero block before normalization. -/
inductive Kind where
  | passage (m : ℕ) (t : Passage m)
  | splitting (a b c : ℕ) (rev : Bool)

def Kind.table : Kind → VertexTable
  | .passage _ t => t.table
  | .splitting a b c false => split (Fin a) (Fin b) (Fin c)
  | .splitting a b c true => (split (Fin a) (Fin b) (Fin c)).reverse

instance finitePort (k : Kind) : Finite k.table.Port := by
  rcases k with ⟨m,t⟩|⟨a,b,c,r⟩
  · change Finite Bool
    infer_instance
  · cases r <;> change Finite SplitPort <;> infer_instance

instance finiteChild (k : Kind) (p : k.table.Port) : Finite (k.table.Child p) := by
  rcases k with ⟨m,t⟩|⟨a,b,c,r⟩
  · change Finite (Fin m)
    infer_instance
  · cases r <;> cases p <;> dsimp [Kind.table,split,reverse,splitChild] <;> infer_instance
end VertexTable

/-- Local endpoint occurrences at permitted vertices. -/
abbrev LocalEnd (V : Type) (kind : V → VertexTable.Kind) :=
  (v : V) × (p : (kind v).table.Port) × Option ((kind v).table.Child p)

def localMate {V : Type} {kind : V → VertexTable.Kind} (x : LocalEnd V kind) : LocalEnd V kind :=
  ⟨x.1,(kind x.1).table.mate x.2⟩

lemma localMate_involutive {V : Type} {kind : V → VertexTable.Kind} :
    Function.Involutive (localMate (kind:=kind)) := by
  rintro ⟨v,p⟩
  change (⟨v,(kind v).table.mate ((kind v).table.mate p)⟩ : LocalEnd V kind)=⟨v,p⟩
  rw [(kind v).table.involutive]

/-- A finite incidence diagram is specified by a bijection from local ports to global side-germ occurrences. -/
structure VertexAssembly (F S V : Type) (arity : S → ℕ) where
  kind : V → VertexTable.Kind
  realize : LocalEnd V kind ≃ Germ S arity
  endpoint : ∀ x, (realize x).2=(kind x.1).table.endpoint x.2.1
  parent : ∀ x, positive (realize x).1=x.2.2.isNone
  facet : Side S arity → F
  facetContinuation : ∀ x, facet (realize (localMate x)).1=facet (realize x).1

namespace VertexAssembly
variable {F S V : Type} {arity : S → ℕ} (A : VertexAssembly F S V arity)

lemma localOrientation (x : LocalEnd V A.kind) :
    (A.realize (localMate x)).2=positive (A.realize (localMate x)).1 ↔
      (A.realize x).2 ≠ positive (A.realize x).1 := by
  rw [A.endpoint,A.parent,A.endpoint,A.parent]
  exact (A.kind x.1).table.orientation x.2

/-- The global corner involution is constructed from the source vertex tables. -/
def corners : Corners F S arity where
  facet := A.facet
  mate g := A.realize (localMate (A.realize.symm g))
  involutive g := by
    dsimp only
    rw [A.realize.symm_apply_apply,localMate_involutive (A.realize.symm g),
      A.realize.apply_symm_apply]
  sameFacet g := by
    simpa only [A.realize.apply_symm_apply] using A.facetContinuation (A.realize.symm g)
  orientation g := by
    simpa only [A.realize.apply_symm_apply] using A.localOrientation (A.realize.symm g)

instance finiteLocalEnd [Finite V] : Finite (LocalEnd V A.kind) := by
  infer_instance

end VertexAssembly
end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
namespace VertexTable

def Kind.arity : (k : Kind) → k.table.Port → ℕ
  | .passage m _, _ => m
  | .splitting a _ c false, .before => a+(1+c)
  | .splitting a b c false, .after => a+(b+c)
  | .splitting _ b _ false, .branch => b
  | .splitting a _ c true, .before => a+(1+c)
  | .splitting a b c true, .after => a+(b+c)
  | .splitting _ b _ true, .branch => b

def unitFin : Unit ≃ Fin 1 := Fintype.equivFinOfCardEq (by simp)
def beforeEnum (a c : ℕ) : (Fin a ⊕ (Unit ⊕ Fin c)) ≃ Fin (a+(1+c)) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr unitFin (Equiv.refl _)).trans
    finSumFinEquiv)).trans finSumFinEquiv
def afterEnum (a b c : ℕ) : (Fin a ⊕ (Fin b ⊕ Fin c)) ≃ Fin (a+(b+c)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

/-- The source order on each child list: prefix, split block/subblocks, suffix. This is not an arbitrary finite enumeration or an unconstrained germ bijection. -/
def Kind.childEnumeration : (k : Kind) → (p : k.table.Port) →
    k.table.Child p ≃ Fin (k.arity p)
  | .passage _ _, _ => Equiv.refl _
  | .splitting a _ c false, .before => beforeEnum a c
  | .splitting a b c false, .after => afterEnum a b c
  | .splitting _ _ _ false, .branch => Equiv.refl _
  | .splitting a _ c true, .before => beforeEnum a c
  | .splitting a b c true, .after => afterEnum a b c
  | .splitting _ _ _ true, .branch => Equiv.refl _
end VertexTable

abbrev LocalPort (V : Type) (kind : V → VertexTable.Kind) := (v : V) × (kind v).table.Port

/-- Whole ordered ports, rather than unrelated side germs, attach to seam endpoints. This is the finite incidence condition for surface diagrams. -/
structure PortAssembly (F S V : Type) (arity : S → ℕ) where
  kind : V → VertexTable.Kind
  attach : LocalPort V kind ≃ S × Bool
  endpoint : ∀ p, (attach p).2=(kind p.1).table.endpoint p.2
  count : ∀ p, arity (attach p).1=(kind p.1).arity p.2
  facet : Side S arity → F
  facetContinuation : ∀ x : LocalEnd V kind,
    let p : LocalPort V kind := ⟨x.1,x.2.1⟩
    let y := localMate x
    let q : LocalPort V kind := ⟨y.1,y.2.1⟩
    facet ⟨(attach q).1,y.2.2.map (fun z => (count q).symm ▸ ((kind q.1).childEnumeration q.2 z))⟩=
      facet ⟨(attach p).1,x.2.2.map (fun z => (count p).symm ▸ ((kind p.1).childEnumeration p.2 z))⟩

namespace PortAssembly
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity)

def childEquiv (p : LocalPort V A.kind) : (A.kind p.1).table.Child p.2 ≃ Fin (arity (A.attach p).1) :=
  ((A.kind p.1).childEnumeration p.2).trans (finCongr (A.count p).symm)

def localBundleEquiv : LocalEnd V A.kind ≃
    ((p : LocalPort V A.kind) × Option ((A.kind p.1).table.Child p.2)) where
  toFun x := ⟨⟨x.1,x.2.1⟩,x.2.2⟩
  invFun x := ⟨x.1.1,x.1.2,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def bundleGermEquiv : ((e : S × Bool) × Option (Fin (arity e.1))) ≃ Germ S arity where
  toFun x := (⟨x.1.1,x.2⟩,x.1.2)
  invFun x := ⟨(x.1.1,x.2),x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every germ follows its own port, retaining all repeated facet uses. -/
def realize : LocalEnd V A.kind ≃ Germ S arity :=
  A.localBundleEquiv |>.trans
    (Equiv.sigmaCongr A.attach (fun p => Equiv.optionCongr (A.childEquiv p))) |>.trans bundleGermEquiv

lemma realize_apply (x : LocalEnd V A.kind) :
    A.realize x=(⟨(A.attach ⟨x.1,x.2.1⟩).1,x.2.2.map (A.childEquiv ⟨x.1,x.2.1⟩)⟩,
      (A.attach ⟨x.1,x.2.1⟩).2) := rfl

lemma realize_endpoint (x : LocalEnd V A.kind) :
    (A.realize x).2=(A.kind x.1).table.endpoint x.2.1 := A.endpoint ⟨x.1,x.2.1⟩

lemma realize_parent (x : LocalEnd V A.kind) :
    positive (A.realize x).1=x.2.2.isNone := by
  rw [realize_apply]
  cases x.2.2 <;> rfl

/-- The original corner construction can now be used WITHOUT accidentally scattering a seam's children between unrelated endpoints. -/
def vertexAssembly : VertexAssembly F S V arity where
  kind := A.kind
  realize := A.realize
  endpoint := A.realize_endpoint
  parent := A.realize_parent
  facet := A.facet
  facetContinuation x := by
    have he (p : LocalPort V A.kind) : (A.childEquiv p : _ → _) =
        (fun z => (A.count p).symm ▸ ((A.kind p.1).childEnumeration p.2 z)) := by
      funext z
      exact (show ∀ {n m : ℕ} (h : n=m) (i : Fin n), finCongr h i = h ▸ i from
        fun {n m} h i => by subst m; rfl) (A.count p).symm _
    simpa only [realize_apply,he] using A.facetContinuation x

end PortAssembly
end IntegralCharacterVarieties.OccurrenceIncidence

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_SurfacePresentation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.SurfacePresentation
open scoped Classical Matrix
open OccurrenceIncidence MatrixExpression

/-- The finite oriented boundary cycles contain each side occurrence exactly once. Their successor is the one constructed from the allowed vertices. No cycle is discarded if a facet or a seam appears repeatedly. -/
structure Diagram (F S V : Type) (arity : S → ℕ) where
  ports : PortAssembly F S V arity
  rank : F → ℕ
  seamRank : ∀ s, rank (ports.facet ⟨s,none⟩)=∑ j, rank (ports.facet ⟨s,some j⟩)
  genus : F → ℕ
  boundaryCount : F → ℕ
  boundaryLength : (f : F) → Fin (boundaryCount f) → ℕ
  boundaryPositive : ∀ f b, 0 < boundaryLength f b
  boundarySide : ((f : F) × (b : Fin (boundaryCount f)) × Fin (boundaryLength f b)) ≃ Side S arity
  boundaryFacet : ∀ f b i, ports.facet (boundarySide ⟨f,b,i⟩)=f
  boundaryNext : ∀ f b i, ports.vertexAssembly.corners.boundaryNext (boundarySide ⟨f,b,i⟩)=
    boundarySide ⟨f,b,⟨(i.val+1) % boundaryLength f b,Nat.mod_lt _ (boundaryPositive f b)⟩⟩

namespace Diagram
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)

def seamDim (s : S) : ℕ := ∑ j, D.rank (D.ports.facet ⟨s,some j⟩)
def childDim (s : S) (j : Fin (arity s)) : ℕ := D.rank (D.ports.facet ⟨s,some j⟩)

/-- Every frame and every transport has its own occurrence index. Handle generators are retained even on closed or multiply incident facets. -/
inductive Generator where
  | side (a : Side S arity)
  | frame (s : S) (endpoint : Bool)
  | handle (f : F) (k : Fin (D.genus f)) (which : Bool)

def generatorRank : D.Generator → ℕ
  | .side a => D.rank (D.ports.facet a)
  | .frame s _ => D.seamDim s
  | .handle f _ _ => D.rank f

instance finiteGenerator [Finite F] [Finite S] : Finite D.Generator := by
  let E := Side S arity ⊕ ((S × Bool) ⊕ ((f : F) × Fin (D.genus f) × Bool))
  let e : E ≃ D.Generator :=
    { toFun := fun x => match x with
        | .inl a => .side a
        | .inr (.inl (s,b)) => .frame s b
        | .inr (.inr ⟨f,k,b⟩) => .handle f k b
      invFun := fun x => match x with
        | .side a => .inl a
        | .frame s b => .inr (.inl (s,b))
        | .handle f k b => .inr (.inr ⟨f,k,b⟩)
      left_inv := by rintro (a|⟨s,b⟩|⟨f,k,b⟩) <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  exact Finite.of_equiv E e

variable (R : Type*) [CommRing R]
abbrev Word (n : ℕ) := Term R D.Generator D.generatorRank n

/-- Scalar punctures, as prescribed full-ring units. Quasi-unipotence will be imposed at the density stage; the representing scheme itself needs only units. -/
structure Punctures (D : Diagram F S V arity) (R : Type*) [CommRing R] where
  count : F → ℕ
  scalar : (f : F) → Fin (count f) → Rˣ

variable {R}
def frameWord (s : S) (b : Bool) : D.Word R (D.seamDim s) := .generator (Generator.frame (D:=D) s b)
def sideWord (a : Side S arity) : D.Word R (D.rank (D.ports.facet a)) := .generator (Generator.side (D:=D) a)

def parentWord (s : S) : D.Word R (D.seamDim s) := cast (congrArg (D.Word R) (D.seamRank s)) (D.sideWord (R:=R) ⟨s,none⟩)
def childWord (s : S) (j : Fin (arity s)) : D.Word R (D.childDim s j) := D.sideWord ⟨s,some j⟩

def wordProduct {n : ℕ} (L : List (D.Word R n)) : D.Word R n :=
  L.foldr Term.mul (.constant 1)

def commutatorWord (f : F) (k : Fin (D.genus f)) : D.Word R (D.rank f) :=
  let a : D.Word R (D.rank f) := .generator (Generator.handle (D:=D) f k false)
  let b : D.Word R (D.rank f) := .generator (Generator.handle (D:=D) f k true)
  .mul (.mul (.mul a b) (.inv a)) (.inv b)

def boundaryEdgeWord (f : F) (b : Fin (D.boundaryCount f)) (i : Fin (D.boundaryLength f b)) :
    D.Word R (D.rank f) :=
  congrArg D.rank (D.boundaryFacet f b i) ▸ D.sideWord (D.boundarySide ⟨f,b,i⟩)

/-- Matrix transport reads a positive boundary path from right to left. -/
def boundaryWord (f : F) (b : Fin (D.boundaryCount f)) : D.Word R (D.rank f) :=
  D.wordProduct ((List.ofFn (D.boundaryEdgeWord (R:=R) f b)).reverse)

def surfaceWord (f : F) : D.Word R (D.rank f) :=
  .mul (D.wordProduct (List.ofFn (D.commutatorWord (R:=R) f)))
    (D.wordProduct (List.ofFn (D.boundaryWord (R:=R) f)))

def scalarUnit (n : ℕ) (u : Rˣ) : (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.map (algebraMap R (Matrix (Fin n) (Fin n) R)).toMonoidHom u

def surfaceTarget (P : D.Punctures R) (f : F) : D.Word R (D.rank f) :=
  .constant (scalarUnit (D.rank f) (∏ j, P.scalar f j)⁻¹)

/-- Seam-parallel transport from false to true uses the inverse CHILD transport, since each child's boundary orientation is opposite to the parent's. -/
def seamLeft (s : S) : D.Word R (D.seamDim s) := .mul (D.parentWord s) (D.frameWord s false)
def seamRight (s : S) : D.Word R (D.seamDim s) :=
  .mul (D.frameWord s true) (.block (D.childDim s) (fun j => .inv (D.childWord s j)))

/-- Ordered flag grade for the direct sum of the child fibers. -/
def seamGrade (s : S) (i : Fin (D.seamDim s)) : ℕ := ((blockIndex (D.childDim s)) i).1.val

/-- The surface and regular seam part of the diagram equations. -/
def edgeCircuit (P : D.Punctures R) : FlagCircuit.Data R D.Generator D.generatorRank (F ⊕ S) where
  dim := Sum.elim D.rank D.seamDim
  grade := fun j => match j with | .inl _ => fun _ => 0 | .inr s => D.seamGrade s
  left := fun j => match j with | .inl f => D.surfaceWord f | .inr s => D.seamLeft s
  right := fun j => match j with | .inl f => D.surfaceTarget P f | .inr s => D.seamRight s

end Diagram
end IntegralCharacterVarieties.SurfacePresentation

namespace IntegralCharacterVarieties
open scoped Classical Matrix

/-- A genuinely invertible rectangular coordinate matrix; source and target fiber labels can differ, even if both occur on a single facet. -/
structure MatrixIso (R : Type*) [CommRing R] (α β : Type*) [Fintype α] [Fintype β] where
  val : Matrix β α R
  inv : Matrix α β R
  val_inv : val*inv=1
  inv_val : inv*val=1

namespace MatrixIso
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def linearEquiv (x : MatrixIso R α β) : (α → R) ≃ₗ[R] (β → R) where
  toLinearMap := Matrix.toLin' x.val
  invFun := fun v => x.inv *ᵥ v
  left_inv v := by change x.inv *ᵥ (x.val *ᵥ v)=v; rw [Matrix.mulVec_mulVec,x.inv_val,Matrix.one_mulVec]
  right_inv v := by change x.val *ᵥ (x.inv *ᵥ v)=v; rw [Matrix.mulVec_mulVec,x.val_inv,Matrix.one_mulVec]

def refl : MatrixIso R α α := ⟨1,1,one_mul _,one_mul _⟩
def symm (x : MatrixIso R α β) : MatrixIso R β α := ⟨x.inv,x.val,x.inv_val,x.val_inv⟩
def trans (x : MatrixIso R α β) (y : MatrixIso R β γ) : MatrixIso R α γ where
  val := y.val*x.val
  inv := x.inv*y.inv
  val_inv := by rw [Matrix.mul_assoc,← Matrix.mul_assoc x.val,x.val_inv,Matrix.one_mul,y.val_inv]
  inv_val := by rw [Matrix.mul_assoc,← Matrix.mul_assoc y.inv,y.inv_val,Matrix.one_mul,x.inv_val]

def unit [DecidableEq α] (x : (Matrix α α R)ˣ) : MatrixIso R α α where
  val := x.val
  inv := x.inv
  val_inv := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  inv_val := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]

def reindex {α' β' : Type*} [Fintype α'] [Fintype β']
    (x : MatrixIso R α β) (a : α' ≃ α) (b : β' ≃ β) : MatrixIso R α' β' where
  val := x.val.submatrix b a
  inv := x.inv.submatrix a b
  val_inv := by rw [Matrix.submatrix_mul_equiv,x.val_inv]; exact Matrix.submatrix_one_equiv _
  inv_val := by rw [Matrix.submatrix_mul_equiv,x.inv_val]; exact Matrix.submatrix_one_equiv _

def congr (e : α ≃ β) : MatrixIso R α β := reindex (refl (R:=R) (α:=β)) e (Equiv.refl _)

def block {ι : Type*} [Fintype ι] {a b : ι → Type*} [∀ i, Fintype (a i)] [∀ i, Fintype (b i)]
    (f : ∀ i, MatrixIso R (a i) (b i)) : MatrixIso R ((i : ι) × a i) ((i : ι) × b i) where
  val := Matrix.blockDiagonal' (fun i => (f i).val)
  inv := Matrix.blockDiagonal' (fun i => (f i).inv)
  val_inv := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [val_inv]
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i=k
    · subst k; simp [Matrix.blockDiagonal',Matrix.one_apply]
    · simp [Matrix.blockDiagonal',Matrix.one_apply,h]
  inv_val := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [inv_val]
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i=k
    · subst k; simp [Matrix.blockDiagonal',Matrix.one_apply]
    · simp [Matrix.blockDiagonal',Matrix.one_apply,h]

def sum {α' β' : Type*} [Fintype α'] [Fintype β']
    (x : MatrixIso R α β) (y : MatrixIso R α' β') : MatrixIso R (α ⊕ α') (β ⊕ β') where
  val := Matrix.fromBlocks x.val 0 0 y.val
  inv := Matrix.fromBlocks x.inv 0 0 y.inv
  val_inv := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,x.val_inv,y.val_inv]
    ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks,Matrix.one_apply]
  inv_val := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,x.inv_val,y.inv_val]
    ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks,Matrix.one_apply]

def map {S : Type*} [CommRing S] (φ : R →+* S) (x : MatrixIso R α β) : MatrixIso S α β where
  val := x.val.map φ
  inv := x.inv.map φ
  val_inv := by rw [← Matrix.map_mul,x.val_inv]; exact Matrix.map_one φ (map_zero φ) (map_one φ)
  inv_val := by rw [← Matrix.map_mul,x.inv_val]; exact Matrix.map_one φ (map_zero φ) (map_one φ)

end MatrixIso
end IntegralCharacterVarieties

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
namespace VertexTable
instance fintypePort (k : Kind) : Fintype k.table.Port := Fintype.ofFinite _
instance fintypeChild (k : Kind) (p : k.table.Port) : Fintype (k.table.Child p) := Fintype.ofFinite _

/-- Ranks are attached to local occurrences. Their only identification is the corner pairing from the source vertex table. -/
structure LocalRanks (k : Kind) where
  rank : (p : k.table.Port) → Option (k.table.Child p) → ℕ
  corner : ∀ x, rank (k.table.mate x).1 (k.table.mate x).2=rank x.1 x.2
  sum : ∀ p, rank p none=∑ c, rank p (some c)

namespace LocalRanks
variable {k : Kind} (d : LocalRanks k)
abbrev Parent (p : k.table.Port) := Fin (d.rank p none)
abbrev Child (p : k.table.Port) (c : k.table.Child p) := Fin (d.rank p (some c))
abbrev Columns (p : k.table.Port) := (c : k.table.Child p) × d.Child p c
instance fintypeColumns (p : k.table.Port) : Fintype (d.Columns p) :=
  inferInstanceAs (Fintype ((c : k.table.Child p) × Fin (d.rank p (some c))))


def cornerEquiv (x : (p : k.table.Port) × Option (k.table.Child p)) :
    Fin (d.rank x.1 x.2) ≃ Fin (d.rank (k.table.mate x).1 (k.table.mate x).2) :=
  finCongr (d.corner x).symm
end LocalRanks
end VertexTable
end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.SurfacePresentation
open scoped Classical Matrix
open OccurrenceIncidence MatrixExpression
namespace Diagram
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)

/-- Each local port remembers its entire parent/child list at that precise endpoint. Facet labels may repeat without identifying any side coordinates. -/
def portSide (p : LocalPort V D.ports.kind) (c : Option ((D.ports.kind p.1).table.Child p.2)) : Side S arity :=
  ⟨(D.ports.attach p).1,c.map (D.ports.childEquiv p)⟩

lemma portFacet_corner (x : LocalEnd V D.ports.kind) :
    D.ports.facet (D.portSide ⟨(localMate x).1,(localMate x).2.1⟩ (localMate x).2.2)=
      D.ports.facet (D.portSide ⟨x.1,x.2.1⟩ x.2.2) :=
  D.ports.vertexAssembly.facetContinuation x

/-- Local vertex ranks are derived from the diagram, NOT additional rank hypotheses that might exclude one of its solutions. -/
def vertexRanks (v : V) : VertexTable.LocalRanks (D.ports.kind v) where
  rank p c := D.rank (D.ports.facet (D.portSide ⟨v,p⟩ c))
  corner x := congrArg D.rank (D.portFacet_corner ⟨v,x⟩)
  sum p := by
    change D.rank (D.ports.facet ⟨(D.ports.attach ⟨v,p⟩).1,none⟩)=_
    rw [D.seamRank]
    exact (Equiv.sum_comp (D.ports.childEquiv ⟨v,p⟩)
      (fun i => D.rank (D.ports.facet ⟨(D.ports.attach ⟨v,p⟩).1,some i⟩))).symm

def portColumnIndex (p : LocalPort V D.ports.kind) :
    (D.vertexRanks p.1).Columns p.2 ≃ Fin (D.seamDim (D.ports.attach p).1) :=
  (Equiv.sigmaCongr (D.ports.childEquiv p) (fun _ => Equiv.refl _)).trans
    (blockIndex (D.childDim (D.ports.attach p).1)).symm

def portRowIndex (p : LocalPort V D.ports.kind) :
    (D.vertexRanks p.1).Parent p.2 ≃ Fin (D.seamDim (D.ports.attach p).1) :=
  finCongr (D.seamRank (D.ports.attach p).1)

variable {R : Type*} [CommRing R]

/-- The rectangular seam frame. Both child and parent bases come from named occurrences; all reindexings are fixed by the source incidence data. -/
def portFrame (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) R)ˣ)
    (p : LocalPort V D.ports.kind) :
    MatrixIso R ((D.vertexRanks p.1).Columns p.2) ((D.vertexRanks p.1).Parent p.2) :=
  (MatrixIso.unit (g (.frame (D.ports.attach p).1 (D.ports.attach p).2))).reindex
    (D.portColumnIndex p) (D.portRowIndex p)

end Diagram
end IntegralCharacterVarieties.SurfacePresentation

namespace IntegralCharacterVarieties
open scoped Classical Matrix

/-- One comparison of flags carrying their named graded fibers. -/
structure FlagComparison (R : Type*) [CommRing R] where
  Source : Type
  Target : Type
  sourceFinite : Fintype Source
  targetFinite : Fintype Target
  grade : Source → ℕ
  left : @MatrixIso R _ Source Target sourceFinite targetFinite
  right : @MatrixIso R _ Source Target sourceFinite targetFinite
attribute [instance] FlagComparison.sourceFinite FlagComparison.targetFinite

namespace FlagComparison
variable {R : Type*} [CommRing R] (c : FlagComparison R)
def Holds : Prop := SameFramedFlag c.grade c.left.linearEquiv c.right.linearEquiv

end FlagComparison

namespace OccurrenceIncidence.VertexTable
namespace LocalRanks
variable {R : Type*} [CommRing R]

/-- Fine list positions, with exactly the prescribed pair merged for an adjacent interchange. This retains the entire A⊕B identified quotient. -/
def passageGrade {m : ℕ} (t : Passage m) (j : Fin m) : ℕ :=
  match t with
  | .continuation => j.val
  | .interchange i => if j.val=i.val+1 then i.val else j.val

def passageColumns {m : ℕ} {t : Passage m} (d : LocalRanks (.passage m t)) :
    d.Columns false ≃ d.Columns true :=
  Equiv.sigmaCongr t.permutation (fun j => finCongr (by
    exact (d.corner ⟨false,some j⟩).symm))

def passageParent {m : ℕ} {t : Passage m} (d : LocalRanks (.passage m t)) :
    d.Parent false ≃ d.Parent true :=
  finCongr (by
    exact (d.corner ⟨false,none⟩).symm)

def passageComparison {m : ℕ} {t : Passage m} (d : LocalRanks (.passage m t))
    (f : ∀ p, MatrixIso R (d.Columns p) (d.Parent p)) : FlagComparison R := by
  let : Fintype (d.Columns false) := d.fintypeColumns false
  let : Fintype (d.Columns true) := d.fintypeColumns true
  exact {
    Source := d.Columns false
    Target := d.Parent false
    sourceFinite := inferInstance
    targetFinite := inferInstance
    grade := fun j => passageGrade t j.1
    left := f false
    right := (f true).reindex d.passageColumns d.passageParent }

variable {a b c : ℕ}
/-- Reversal changes germ endpoint directions, not any fiber/refinement data. -/
def forwardRanks (d : LocalRanks (.splitting a b c true)) : LocalRanks (.splitting a b c false) :=
  ⟨d.rank,d.corner,d.sum⟩

def prefixRank (d : LocalRanks (.splitting a b c false)) : Bool → Fin a → ℕ
  | false,i => d.rank .before (some (.inl i))
  | true,i => d.rank .after (some (.inl i))
def suffixRank (d : LocalRanks (.splitting a b c false)) : Bool → Fin c → ℕ
  | false,i => d.rank .before (some (.inr (.inr i)))
  | true,i => d.rank .after (some (.inr (.inr i)))
abbrev SplitA (d : LocalRanks (.splitting a b c false)) (p : Bool) :=
  (i : Fin a) × Fin (d.prefixRank p i)
abbrev SplitC (d : LocalRanks (.splitting a b c false)) (p : Bool) :=
  (i : Fin c) × Fin (d.suffixRank p i)
abbrev SplitB (d : LocalRanks (.splitting a b c false)) :=
  (i : Fin b) × Fin (d.rank .after (some (.inr (.inl i))))
abbrev SplitW (d : LocalRanks (.splitting a b c false)) :=
  Fin (d.rank .before (some (.inr (.inl ()))))

/-- Ordered source decomposition of before and after lists. -/
def splitBefore (d : LocalRanks (.splitting a b c false)) :
    d.Columns .before ≃ (d.SplitA false ⊕ (d.SplitW ⊕ d.SplitC false)) where
  toFun | ⟨.inl i,j⟩ => .inl ⟨i,j⟩
        | ⟨.inr (.inl ()),j⟩ => .inr (.inl j)
        | ⟨.inr (.inr i),j⟩ => .inr (.inr ⟨i,j⟩)
  invFun | .inl ⟨i,j⟩ => ⟨.inl i,j⟩
         | .inr (.inl j) => ⟨.inr (.inl ()),j⟩
         | .inr (.inr ⟨i,j⟩) => ⟨.inr (.inr i),j⟩
  left_inv := by
    rintro ⟨i,j⟩
    rcases i with i|u|i
    · rfl
    · cases u; rfl
    · rfl
  right_inv := by rintro (⟨i,j⟩|j|⟨i,j⟩) <;> rfl

def splitAfter (d : LocalRanks (.splitting a b c false)) :
    d.Columns .after ≃ (d.SplitA true ⊕ (d.SplitB ⊕ d.SplitC true)) where
  toFun | ⟨.inl i,j⟩ => .inl ⟨i,j⟩
        | ⟨.inr (.inl i),j⟩ => .inr (.inl ⟨i,j⟩)
        | ⟨.inr (.inr i),j⟩ => .inr (.inr ⟨i,j⟩)
  invFun | .inl ⟨i,j⟩ => ⟨.inl i,j⟩
         | .inr (.inl ⟨i,j⟩) => ⟨.inr (.inl i),j⟩
         | .inr (.inr ⟨i,j⟩) => ⟨.inr (.inr i),j⟩
  left_inv := by rintro ⟨i,j⟩; rcases i with i|i|i <;> rfl
  right_inv := by rintro (⟨i,j⟩|⟨i,j⟩|⟨i,j⟩) <;> rfl

def splitPrefix (d : LocalRanks (.splitting a b c false)) : d.SplitA true ≃ d.SplitA false :=
  Equiv.sigmaCongrRight (fun i => finCongr (d.corner ⟨.after,some (.inl i)⟩).symm)
def splitSuffix (d : LocalRanks (.splitting a b c false)) : d.SplitC true ≃ d.SplitC false :=
  Equiv.sigmaCongrRight (fun i => finCongr (d.corner ⟨.after,some (.inr (.inr i))⟩).symm)
def splitBranchChildren (d : LocalRanks (.splitting a b c false)) : d.SplitB ≃ d.Columns .branch :=
  Equiv.sigmaCongrRight (fun i => finCongr (d.corner ⟨.after,some (.inr (.inl i))⟩).symm)
def splitBranchParent (d : LocalRanks (.splitting a b c false)) : d.SplitW ≃ d.Parent .branch :=
  finCongr (d.corner ⟨.before,some (.inr (.inl ()))⟩).symm
def splitParent (d : LocalRanks (.splitting a b c false)) : d.Parent .after ≃ d.Parent .before :=
  finCongr (d.corner ⟨.after,none⟩).symm

/-- Refinement: leave every old prefix/suffix fiber unchanged, and in exactly the old W-block insert its named third-seam frame. -/
def splitRefinement (d : LocalRanks (.splitting a b c false))
    (w : @MatrixIso R _ (d.Columns .branch) (d.Parent .branch) (d.fintypeColumns .branch) inferInstance) :
    @MatrixIso R _ (d.Columns .after) (d.Columns .before) (d.fintypeColumns .after) (d.fintypeColumns .before) := by
  let : Fintype (d.Columns .after) := d.fintypeColumns .after
  let : Fintype (d.Columns .before) := d.fintypeColumns .before
  let : Fintype (d.Columns .branch) := d.fintypeColumns .branch
  exact ((MatrixIso.congr d.splitPrefix).sum
    ((w.reindex d.splitBranchChildren d.splitBranchParent).sum
      (MatrixIso.congr d.splitSuffix))).reindex d.splitAfter d.splitBefore

def splitComparison (d : LocalRanks (.splitting a b c false))
    (f : ∀ p, MatrixIso R (d.Columns p) (d.Parent p)) : FlagComparison R := by
  let : Fintype (d.Columns .after) := d.fintypeColumns .after
  let : Fintype (d.Columns .before) := d.fintypeColumns .before
  let : Fintype (d.Columns .branch) := d.fintypeColumns .branch
  exact {
    Source := d.Columns .after
    Target := d.Parent .after
    sourceFinite := inferInstance
    targetFinite := inferInstance
    grade := fun j => ((Kind.splitting a b c false).childEnumeration .after j.1).val
    left := f .after
    right := ((d.splitRefinement (f .branch)).trans (f .before)).reindex (Equiv.refl _) d.splitParent }

/-- All and only the permitted source vertex comparisons, including complement and quotient maps at a swap, and reverse refinement at a merge. -/
def comparison : (k : Kind) → (d : LocalRanks k) →
    (∀ p, MatrixIso R (d.Columns p) (d.Parent p)) → FlagComparison R
  | .passage _ _,d,f => d.passageComparison f
  | .splitting _ _ _ false,d,f => d.splitComparison f
  | .splitting _ _ _ true,d,f => d.forwardRanks.splitComparison f

end LocalRanks
end OccurrenceIncidence.VertexTable
end IntegralCharacterVarieties
namespace IntegralCharacterVarieties
open scoped Classical Matrix
namespace MatrixIso
variable {R S : Type*} [CommRing R] [CommRing S]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[ext] theorem ext (x y : MatrixIso R α β) (hv : x.val=y.val) (hi : x.inv=y.inv) : x=y := by
  cases x; cases y; cases hv; cases hi; rfl

@[simp] lemma map_refl (φ : R →+* S) : map φ (refl (R:=R) (α:=α))=refl := by
  apply ext <;> exact Matrix.map_one φ (map_zero φ) (map_one φ)

@[simp] lemma map_trans (φ : R →+* S) (x : MatrixIso R α β) (y : MatrixIso R β γ) :
    map φ (x.trans y)=(map φ x).trans (map φ y) := by
  apply ext <;> exact Matrix.map_mul

@[simp] lemma map_reindex {α' β' : Type*} [Fintype α'] [Fintype β']
    (φ : R →+* S) (x : MatrixIso R α β) (a : α' ≃ α) (b : β' ≃ β) :
    map φ (x.reindex a b)=(map φ x).reindex a b := rfl

@[simp] lemma map_congr (φ : R →+* S) (e : α ≃ β) :
    map φ (congr e)=congr e := by simp only [congr,map_reindex,map_refl]

@[simp] lemma map_sum {α' β' : Type*} [Fintype α'] [Fintype β']
    (φ : R →+* S) (x : MatrixIso R α β) (y : MatrixIso R α' β') :
    map φ (x.sum y)=(map φ x).sum (map φ y) := by
  apply ext <;> ext i j <;> cases i <;> cases j <;> simp [map,sum,Matrix.fromBlocks]

@[simp] lemma map_unit {n : ℕ} (φ : R →+* S) (x : (Matrix (Fin n) (Fin n) R)ˣ) :
    map φ (unit x)=unit (MatrixExpression.mapUnit φ x) := rfl
end MatrixIso

namespace SurfacePresentation.Diagram
open OccurrenceIncidence
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)
variable {R A : Type*} [CommRing R] [CommRing A]

@[simp] theorem portFrame_map (φ : R →+* A)
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) R)ˣ)
    (p : LocalPort V D.ports.kind) :
    D.portFrame (fun e => MatrixExpression.mapUnit φ (g e)) p=(D.portFrame g p).map φ := by
  rfl

/-- Comparison at this vertex, with the occurrence transports already expressed in the shared facet frames. -/
def vertexComparison
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) R)ˣ)
    (v : V) : FlagComparison R :=
  VertexTable.LocalRanks.comparison (D.ports.kind v) (D.vertexRanks v)
    (fun p => D.portFrame g ⟨v,p⟩)

end SurfacePresentation.Diagram
end IntegralCharacterVarieties
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (P : D.Punctures R)

/-- All permitted vertex conditions on the matrix system. -/
def VertexHolds
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ) : Prop :=
  ∀ v, (D.vertexComparison g v).Holds

/-- The split-frame solution functor of the incidence diagram. -/
abbrev Solution (A : Type*) [CommRing A] [Algebra R A] :=
  {g : (D.edgeCircuit P).Solution A // D.VertexHolds g.val}

end IntegralCharacterVarieties.SurfacePresentation.Diagram

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_BoundaryCycles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.FiniteCycles
open scoped Classical
variable {α : Type} [Finite α] (p : Equiv.Perm α)

abbrev Component := Quotient (Equiv.Perm.SameCycle.setoid p)

def representative (c : Component p) : α := c.out

def length (c : Component p) : ℕ := Function.minimalPeriod p (representative p c)

lemma length_pos (c : Component p) : 0 < length p c :=
  Function.minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts _)

def entry (c : Component p) (i : Fin (length p c)) : α := (p^[i.val]) (representative p c)

omit [Finite α] in
lemma component_at (c : Component p) (i : Fin (length p c)) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid p) (entry p c i)=c := by
  calc
    Quotient.mk (Equiv.Perm.SameCycle.setoid p) (entry p c i) = Quotient.mk (Equiv.Perm.SameCycle.setoid p) (representative p c) := by
      apply Quotient.sound
      exact (Equiv.Perm.SameCycle.rfl.pow_left)
    _ = c := Quotient.out_eq c

lemma at_next (c : Component p) (i : Fin (length p c)) :
    p (entry p c i)=entry p c ⟨(i.val+1) % length p c,Nat.mod_lt _ (length_pos p c)⟩ := by
  change p ((p^[i.val]) (representative p c)) = (p^[(i.val+1) % length p c]) (representative p c)
  dsimp only [length]
  rw [Function.iterate_mod_minimalPeriod_eq,Function.iterate_succ_apply']

omit [Finite α] in
lemma at_injective (c : Component p) : Function.Injective (entry p c) := by
  intro i j h
  apply Fin.ext
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp h

lemma at_surjective (x : α) : ∃ c i, entry p c i=x := by
  let c : Component p := Quotient.mk (Equiv.Perm.SameCycle.setoid p) x
  have hc : p.SameCycle (representative p c) x := Quotient.exact (Quotient.out_eq c)
  obtain ⟨n,hn⟩ := hc.exists_nat_pow_eq
  refine ⟨c,⟨n % length p c,Nat.mod_lt _ (length_pos p c)⟩,?_⟩
  change (p^[n % Function.minimalPeriod p (representative p c)]) (representative p c)=x
  rw [Function.iterate_mod_minimalPeriod_eq]
  exact hn

/-- Every side occurrence appears once, even in self-incidence cycles. -/
def enumeration : ((c : Component p) × Fin (length p c)) ≃ α :=
  Equiv.ofBijective (fun z => entry p z.1 z.2) ⟨by
    rintro ⟨c,i⟩ ⟨d,j⟩ h
    have hcd : c=d := (component_at p c i).symm.trans ((congrArg (Quotient.mk (Equiv.Perm.SameCycle.setoid p)) h).trans (component_at p d j))
    subst d
    exact congrArg (Sigma.mk c) (at_injective p c h),by
    intro x
    obtain ⟨c,i,h⟩ := at_surjective p x
    exact ⟨⟨c,i⟩,h⟩⟩

variable {F : Type} (facet : α → F) (hfacet : ∀ x, facet (p x)=facet x)

include hfacet in
omit [Finite α] in
lemma iterate_facet (x : α) (n : ℕ) : facet ((p^[n]) x)=facet x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',hfacet,ih]

def componentFacet (c : Component p) : F := facet (representative p c)

include hfacet in
omit [Finite α] in
lemma at_facet (c : Component p) (i : Fin (length p c)) :
    facet (entry p c i)=componentFacet p facet c := iterate_facet p facet hfacet _ _

abbrev FacetComponents (f : F) := {c : Component p // componentFacet p facet c=f}

instance finiteComponents : Finite (Component p) := inferInstance
instance finiteFacetComponents (f : F) : Finite (FacetComponents p facet f) := inferInstance

noncomputable def componentCount (f : F) : ℕ := Nat.card (FacetComponents p facet f)
noncomputable def componentIndex (f : F) : Fin (componentCount p facet f) ≃ FacetComponents p facet f :=
  (Finite.equivFin (FacetComponents p facet f)).symm

def boundaryLength (f : F) (b : Fin (componentCount p facet f)) : ℕ :=
  length p (componentIndex p facet f b).val

lemma boundaryLength_pos (f : F) (b : Fin (componentCount p facet f)) :
    0 < boundaryLength p facet f b := length_pos p _

/-- Historical facet labels survive grouping: several cycles may belong to one surface, and a side on that surface can occur any number of times. -/
def facetEnumeration :
    ((f : F) × (b : Fin (componentCount p facet f)) × Fin (boundaryLength p facet f b)) ≃ α :=
  (Equiv.sigmaCongrRight (fun f => Equiv.sigmaCongr (componentIndex p facet f)
    (fun _ => Equiv.refl _))).trans
    ((Equiv.sigmaAssoc (fun (_ : F) (c : FacetComponents p facet _) => Fin (length p c.val))).symm.trans
      ((Equiv.sigmaCongr (Equiv.sigmaFiberEquiv (componentFacet p facet))
        (fun _ => Equiv.refl _)).trans (enumeration p)))

include hfacet in
lemma facetEnumeration_facet (f : F) (b : Fin (componentCount p facet f))
    (i : Fin (boundaryLength p facet f b)) :
    facet (facetEnumeration p facet ⟨f,b,i⟩)=f := by
  exact (at_facet p facet hfacet (componentIndex p facet f b).val i).trans
    (componentIndex p facet f b).property

lemma facetEnumeration_next (f : F) (b : Fin (componentCount p facet f))
    (i : Fin (boundaryLength p facet f b)) :
    p (facetEnumeration p facet ⟨f,b,i⟩)=facetEnumeration p facet
      ⟨f,b,⟨(i.val+1) % boundaryLength p facet f b,Nat.mod_lt _ (boundaryLength_pos p facet f b)⟩⟩ :=
  at_next p _ i

end IntegralCharacterVarieties.FiniteCycles
namespace IntegralCharacterVarieties.SurfacePresentation
open scoped Classical
open OccurrenceIncidence

/-- Construct every boundary circle from the oriented corner involution. In particular no boundary-coverage or cyclic-closure premise is imposed on a new rank-reduction diagram. Facet labels may repeat, and closed facets have zero cycles. -/
def fromPorts {F S V : Type} [Finite S] {arity : S → ℕ}
    (A : PortAssembly F S V arity) (rank genus : F → ℕ)
    (h : ∀ s, rank (A.facet ⟨s,none⟩)=∑ j,rank (A.facet ⟨s,some j⟩)) : Diagram F S V arity where
  ports := A
  rank := rank
  seamRank := h
  genus := genus
  boundaryCount := FiniteCycles.componentCount A.vertexAssembly.corners.boundaryNext A.facet
  boundaryLength := FiniteCycles.boundaryLength A.vertexAssembly.corners.boundaryNext A.facet
  boundaryPositive := FiniteCycles.boundaryLength_pos A.vertexAssembly.corners.boundaryNext A.facet
  boundarySide := FiniteCycles.facetEnumeration A.vertexAssembly.corners.boundaryNext A.facet
  boundaryFacet := FiniteCycles.facetEnumeration_facet A.vertexAssembly.corners.boundaryNext A.facet
    A.vertexAssembly.corners.boundaryNext_facet
  boundaryNext := FiniteCycles.facetEnumeration_next A.vertexAssembly.corners.boundaryNext A.facet

end IntegralCharacterVarieties.SurfacePresentation
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
variable {V : Type} (kind : V → VertexTable.Kind)

abbrev PortAt (b : Bool) := {p : LocalPort V kind // (kind p.1).table.endpoint p.2=b}

/-- A wiring joins whole ordered ports of equal arity with opposite endpoint orientations. No side-germ is allowed to migrate to another seam on its own. -/
structure PortWiring where
  wire : PortAt kind true ≃ PortAt kind false
  arity : ∀ p, (kind (wire p).val.1).arity (wire p).val.2=(kind p.val.1).arity p.val.2

namespace PortWiring
variable {kind} (W : PortWiring kind)
abbrev Seam (_W : PortWiring kind) := PortAt kind true

def seamArity (W : PortWiring kind) (s : W.Seam) : ℕ := (kind s.val.1).arity s.val.2

/-- Both ends of each newly assembled seam, with their original local ports. -/
def portAt : W.Seam × Bool → LocalPort V kind
  | (s,true) => s.val
  | (s,false) => (W.wire s).val

def endOf (p : LocalPort V kind) : W.Seam × Bool :=
  if h : (kind p.1).table.endpoint p.2=true then (⟨p,h⟩,true)
  else (W.wire.symm ⟨p,Bool.eq_false_iff.mpr h⟩,false)

lemma portAt_endOf (p : LocalPort V kind) : W.portAt (W.endOf p)=p := by
  unfold endOf
  split_ifs with h
  · rfl
  · change (W.wire (W.wire.symm _)).val=p
    rw [W.wire.apply_symm_apply]

lemma endOf_portAt (e : W.Seam × Bool) : W.endOf (W.portAt e)=e := by
  rcases e with ⟨s,b⟩
  cases b
  · dsimp only [portAt,endOf]
    rw [dif_neg (by simpa only [(W.wire s).property] using Bool.false_ne_true)]
    congr 1
    apply W.wire.injective
    rw [W.wire.apply_symm_apply]
  · dsimp only [portAt,endOf]
    rw [dif_pos s.property]

def attach : LocalPort V kind ≃ W.Seam × Bool where
  toFun := W.endOf
  invFun := W.portAt
  left_inv := W.portAt_endOf
  right_inv := W.endOf_portAt

lemma endpoint (p : LocalPort V kind) : (W.attach p).2=(kind p.1).table.endpoint p.2 := by
  change (W.endOf p).2=_
  unfold endOf
  split_ifs with h
  · exact h.symm
  · exact (Bool.eq_false_iff.mpr h).symm

lemma count (p : LocalPort V kind) : W.seamArity (W.attach p).1=(kind p.1).arity p.2 := by
  change W.seamArity (W.endOf p).1=_
  unfold endOf
  split_ifs with h
  · rfl
  · have hw := W.arity (W.wire.symm ⟨p,Bool.eq_false_iff.mpr h⟩)
    rw [W.wire.apply_symm_apply] at hw
    exact hw.symm

/-- The side belonging to one local germ after whole-port wiring. -/
def sideOf (x : LocalEnd V kind) : Side W.Seam W.seamArity :=
  ⟨(W.attach ⟨x.1,x.2.1⟩).1,x.2.2.map (fun j =>
    (W.count ⟨x.1,x.2.1⟩).symm ▸ (kind x.1).childEnumeration x.2.1 j)⟩

/-- Gluing constructor. -/
def assemble {F : Type} (facet : Side W.Seam W.seamArity → F)
    (h : ∀ x, facet (W.sideOf (localMate x))=facet (W.sideOf x)) :
    PortAssembly F W.Seam V W.seamArity where
  kind := kind
  attach := W.attach
  endpoint := W.endpoint
  count := W.count
  facet := facet
  facetContinuation := h

instance finiteSeam [Finite V] : Finite W.Seam := inferInstance
end PortWiring
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)

/-- Exactly the source normalization: delete zero facets/children and sew identity seams BEFORE closed factors are separated. -/
structure Proper : Prop where
  positive : ∀ f, 0 < D.rank f
  multiChild : ∀ s, 2 ≤ arity s

variable (h : D.Proper)
include h
lemma proper_child_lt (s : S) (j : Fin (arity s)) :
    D.rank (D.ports.facet ⟨s,some j⟩) < D.rank (D.ports.facet ⟨s,none⟩) := by
  rw [D.seamRank]
  let k : Fin (arity s) := if hj : j.val=0 then ⟨1,by have := h.multiChild s; omega⟩ else ⟨0,by omega⟩
  have hkj : k ≠ j := by
    intro he
    have hk := congrArg Fin.val he
    dsimp only [k] at hk
    split_ifs at hk with hj
    · simp only at hk
      omega
    · simp only at hk
      omega
  exact Finset.single_lt_sum (f := fun t => D.rank (D.ports.facet ⟨s,some t⟩))
    hkj (Finset.mem_univ j) (Finset.mem_univ k) (h.positive _)
    (fun _ _ _ => Nat.zero_le _)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical

/-- Facet names are attached to EACH local germ, even when their values repeat. -/
structure Decoration (k : Kind) (F : Type) where
  color : (p : k.table.Port) × Option (k.table.Child p) → F
  corner : ∀ z, color (k.table.mate z)=color z

variable {F : Type}

def passageDecoration {m : ℕ} (t : Passage m) (parent : F) (child : Fin m → F) :
    Decoration (.passage m t) F where
  color z := match z with
    | ⟨_,none⟩ => parent
    | ⟨false,some j⟩ => child j
    | ⟨true,some j⟩ => child (t.permutation.symm j)
  corner z := by
    rcases z with ⟨b,c⟩
    cases b <;> cases c with
    | none => rfl
    | some c => first | exact rfl | exact congrArg child (t.permutation.symm_apply_apply c)

def splitColor {a b c : ℕ} (main big : F) (left : Fin a → F)
    (middle : Fin b → F) (right : Fin c → F) :
    (p : SplitPort) × Option (splitChild (Fin a) (Fin b) (Fin c) p) → F
  | ⟨.before,none⟩ => main
  | ⟨.after,none⟩ => main
  | ⟨.branch,none⟩ => big
  | ⟨.before,some (.inl j)⟩ => left j
  | ⟨.before,some (.inr (.inl _))⟩ => big
  | ⟨.before,some (.inr (.inr j))⟩ => right j
  | ⟨.after,some (.inl j)⟩ => left j
  | ⟨.after,some (.inr (.inl j))⟩ => middle j
  | ⟨.after,some (.inr (.inr j))⟩ => right j
  | ⟨.branch,some j⟩ => middle j

lemma splitColor_corner {a b c : ℕ} (main big : F) (left : Fin a → F)
    (middle : Fin b → F) (right : Fin c → F)
    (z : (p : SplitPort) × Option (splitChild (Fin a) (Fin b) (Fin c) p)) :
    splitColor main big left middle right (splitMate z)=splitColor main big left middle right z := by
  rcases z with ⟨p,c⟩
  cases p <;> cases c with
  | none => rfl
  | some c => first | exact rfl | (rcases c with a|b|c <;> rfl)

def splittingDecoration {a b c : ℕ} (rev : Bool) (main big : F) (left : Fin a → F)
    (middle : Fin b → F) (right : Fin c → F) : Decoration (.splitting a b c rev) F := by
  cases rev
  · exact ⟨splitColor main big left middle right,splitColor_corner main big left middle right⟩
  · exact ⟨splitColor main big left middle right,splitColor_corner main big left middle right⟩

/-- Replacing names uniformly preserves all corner incidences, so a local recipe may be used when several of its named old facets coincide globally. -/
def Decoration.map {k : Kind} {G : Type} (d : Decoration k F) (f : F → G) : Decoration k G where
  color x := f (d.color x)
  corner x := congrArg f (d.corner x)

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_PortPatches
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
variable {V F : Type} {kind : V → VertexTable.Kind}

/-- A finite open template is given by explicit enumerations of all vertex ports. Internal wires match equal indices; the remaining ports are the interface. -/
structure PortPatch (kind : V → VertexTable.Kind) (I A B : Type) where
  plus : I ⊕ A ≃ PortAt kind true
  minus : I ⊕ B ≃ PortAt kind false
  internalArity : ∀ i, (kind (minus (.inl i)).val.1).arity (minus (.inl i)).val.2 =
    (kind (plus (.inl i)).val.1).arity (plus (.inl i)).val.2

namespace PortPatch
variable {I A B : Type} (P : PortPatch kind I A B)

/-- Closing the interface uses only an whole-port matching, never a matching of independent child germs. -/
def complete (e : A ≃ B)
    (h : ∀ a, (kind (P.minus (.inr (e a))).val.1).arity (P.minus (.inr (e a))).val.2 =
      (kind (P.plus (.inr a)).val.1).arity (P.plus (.inr a)).val.2) : PortWiring kind where
  wire := P.plus.symm |>.trans (Equiv.sumCongr (Equiv.refl I) e) |>.trans P.minus
  arity p := by
    obtain ⟨z,rfl⟩ := P.plus.surjective p
    have he : ((P.plus.symm.trans (Equiv.sumCongr (Equiv.refl I) e)).trans P.minus) (P.plus z)=
        P.minus ((Equiv.sumCongr (Equiv.refl I) e) z) := by simp
    have hg := congrArg (fun p : PortAt kind false => (kind p.val.1).arity p.val.2) he
    cases z with
    | inl i => exact hg.trans (P.internalArity i)
    | inr a => exact hg.trans (h a)

lemma complete_internal (e : A ≃ B)
    (h : ∀ a, (kind (P.minus (.inr (e a))).val.1).arity (P.minus (.inr (e a))).val.2 =
      (kind (P.plus (.inr a)).val.1).arity (P.plus (.inr a)).val.2) (i : I) :
    (P.complete e h).wire (P.plus (.inl i))=P.minus (.inl i) := by
  simp [complete]

lemma complete_external (e : A ≃ B)
    (h : ∀ a, (kind (P.minus (.inr (e a))).val.1).arity (P.minus (.inr (e a))).val.2 =
      (kind (P.plus (.inr a)).val.1).arity (P.plus (.inr a)).val.2) (a : A) :
    (P.complete e h).wire (P.plus (.inr a))=P.minus (.inr (e a)) := by
  simp [complete]

end PortPatch
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type} {k : Kind}

/-- Ordered list form of a local decoration; none is still the parent. -/
def Decoration.portColor (d : Decoration k F) (p : k.table.Port)
    (j : Option (Fin (k.arity p))) : F := d.color ⟨p,j.map (k.childEnumeration p).symm⟩

lemma Decoration.portColor_child (d : Decoration k F) (p : k.table.Port)
    (j : k.table.Child p) : d.portColor p (some (k.childEnumeration p j))=d.color ⟨p,some j⟩ := by
  dsimp only [Decoration.portColor,Option.map_some]
  rw [Equiv.symm_apply_apply]

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical

/-- An embedding, together with all unconsumed objects, is an exact disjoint partition. This is used on whole ports, never on independent child germs. -/
noncomputable def includeComplement {I P : Type} (f : I ↪ P) :
    I ⊕ {p : P // p∉Set.range f} ≃ P :=
  (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range f))

@[simp] lemma includeComplement_inl {I P : Type} (f : I ↪ P) (i : I) :
    includeComplement f (.inl i)=f i := rfl
@[simp] lemma includeComplement_inr {I P : Type} (f : I ↪ P)
    (p : {p : P // p∉Set.range f}) : includeComplement f (.inr p)=p.val := rfl

namespace PortPatch
variable {V I : Type} {k : V → VertexTable.Kind}
/-- A partial sewing, with every unused port left exposed exactly once. Injectivity prevents accidental multiple use of a repeated occurrence. -/
noncomputable def ofPartial (plus : I ↪ PortAt k true) (minus : I ↪ PortAt k false)
    (h : ∀ i, (k (minus i).val.1).arity (minus i).val.2=
      (k (plus i).val.1).arity (plus i).val.2) :
    PortPatch k I {p : PortAt k true // p∉Set.range plus}
      {p : PortAt k false // p∉Set.range minus} where
  plus := includeComplement plus
  minus := includeComplement minus
  internalArity := h
end PortPatch

namespace VertexTable
/-- The incoming/outgoing main ports at one allowed event. Every remaining port (the split branch) is still present in the original table. -/
def Kind.input : (k : Kind) → k.table.Port
  | .passage _ _ => false
  | .splitting _ _ _ false => .before
  | .splitting _ _ _ true => .after

def Kind.output : (k : Kind) → k.table.Port
  | .passage _ _ => true
  | .splitting _ _ _ false => .after
  | .splitting _ _ _ true => .before

@[simp] lemma Kind.input_endpoint (k : Kind) : k.table.endpoint k.input=true := by
  cases k with
  | passage m t => rfl
  | splitting a b c r => cases r <;> rfl
@[simp] lemma Kind.output_endpoint (k : Kind) : k.table.endpoint k.output=false := by
  cases k with
  | passage m t => rfl
  | splitting a b c r => cases r <;> rfl

lemma Kind.principal_corner (k : Kind) : k.table.mate ⟨k.input,none⟩=⟨k.output,none⟩ := by
  cases k with
  | passage m t => rfl
  | splitting a b c r => cases r <;> rfl
end VertexTable

namespace VariableGallery
open VertexTable
variable {l : ℕ} (kind : Fin (l+1) → Kind)

def input (v : Fin (l+1)) : PortAt kind true :=
  ⟨⟨v,(kind v).input⟩,(kind v).input_endpoint⟩
def output (v : Fin (l+1)) : PortAt kind false :=
  ⟨⟨v,(kind v).output⟩,(kind v).output_endpoint⟩

def internalPlus : Fin l ↪ PortAt kind true where
  toFun j := input kind j.succ
  inj' _ _ h := Fin.succ_inj.mp (congrArg (fun p => p.val.1) h)
def internalMinus : Fin l ↪ PortAt kind false where
  toFun j := output kind j.castSucc
  inj' _ _ h := Fin.castSucc_injective _ (congrArg (fun p => p.val.1) h)

variable (ha : ∀ j : Fin l, (kind j.castSucc).arity (kind j.castSucc).output=
  (kind j.succ).arity (kind j.succ).input)
/-- Variable-length path of split/merge/adjacent events. All side branches are part of its explicit interface, not discarded by the path. -/
noncomputable def patch := PortPatch.ofPartial (internalPlus kind) (internalMinus kind) ha

lemma first_exposed : input kind 0∉Set.range (internalPlus kind) := by
  rintro ⟨j,hj⟩
  have hh := congrArg (fun p => p.val.1.val) hj
  change j.val+1=0 at hh
  omega
lemma last_exposed : output kind (Fin.last l)∉Set.range (internalMinus kind) := by
  rintro ⟨j,hj⟩
  have hh := congrArg (fun p => p.val.1.val) hj
  change j.val=l at hh
  exact (Nat.ne_of_lt j.isLt) hh

/-- Lists must match in their order, including repetitions. -/
def ColorChain {F : Type} (d : (v : Fin (l+1)) → Decoration (kind v) F) : Prop :=
  ∀ (j : Fin l) (i : Option (Fin ((kind j.castSucc).arity (kind j.castSucc).output))),
    (d j.castSucc).portColor (kind j.castSucc).output i=
      (d j.succ).portColor (kind j.succ).input (i.map (finCongr (ha j)))

end VariableGallery
end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

def Decoration.children {k : Kind} (d : Decoration k F) (p : k.table.Port) : List F :=
  List.ofFn (fun j => d.portColor p (some j))

@[simp] lemma Decoration.children_length {k : Kind} (d : Decoration k F) (p : k.table.Port) :
    (d.children p).length=k.arity p := List.length_ofFn

lemma splitting_after_color_false {a b c : ℕ} (main big : F)
    (left : Fin a → F) (mid : Fin b → F) (right : Fin c → F) :
    (fun i => (splittingDecoration false main big left mid right).portColor .after (some i))=
      Fin.append left (Fin.append mid right) := by
  funext i
  obtain ⟨j,rfl⟩ := (Kind.childEnumeration (.splitting a b c false) .after).surjective i
  calc
    _ = (splittingDecoration false main big left mid right).color ⟨.after,some j⟩ :=
      Decoration.portColor_child (splittingDecoration false main big left mid right) .after j
    _ = _ := by
      change splitColor main big left mid right ⟨.after,some j⟩ =
        Fin.append left (Fin.append mid right) ((afterEnum a b c) j)
      rcases j with j|j|j <;>
        simp [splitColor,afterEnum,Fin.append_left,Fin.append_right]

lemma splitting_before_color_false {a b c : ℕ} (main big : F)
    (left : Fin a → F) (mid : Fin b → F) (right : Fin c → F) :
    (fun i => (splittingDecoration false main big left mid right).portColor .before (some i))=
      Fin.append left (Fin.append (fun _ : Fin 1 => big) right) := by
  funext i
  obtain ⟨j,rfl⟩ := (Kind.childEnumeration (.splitting a b c false) .before).surjective i
  calc
    _ = (splittingDecoration false main big left mid right).color ⟨.before,some j⟩ :=
      Decoration.portColor_child (splittingDecoration false main big left mid right) .before j
    _ = _ := by
      change splitColor main big left mid right ⟨.before,some j⟩ =
        Fin.append left (Fin.append (fun _ : Fin 1 => big) right) ((beforeEnum a c) j)
      rcases j with j|j|j <;>
        simp [splitColor,beforeEnum,Fin.append_left,Fin.append_right]

@[simp] lemma splitting_after_children_false {a b c : ℕ} (main big : F)
    (left : Fin a → F) (mid : Fin b → F) (right : Fin c → F) :
    (splittingDecoration false main big left mid right).children .after=
      List.ofFn left ++ (List.ofFn mid ++ List.ofFn right) := by
  calc
    _ = List.ofFn (Fin.append left (Fin.append mid right)) :=
      congrArg (@List.ofFn F (a+(b+c))) (splitting_after_color_false main big left mid right)
    _ = _ := by simp only [List.ofFn_fin_append]

@[simp] lemma splitting_before_children_false {a b c : ℕ} (main big : F)
    (left : Fin a → F) (mid : Fin b → F) (right : Fin c → F) :
    (splittingDecoration false main big left mid right).children .before=
      List.ofFn left ++ (big :: List.ofFn right) := by
  calc
    _ = List.ofFn (Fin.append left (Fin.append (fun _ : Fin 1 => big) right)) :=
      congrArg (@List.ofFn F (a+(1+c))) (splitting_before_color_false main big left mid right)
    _ = _ := by simp only [List.ofFn_fin_append] <;> simp

@[simp] lemma splitting_branch_children_false {a b c : ℕ} (main big : F)
    (left : Fin a → F) (mid : Fin b → F) (right : Fin c → F) :
    (splittingDecoration false main big left mid right).children .branch=List.ofFn mid := by
  rfl

lemma splitting_after_color_true {a b c : ℕ} (main big : F)
    (left : Fin a → F) (mid : Fin b → F) (right : Fin c → F) :
    (fun i => (splittingDecoration true main big left mid right).portColor .after (some i))=
      Fin.append left (Fin.append mid right) := by
  funext i
  obtain ⟨j,rfl⟩ := (Kind.childEnumeration (.splitting a b c true) .after).surjective i
  calc
    _ = (splittingDecoration true main big left mid right).color ⟨.after,some j⟩ :=
      Decoration.portColor_child (splittingDecoration true main big left mid right) .after j
    _ = _ := by
      change splitColor main big left mid right ⟨.after,some j⟩ =
        Fin.append left (Fin.append mid right) ((afterEnum a b c) j)
      rcases j with j|j|j <;>
        simp [splitColor,afterEnum,Fin.append_left,Fin.append_right]

lemma splitting_before_color_true {a b c : ℕ} (main big : F)
    (left : Fin a → F) (mid : Fin b → F) (right : Fin c → F) :
    (fun i => (splittingDecoration true main big left mid right).portColor .before (some i))=
      Fin.append left (Fin.append (fun _ : Fin 1 => big) right) := by
  funext i
  obtain ⟨j,rfl⟩ := (Kind.childEnumeration (.splitting a b c true) .before).surjective i
  calc
    _ = (splittingDecoration true main big left mid right).color ⟨.before,some j⟩ :=
      Decoration.portColor_child (splittingDecoration true main big left mid right) .before j
    _ = _ := by
      change splitColor main big left mid right ⟨.before,some j⟩ =
        Fin.append left (Fin.append (fun _ : Fin 1 => big) right) ((beforeEnum a c) j)
      rcases j with j|j|j <;>
        simp [splitColor,beforeEnum,Fin.append_left,Fin.append_right]

@[simp] lemma splitting_after_children_true {a b c : ℕ} (main big : F)
    (left : Fin a → F) (mid : Fin b → F) (right : Fin c → F) :
    (splittingDecoration true main big left mid right).children .after=
      List.ofFn left ++ (List.ofFn mid ++ List.ofFn right) := by
  calc
    _ = List.ofFn (Fin.append left (Fin.append mid right)) :=
      congrArg (@List.ofFn F (a+(b+c))) (splitting_after_color_true main big left mid right)
    _ = _ := by simp only [List.ofFn_fin_append]

@[simp] lemma splitting_before_children_true {a b c : ℕ} (main big : F)
    (left : Fin a → F) (mid : Fin b → F) (right : Fin c → F) :
    (splittingDecoration true main big left mid right).children .before=
      List.ofFn left ++ (big :: List.ofFn right) := by
  calc
    _ = List.ofFn (Fin.append left (Fin.append (fun _ : Fin 1 => big) right)) :=
      congrArg (@List.ofFn F (a+(1+c))) (splitting_before_color_true main big left mid right)
    _ = _ := by simp only [List.ofFn_fin_append] <;> simp

@[simp] lemma splitting_branch_children_true {a b c : ℕ} (main big : F)
    (left : Fin a → F) (mid : Fin b → F) (right : Fin c → F) :
    (splittingDecoration true main big left mid right).children .branch=List.ofFn mid := by
  rfl

/-- One split/merge slot in the source's ordered flag gallery. -/
def splitLists (rev : Bool) (main big : F) (left mid right : List F) :
    Decoration (.splitting left.length mid.length right.length rev) F :=
  splittingDecoration rev main big left.get mid.get right.get

@[simp] lemma splitLists_input (rev : Bool) (main big : F) (left mid right : List F) :
    (splitLists rev main big left mid right).children
      (Kind.splitting left.length mid.length right.length rev).input=
      if rev then left++(mid++right) else left++big::right := by
  cases rev <;> simp only [splitLists,Kind.input,Bool.false_eq_true,↓reduceIte,
    splitting_before_children_false,splitting_after_children_true,List.ofFn_get]
@[simp] lemma splitLists_output (rev : Bool) (main big : F) (left mid right : List F) :
    (splitLists rev main big left mid right).children
      (Kind.splitting left.length mid.length right.length rev).output=
      if rev then left++big::right else left++(mid++right) := by
  cases rev <;> simp only [splitLists,Kind.output,Bool.false_eq_true,↓reduceIte,
    splitting_after_children_false,splitting_before_children_true,List.ofFn_get]
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

/-- A step records the permitted vertex and all of its ports; the two lists only designate the main band through that vertex. Branch ports are not removed or identified. -/
structure OrderedStep (parent : F) (before after : List F) where
  kind : Kind
  decoration : Decoration kind F
  input_parent : decoration.portColor kind.input none=parent
  output_parent : decoration.portColor kind.output none=parent
  input_children : decoration.children kind.input=before
  output_children : decoration.children kind.output=after

inductive OrderedChain (parent : F) : List F → List F → Type
  | refl (l : List F) : OrderedChain parent l l
  | step {a b c : List F} : OrderedStep parent a b → OrderedChain parent b c →
      OrderedChain parent a c

/-- An split vertex, retaining its branch with its fine ordered grades. -/
def OrderedStep.split (parent big : F) (left mid right : List F) :
    OrderedStep parent (left++big::right) (left++(mid++right)) where
  kind := .splitting left.length mid.length right.length false
  decoration := splitLists false parent big left mid right
  input_parent := rfl
  output_parent := rfl
  input_children := by simp
  output_children := by simp

/-- Reversal retains the same three whole ports, with all their orientations reversed according to the source merge convention. -/
def OrderedStep.merge (parent big : F) (left mid right : List F) :
    OrderedStep parent (left++(mid++right)) (left++big::right) where
  kind := .splitting left.length mid.length right.length true
  decoration := splitLists true parent big left mid right
  input_parent := rfl
  output_parent := rfl
  input_children := by simp
  output_children := by simp

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_FlagGalleries
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

lemma matrix_list {m n : ℕ} (f : Fin m → Fin n → F) :
    List.ofFn (fun k : Fin (m*n) =>
      f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)=
      (List.ofFn fun i => List.ofFn (f i)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h : (⟨i.val*n+j.val,by nlinarith [Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt), j.isLt]⟩ : Fin (m*n))=finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*n+j.val=j.val+n*i.val
    ac_rfl
  rw [h,Equiv.symm_apply_apply]

/-- The row/column enumeration of the same intersection blocks. -/
def gridTranspose (m n : ℕ) : Fin (m*n) ≃ Fin (n*m) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

/-- Finite sequence of states and vertex tables. States do not impose extra conditions on solutions: they are the ordered facet names computed by the split/permutation/merge recipe. -/
structure OrderedWalk (parent : F) (a b : List F) where
  length : ℕ
  state : Fin (length+1) → List F
  vertex : (i : Fin length) → OrderedStep parent (state i.castSucc) (state i.succ)
  first : state 0=a
  last : state (Fin.last length)=b

namespace OrderedWalk
variable {parent : F} {a b c : List F}
def refl (a : List F) : OrderedWalk parent a a where
  length := 0
  state _ := a
  vertex i := Fin.elim0 i
  first := rfl
  last := rfl

def cons (s : OrderedStep parent a b) (w : OrderedWalk parent b c) :
    OrderedWalk parent a c where
  length := w.length+1
  state := Fin.cases a w.state
  vertex := Fin.cases
    (by change OrderedStep parent a (w.state 0); rw [w.first]; exact s)
    (fun j => by simpa using w.vertex j)
  first := rfl
  last := by change w.state (Fin.last w.length)=c; exact w.last
end OrderedWalk

namespace OrderedChain
variable {parent : F}
def walk : {a b : List F} → OrderedChain parent a b → OrderedWalk parent a b
  | _,_,.refl a => .refl a
  | _,_,.step s p => (walk p).cons s
end OrderedChain

lemma children_ext {k h : Kind} (d : Decoration k F) (e : Decoration h F)
    (p : k.table.Port) (q : h.table.Port) (he : d.children p=e.children q)
    (hc : k.arity p=h.arity q) (i : Fin (k.arity p)) :
    d.portColor p (some i)=e.portColor q (some (finCongr hc i)) := by
  have hh := congrArg (fun l : List F => l[i.val]?) he
  have hiq : i.val<h.arity q := hc ▸ i.isLt
  simp only [Decoration.children,List.getElem?_ofFn,dif_pos i.isLt,dif_pos hiq] at hh
  exact Option.some.inj hh

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

/-- Entire finite band, including all split branch ports. The exposed ports are the complement of the internal sewing, not chosen subsets. -/
structure RealizedBand (parent : F) (a b : List F) where
  length : ℕ
  kind : Fin (length+1) → Kind
  decoration : (v : Fin (length+1)) → Decoration (kind v) F
  arity_match : ∀ j : Fin length, (kind j.castSucc).arity (kind j.castSucc).output=
    (kind j.succ).arity (kind j.succ).input
  color_match : VariableGallery.ColorChain kind arity_match decoration
  input_parent : (decoration 0).portColor (kind 0).input none=parent
  output_parent : (decoration (Fin.last length)).portColor (kind (Fin.last length)).output none=parent
  input_children : (decoration 0).children (kind 0).input=a
  output_children : (decoration (Fin.last length)).children (kind (Fin.last length)).output=b

namespace RealizedBand
variable {parent : F} {a b : List F}
noncomputable def patch (B : RealizedBand parent a b) :=
  VariableGallery.patch B.kind B.arity_match
end RealizedBand

namespace OrderedWalk
variable {parent : F} {a b : List F}
/-- An identity vertex is retained even for an empty walk, so the resulting band always has two exposed main ports and loses no branch occurrence. -/
def headIdentity (w : OrderedWalk parent a b) : OrderedWalk parent a b :=
  w.cons {
    kind := .passage a.length .continuation
    decoration := passageDecoration .continuation parent a.get
    input_parent := rfl
    output_parent := rfl
    input_children := by change List.ofFn a.get=a; exact List.ofFn_get a
    output_children := by change List.ofFn a.get=a; exact List.ofFn_get a }

noncomputable def realize (w : OrderedWalk parent a b) : RealizedBand parent a b := by
  let v := w.headIdentity
  let k : Fin (w.length+1) → Kind := fun j => (v.vertex j).kind
  let d : (j : Fin (w.length+1)) → Decoration (k j) F := fun j => (v.vertex j).decoration
  have he (j : Fin w.length) :
      (d j.castSucc).children (k j.castSucc).output = (d j.succ).children (k j.succ).input := by
    rw [(v.vertex j.castSucc).output_children,(v.vertex j.succ).input_children]
    rfl
  have ha (j : Fin w.length) : (k j.castSucc).arity (k j.castSucc).output =
      (k j.succ).arity (k j.succ).input := by
    simpa only [Decoration.children_length] using congrArg List.length (he j)
  refine ⟨w.length,k,d,ha,?_,(v.vertex (0 : Fin (w.length+1))).input_parent,
    (v.vertex (Fin.last w.length)).output_parent,?_,?_⟩
  · intro j i
    cases i with
    | none => exact (v.vertex j.castSucc).output_parent.trans (v.vertex j.succ).input_parent.symm
    | some i => exact children_ext (d j.castSucc) (d j.succ) _ _ (he j) (ha j) i
  · exact (v.vertex (0 : Fin (w.length+1))).input_children.trans v.first
  · exact (v.vertex (Fin.last w.length)).output_children.trans v.last
end OrderedWalk

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type} (r : F → ℕ)

def listRank (l : List F) : ℕ := (l.map r).sum
@[simp] lemma listRank_nil : listRank r []=0 := rfl
@[simp] lemma listRank_cons (f : F) (l : List F) : listRank r (f::l)=r f+listRank r l := rfl
@[simp] lemma listRank_append (l k : List F) : listRank r (l++k)=listRank r l+listRank r k := by
  simp [listRank]
@[simp] lemma listRank_ofFn {n : ℕ} (f : Fin n → F) : listRank r (List.ofFn f)=∑ i,r (f i) := by
  simp [listRank,List.sum_ofFn]

/-- Rank conservation on every ordered port (including side branches). -/
def Decoration.Conservative {k : Kind} (d : Decoration k F) : Prop :=
  ∀ p, r (d.portColor p none)=listRank r (d.children p)

lemma Decoration.conservative_iff {k : Kind} (d : Decoration k F) :
    d.Conservative r ↔ ∀ p, r (d.color ⟨p,none⟩)=∑ j,r (d.color ⟨p,some j⟩) := by
  have h (p : k.table.Port) : listRank r (d.children p)=∑ j,r (d.color ⟨p,some j⟩) := by
    rw [Decoration.children,listRank_ofFn]
    symm
    apply Fintype.sum_equiv (k.childEnumeration p)
    intro j
    exact congrArg r (d.portColor_child p j).symm
  simp only [Decoration.Conservative,h]
  rfl

lemma splitLists_conservative (rev : Bool) (parent big : F) (left mid right : List F)
    (hp : r parent=listRank r (left++big::right)) (hm : r big=listRank r mid) :
    (splitLists rev parent big left mid right).Conservative r := by
  cases rev <;> intro p <;> cases p
  all_goals simp only [splitLists, splitting_after_children_false,
    splitting_before_children_false,splitting_branch_children_false,
    splitting_after_children_true,splitting_before_children_true,
    splitting_branch_children_true,List.ofFn_get]
  all_goals first
    | exact hp
    | exact hm
    | (change r parent=listRank r (left++(mid++right));
       simpa only [listRank_append,listRank_cons,hm] using hp)

lemma passage_conservative (parent : F) {n : ℕ} (t : Passage n) (f : Fin n → F)
    (h : r parent=listRank r (List.ofFn f)) : (passageDecoration t parent f).Conservative r := by
  intro p
  cases p
  · exact h
  · change r parent=listRank r (List.ofFn (f ∘ t.permutation.symm))
    simp only [listRank_ofFn] at *
    exact h.trans (Equiv.sum_comp t.permutation.symm (fun i => r (f i))).symm

/-- A finite ranked gallery. The constructor stores a verified vertex, not a geometric bundle hypothesis; lengths and unused ports remain explicit. -/
inductive RankedChain (parent : F) : List F → List F → Type
  | refl (a : List F) : RankedChain parent a a
  | step {a b c : List F} (s : OrderedStep parent a b)
      (hs : s.decoration.Conservative r) (p : RankedChain parent b c) : RankedChain parent a c

namespace RankedChain
variable {r} {parent : F}
def forget : {a b : List F} → RankedChain r parent a b → OrderedChain parent a b
  | _,_,.refl a => .refl a
  | _,_,.step s _ p => .step s p.forget

def trans : {a b c : List F} → RankedChain r parent a b → RankedChain r parent b c → RankedChain r parent a c
  | _,_,_,.refl _,q => q
  | _,_,_,.step s hs p,q => .step s hs (p.trans q)

def single {a b : List F} (s : OrderedStep parent a b) (hs : s.decoration.Conservative r) :
    RankedChain r parent a b := .step s hs (.refl _)

def split (big : F) (left mid right : List F)
    (hp : r parent=listRank r (left++big::right)) (hm : r big=listRank r mid) :
    RankedChain r parent (left++big::right) (left++(mid++right)) :=
  single (OrderedStep.split parent big left mid right)
    (splitLists_conservative r false parent big left mid right hp hm)

def merge (big : F) (left mid right : List F)
    (hp : r parent=listRank r (left++big::right)) (hm : r big=listRank r mid) :
    RankedChain r parent (left++(mid++right)) (left++big::right) :=
  single (OrderedStep.merge parent big left mid right)
    (splitLists_conservative r true parent big left mid right hp hm)

end RankedChain
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type} (r : F → ℕ)

lemma listRank_flatten (rows : List (List F)) :
    listRank r rows.flatten=(rows.map (listRank r)).sum := by
  induction rows with
  | nil => rfl
  | cons l rows ih => simp only [List.flatten_cons,listRank_append,List.map_cons,List.sum_cons,ih]

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type} {r : F → ℕ} {parent : F}
namespace OrderedWalk
variable {a b c : List F}
def Conservative (w : OrderedWalk parent a b) : Prop := ∀ j,(w.vertex j).decoration.Conservative r

lemma conservative_cons (s : OrderedStep parent a b) (w : OrderedWalk parent b c)
    (hs : s.decoration.Conservative r) (hw : w.Conservative (r:=r)) :
    (w.cons s).Conservative (r:=r) := by
  rcases w with ⟨l,state,vertex,first,last⟩
  subst b
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hs
  · exact hw i

lemma conservative_headIdentity (w : OrderedWalk parent a b)
    (hw : w.Conservative (r:=r)) (hp : r parent=listRank r a) :
    w.headIdentity.Conservative (r:=r) := by
  apply conservative_cons _ _ ?_ hw
  exact passage_conservative r parent (.continuation (m:=a.length)) a.get
    (by simpa only [List.ofFn_get] using hp)

lemma realize_conservative (w : OrderedWalk parent a b)
    (hw : w.Conservative (r:=r)) (hp : r parent=listRank r a) :
    ∀ v,(w.realize.decoration v).Conservative r :=
  w.conservative_headIdentity hw hp
end OrderedWalk

namespace RankedChain
lemma walk_conservative {a b : List F} (p : RankedChain r parent a b) :
    p.forget.walk.Conservative (r:=r) := by
  induction p with
  | refl a => intro j; exact Fin.elim0 j
  | step s hs p ih => exact OrderedWalk.conservative_cons s p.forget.walk hs ih
end RankedChain

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties
open scoped Classical

/-- All blocks in a rectangular lower-left prefix. -/
def flagGridSum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : ℕ → ℕ → Submodule K V) (i j : ℕ) : Submodule K V :=
  ⨆ (x : Fin i) (y : Fin j), W x.val y.val


lemma fin_iSup_castSucc {L : Type*} [CompleteLattice L] {n : ℕ}
    (f : Fin (n+1) → L) : (⨆ x, f x)=(⨆ x : Fin n, f x.castSucc) ⊔ f (Fin.last n) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    refine Fin.lastCases ?_ (fun y => ?_) x
    · exact le_sup_right
    · exact (le_iSup (fun y : Fin n => f y.castSucc) y).trans le_sup_left
  · apply sup_le
    · exact iSup_le fun x => le_iSup f x.castSucc
    · exact le_iSup f (Fin.last n)

lemma flagGridSum_corner {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : ℕ → ℕ → Submodule K V) (i j : ℕ) :
    flagGridSum W (i+1) (j+1)=
      flagGridSum W i (j+1) ⊔ flagGridSum W (i+1) j ⊔ W i j := by
  simp only [flagGridSum,fin_iSup_castSucc,Fin.val_castSucc,Fin.val_last,iSup_sup_eq]
  simp [sup_assoc,sup_left_comm,sup_comm]

lemma twoFlagGrid_choose {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F H : ℕ → Submodule K V) (hF : Monotone F) (hH : Monotone H) :
    ∃ W : ℕ → ℕ → Submodule K V, ∀ i j,
      Disjoint ((F i ⊓ H (j+1)) ⊔ (F (i+1) ⊓ H j)) (W i j) ∧
      ((F i ⊓ H (j+1)) ⊔ (F (i+1) ⊓ H j)) ⊔ W i j=F (i+1) ⊓ H (j+1) := by
  have h i j : ∃ P : Submodule K V,
      Disjoint ((F i ⊓ H (j+1)) ⊔ (F (i+1) ⊓ H j)) P ∧
      ((F i ⊓ H (j+1)) ⊔ (F (i+1) ⊓ H j)) ⊔ P=F (i+1) ⊓ H (j+1) := by
    apply IsModularLattice.exists_disjoint_and_sup_eq
    exact sup_le (inf_le_inf (hF (by omega)) le_rfl) (inf_le_inf le_rfl (hH (by omega)))
  choose W hW using h
  exact ⟨W,hW⟩

lemma twoFlagGrid_spans {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F H : ℕ → Submodule K V) (hF0 : F 0=⊥) (hH0 : H 0=⊥)
    (W : ℕ → ℕ → Submodule K V)
    (hW : ∀ i j, ((F i ⊓ H (j+1)) ⊔ (F (i+1) ⊓ H j)) ⊔ W i j=F (i+1) ⊓ H (j+1)) :
    ∀ i j, F i ⊓ H j=flagGridSum W i j := by
  intro i
  induction i with
  | zero => intro j; simp [hF0,flagGridSum,iSup_of_empty]
  | succ i ih =>
    intro j
    induction j with
    | zero => simp [hH0,flagGridSum,iSup_of_empty]
    | succ j ihj =>
      rw [← hW i j,ih (j+1),ihj,← flagGridSum_corner]

lemma twoFlagGrid_dim_corner {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (F H : ℕ → Submodule K V) (hF : Monotone F) (hH : Monotone H)
    (W : ℕ → ℕ → Submodule K V)
    (hW : ∀ i j, Disjoint ((F i ⊓ H (j+1)) ⊔ (F (i+1) ⊓ H j)) (W i j) ∧
      ((F i ⊓ H (j+1)) ⊔ (F (i+1) ⊓ H j)) ⊔ W i j=F (i+1) ⊓ H (j+1)) (i j : ℕ) :
    Module.finrank K ↥(F (i+1) ⊓ H (j+1)) + Module.finrank K ↥(F i ⊓ H j) =
      Module.finrank K ↥(F i ⊓ H (j+1))+Module.finrank K ↥(F (i+1) ⊓ H j)+
        Module.finrank K (W i j) := by
  have hi : (F i ⊓ H (j+1)) ⊓ (F (i+1) ⊓ H j)=F i ⊓ H j := by
    rw [inf_inf_inf_comm,inf_eq_left.mpr (hF (by omega)),inf_eq_right.mpr (hH (by omega))]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    ((F i ⊓ H (j+1)) ⊔ (F (i+1) ⊓ H j)) (W i j)
  rw [(hW i j).1.eq_bot,(hW i j).2] at h1
  simp only [finrank_bot,add_zero] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (F i ⊓ H (j+1)) (F (i+1) ⊓ H j)
  rw [hi] at h2
  omega

lemma grid_sum_corner (d : ℕ → ℕ → ℕ) (i j : ℕ) :
    (∑ x : Fin (i+1), ∑ y : Fin (j+1), d x.val y.val) +
      (∑ x : Fin i, ∑ y : Fin j, d x.val y.val) =
    (∑ x : Fin i, ∑ y : Fin (j+1), d x.val y.val) +
      (∑ x : Fin (i+1), ∑ y : Fin j, d x.val y.val)+d i j := by
  simp only [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,Finset.sum_add_distrib]
  omega

lemma grid_sum_unique (d w : ℕ → ℕ → ℕ) (hd0 : ∀ j, d 0 j=0) (hd1 : ∀ i, d i 0=0)
    (hw : ∀ i j, d (i+1) (j+1)+ d i j=d i (j+1)+d (i+1) j+w i j) :
    ∀ i j, (∑ x : Fin i, ∑ y : Fin j, w x.val y.val)=d i j := by
  intro i
  induction i with
  | zero => intro j; simp [hd0]
  | succ i ih =>
    intro j
    induction j with
    | zero => simp [hd1]
    | succ j ihj =>
      have hs := grid_sum_corner w i j
      rw [ih j,ih (j+1),ihj] at hs
      have hc := hw i j
      omega

def finiteSubmoduleSum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] (P : ι → Submodule K V) : ((i:ι) → P i) →ₗ[K] V where
  toFun v := ∑ i, (v i : V)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum]

lemma finiteSubmoduleSum_surjective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] (P : ι → Submodule K V) (hP : iSup P=⊤) :
    Function.Surjective (finiteSubmoduleSum P) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hP]
  refine iSup_le fun i => ?_
  intro v hv
  refine ⟨Pi.single i ⟨v,hv⟩,?_⟩
  change (∑ j, ((Pi.single i ⟨v,hv⟩ : (k:ι) → P k) j : V))=v
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    rfl
  · simp


/-- Every pair of finite flags has one simultaneous free splitting, including flags with repeated terms/zero blocks. -/
theorem two_flag_common_splitting
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (F H : ℕ → Submodule K V) (hF : Monotone F) (hH : Monotone H)
    (hF0 : F 0=⊥) (hH0 : H 0=⊥) (n m : ℕ) (hFn : F n=⊤) (hHm : H m=⊤) :
    ∃ W : ℕ → ℕ → Submodule K V,
      (∀ i j, F i ⊓ H j=flagGridSum W i j) ∧
      Function.Bijective (fun v : (p : Fin n × Fin m) → W p.1.val p.2.val =>
        ∑ p, (v p : V)) := by
  obtain ⟨W,hW⟩ := twoFlagGrid_choose F H hF hH
  have hspan := twoFlagGrid_spans F H hF0 hH0 W (fun i j => (hW i j).2)
  refine ⟨W,hspan,?_⟩
  let P : Fin n × Fin m → Submodule K V := fun p => W p.1.val p.2.val
  have hP : iSup P=⊤ := by
    change (⨆ p : Fin n × Fin m, W p.1.val p.2.val)=⊤
    rw [iSup_prod]
    change flagGridSum W n m=⊤
    rw [← hspan,hFn,hHm,inf_top_eq]
  have hsurj := finiteSubmoduleSum_surjective P hP
  have hdim : Module.finrank K ((p : Fin n × Fin m) → P p)=Module.finrank K V := by
    rw [Module.finrank_pi_fintype]
    change (∑ p : Fin n × Fin m, Module.finrank K (W p.1.val p.2.val))=_
    rw [Fintype.sum_prod_type]
    have hsum := grid_sum_unique
      (fun i j => Module.finrank K ↥(F i ⊓ H j))
      (fun i j => Module.finrank K (W i j))
      (by intro j; simp [hF0]) (by intro i; simp [hH0])
      (twoFlagGrid_dim_corner F H hF hH W hW) n m
    change (∑ x : Fin n, ∑ y : Fin m, Module.finrank K (W x.val y.val)) =
      Module.finrank K ↥(F n ⊓ H m) at hsum
    rw [hFn,hHm,inf_top_eq] at hsum
    simpa using hsum
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨hinj,hsurj⟩
end IntegralCharacterVarieties

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_ComplementaryPatches
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.TwoFlagBand
open scoped Classical
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {n m r : ℕ}

/-- Finite, exhaustive intersection-rank indexing set. Zero blocks and repeated flag terms are retained at this stage, rather than excluded by genericity. -/
def RankShape (n m r : ℕ) :=
  {d : Fin n × Fin m → Fin (r+1) // ∑ p, (d p).val=r}

instance instFintypeRankShape (n m r : ℕ) : Fintype (RankShape n m r) := by
  unfold RankShape
  infer_instance

abbrev BlockCoordinates (K : Type*) (d : RankShape n m r) :=
  (p : Fin n × Fin m) → Fin ((d.val p).val) → K

def coordinateBlock (d : RankShape n m r) (p : Fin n × Fin m) :
    Submodule K (BlockCoordinates K d) :=
  LinearMap.range (LinearMap.single K (fun q => Fin ((d.val q).val) → K) p : (Fin ((d.val p).val) → K) →ₗ[K] BlockCoordinates K d)

def boundedGrid {n m : ℕ} (P : Fin n × Fin m → Submodule K V) (i j : ℕ) : Submodule K V :=
  ⨆ (p : Fin n × Fin m) (_ : p.1.val < i ∧ p.2.val < j), P p

omit [FiniteDimensional K V] in
lemma boundedGrid_eq (W : ℕ → ℕ → Submodule K V) {n m i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) :
    boundedGrid (fun p : Fin n × Fin m => W p.1.val p.2.val) i j=flagGridSum W i j := by
  unfold boundedGrid flagGridSum
  apply le_antisymm
  · apply iSup_le
    intro p
    apply iSup_le
    intro hp
    exact le_iSup_of_le (⟨p.1.val,hp.1⟩ : Fin i)
      (le_iSup (fun y : Fin j => W p.1.val y.val) ⟨p.2.val,hp.2⟩)
  · apply iSup_le
    intro x
    apply iSup_le
    intro y
    exact le_iSup_of_le ((⟨x.val,lt_of_lt_of_le x.isLt hi⟩,⟨y.val,lt_of_lt_of_le y.isLt hj⟩) : Fin n × Fin m)
      (le_iSup_of_le (show x.val < i ∧ y.val < j from ⟨x.isLt,y.isLt⟩) le_rfl)

omit [FiniteDimensional K V] in
lemma finiteSubmoduleSum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Submodule K V) (p : ι) (v : P p) :
    finiteSubmoduleSum P (Pi.single p v)=v.val := by
  change (∑ q, ((Pi.single p v : (q:ι) → P q) q : V))=v.val
  rw [Finset.sum_eq_single p]
  · rw [Pi.single_eq_same]
  · intro q _ hqp
    rw [Pi.single_eq_of_ne hqp]
    rfl
  · simp

omit [FiniteDimensional K V] in
lemma piEquiv_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module K (A i)] [∀ i, Module K (B i)]
    (e : ∀ i, A i ≃ₗ[K] B i) (p : ι) (v : A p) :
    LinearEquiv.piCongrRight e (Pi.single p v)=Pi.single p (e p v) := by
  funext q
  by_cases h : q=p
  · subst q
    simp only [LinearEquiv.piCongrRight_apply,Pi.single_eq_same]
  · simp only [LinearEquiv.piCongrRight_apply,Pi.single_eq_of_ne h,map_zero]

/-- Every pair of finite flags is in one of these finitely many split matrix charts. There is no regularity, opposite-flags, or strict-rank premise. -/
theorem finite_shape_frame_covers
    (F H : ℕ → Submodule K V) (hF : Monotone F) (hH : Monotone H)
    (hF0 : F 0=⊥) (hH0 : H 0=⊥) (n m : ℕ) (hFn : F n=⊤) (hHm : H m=⊤) :
    ∃ (d : RankShape n m (Module.finrank K V)) (e : BlockCoordinates K d ≃ₗ[K] V),
      ∀ i j, i ≤ n → j ≤ m →
        F i ⊓ H j=boundedGrid (fun p => (coordinateBlock d p).map e.toLinearMap) i j := by
  obtain ⟨W,hspan,hbij⟩ := two_flag_common_splitting F H hF hH hF0 hH0 n m hFn hHm
  let P : Fin n × Fin m → Submodule K V := fun p => W p.1.val p.2.val
  let sumEquiv : ((p : Fin n × Fin m) → P p) ≃ₗ[K] V :=
    LinearEquiv.ofBijective (finiteSubmoduleSum P) hbij
  have hs : (∑ p,Module.finrank K (P p))=Module.finrank K V := by
    rw [← Module.finrank_pi_fintype]
    exact sumEquiv.finrank_eq
  let dim : Fin n × Fin m → Fin (Module.finrank K V+1) :=
    fun p => ⟨Module.finrank K (P p),Nat.lt_succ_of_le (P p).finrank_le⟩
  let d : RankShape n m (Module.finrank K V) := ⟨dim,hs⟩
  let basisMap : (p : Fin n × Fin m) → (Fin ((d.val p).val) → K) ≃ₗ[K] P p :=
    fun p => (Module.finBasis K (P p)).equivFun.symm
  let e : BlockCoordinates K d ≃ₗ[K] V :=
    (LinearEquiv.piCongrRight basisMap).trans sumEquiv
  have he (p : Fin n × Fin m) (v : Fin ((d.val p).val) → K) :
      e (Pi.single p v)=(basisMap p v).val := by
    change sumEquiv (LinearEquiv.piCongrRight basisMap (Pi.single p v))=_
    rw [piEquiv_single]
    exact finiteSubmoduleSum_single P p _
  have hblock (p : Fin n × Fin m) : (coordinateBlock d p).map e.toLinearMap=P p := by
    apply le_antisymm
    · rintro v ⟨u,⟨w,rfl⟩,rfl⟩
      change e (Pi.single p w) ∈ P p
      rw [he]
      exact (basisMap p w).property
    · intro v hv
      refine ⟨Pi.single p ((basisMap p).symm ⟨v,hv⟩),⟨_,rfl⟩,?_⟩
      change e (Pi.single p ((basisMap p).symm ⟨v,hv⟩))=v
      rw [he,LinearEquiv.apply_symm_apply]
  refine ⟨d,e,?_⟩
  intro i j hi hj
  simp only [hblock]
  rw [boundedGrid_eq W hi hj]
  exact hspan i j

end IntegralCharacterVarieties.TwoFlagBand


namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
variable {V F : Type} {kind : V → Kind}
namespace PortWiring
variable (W : PortWiring kind) (d : (v : V) → Decoration (kind v) F)

lemma castFin_val {n m : ℕ} (h : n=m) (i : Fin n) :
    (h ▸ i : Fin m).val=i.val := by subst m; rfl

end PortWiring
end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable

/-- Numerical side labels are injective because the finite arity is retained by the seam itself. Used only to discharge dependent casts at sewing. -/
def sideNumber {S : Type} {arity : S → ℕ} (z : Side S arity) : S × Option ℕ :=
  (z.1,z.2.map Fin.val)

lemma sideNumber_injective {S : Type} {arity : S → ℕ} :
    Function.Injective (@sideNumber S arity) := by
  rintro ⟨s,c⟩ ⟨t,d⟩ h
  have hst : s=t := congrArg Prod.fst h
  subst t
  apply congrArg (Sigma.mk s)
  have hcd : c.map Fin.val=d.map Fin.val := congrArg Prod.snd h
  cases c <;> cases d <;> simp_all only [Option.map_none,Option.map_some,Option.some.injEq,
    reduceCtorEq,Fin.val_inj]

namespace PortWiring
variable {V F : Type} {kind : V → Kind} (W : PortWiring kind)

lemma sideOf_number (x : LocalEnd V kind) : sideNumber (W.sideOf x)=
    ((W.endOf ⟨x.1,x.2.1⟩).1,x.2.2.map (fun j => ((kind x.1).childEnumeration x.2.1 j).val)) := by
  dsimp only [sideNumber,sideOf]
  congr 1
  cases x.2.2 <;> simp only [Option.map_none,Option.map_some,castFin_val]

lemma sideOf_eq (x y : LocalEnd V kind)
    (hp : (W.endOf ⟨x.1,x.2.1⟩).1=(W.endOf ⟨y.1,y.2.1⟩).1)
    (hc : x.2.2.map (fun j => ((kind x.1).childEnumeration x.2.1 j).val)=
      y.2.2.map (fun j => ((kind y.1).childEnumeration y.2.1 j).val)) :
    W.sideOf x=W.sideOf y := by
  apply sideNumber_injective
  rw [W.sideOf_number,W.sideOf_number,hp,hc]

lemma finCongr_eq_cast {n m : ℕ} (h : n=m) (i : Fin n) : finCongr h i=h ▸ i := by
  subst m
  rfl

lemma realize_assemble (facet : Side W.Seam W.seamArity → F)
    (h : ∀ x, facet (W.sideOf (localMate x))=facet (W.sideOf x)) (x : LocalEnd V kind) :
    (W.assemble facet h).realize x=(W.sideOf x,(kind x.1).table.endpoint x.2.1) := by
  calc
    _ = _ := (W.assemble facet h).realize_apply x
    _ = _ := ?_
  apply Prod.ext
  · dsimp only [PortAssembly.childEquiv,assemble,sideOf]
    congr 1
    cases x.2.2 with
    | none => rfl
    | some j =>
      apply congrArg some
      exact finCongr_eq_cast _ _
  · exact W.endpoint _


lemma boundaryNext_local (facet : Side W.Seam W.seamArity → F)
    (h : ∀ x, facet (W.sideOf (localMate x))=facet (W.sideOf x))
    (x : LocalEnd V kind)
    (he : (kind x.1).table.endpoint x.2.1=x.2.2.isNone) :
    (W.assemble facet h).vertexAssembly.corners.boundaryNext (W.sideOf x)=
      W.sideOf (localMate x) := by
  have hx : (W.assemble facet h).realize x=finish (W.sideOf x) := by
    rw [W.realize_assemble]
    apply Prod.ext
    · rfl
    rw [he]
    dsimp only [finish,positive,sideOf]
    cases x.2.2 <;> rfl
  change ((W.assemble facet h).realize
    (localMate ((W.assemble facet h).realize.symm (finish (W.sideOf x))))).1=_
  have hi : (W.assemble facet h).realize.symm (finish (W.sideOf x))=x := by
    rw [← hx]
    exact (W.assemble facet h).realize.symm_apply_apply x
  calc
    _ = ((W.assemble facet h).realize (localMate x)).1 :=
      congrArg (fun z => ((W.assemble facet h).realize (localMate z)).1) hi
    _ = _ := congrArg Prod.fst (W.realize_assemble facet h (localMate x))

end PortWiring
end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable

/-- Separate copies of every vertex and port are retained under replacement. Even two uses of the very same template have disjoint sigma-indexed vertices. -/
def familyKind {T : Type} {V : T → Type} (k : (t : T) → V t → Kind) :
    ((t : T) × V t) → Kind := fun z => k z.1 z.2

def familyPortEquiv {T : Type} {V : T → Type} (k : (t : T) → V t → Kind) (b : Bool) :
    ((t : T) × PortAt (k t) b) ≃ PortAt (familyKind k) b where
  toFun z := ⟨⟨⟨z.1,z.2.val.1⟩,z.2.val.2⟩,z.2.property⟩
  invFun z := ⟨z.val.1.1,⟨⟨z.val.1.2,z.val.2⟩,z.property⟩⟩
  left_inv := by rintro ⟨t,⟨⟨v,p⟩,h⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨t,v⟩,p⟩,h⟩; rfl

namespace PortPatch
variable {T : Type} {V I A B : T → Type} {k : (t : T) → V t → Kind}
variable (P : (t : T) → PortPatch (k t) (I t) (A t) (B t))

/-- A finite collection of open templates, before interface sewing. Internal seams never acquire identifications between different copies. -/
def family : PortPatch (familyKind k) ((t : T) × I t) ((t : T) × A t) ((t : T) × B t) where
  plus := (Equiv.sigmaSumDistrib I A).symm |>.trans
    (Equiv.sigmaCongrRight (fun t => (P t).plus)) |>.trans (familyPortEquiv k true)
  minus := (Equiv.sigmaSumDistrib I B).symm |>.trans
    (Equiv.sigmaCongrRight (fun t => (P t).minus)) |>.trans (familyPortEquiv k false)
  internalArity z := (P z.1).internalArity z.2

@[simp] lemma family_plus_internal (t : T) (i : I t) :
    (family P).plus (.inl ⟨t,i⟩)=familyPortEquiv k true ⟨t,(P t).plus (.inl i)⟩ := rfl
@[simp] lemma family_minus_internal (t : T) (i : I t) :
    (family P).minus (.inl ⟨t,i⟩)=familyPortEquiv k false ⟨t,(P t).minus (.inl i)⟩ := rfl
@[simp] lemma family_plus_external (t : T) (a : A t) :
    (family P).plus (.inr ⟨t,a⟩)=familyPortEquiv k true ⟨t,(P t).plus (.inr a)⟩ := rfl
@[simp] lemma family_minus_external (t : T) (b : B t) :
    (family P).minus (.inr ⟨t,b⟩)=familyPortEquiv k false ⟨t,(P t).minus (.inr b)⟩ := rfl

end PortPatch

end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable

/-- Inclusion of one occurrence-sensitive local patch into a disjoint family. -/
def familyEnd {T : Type} {V : T → Type} (k : (t : T) → V t → Kind)
    (t : T) (x : LocalEnd (V t) (k t)) : LocalEnd ((t : T) × V t) (familyKind k) :=
  ⟨⟨t,x.1⟩,x.2⟩

@[simp] lemma familyEnd_mate {T : Type} {V : T → Type} (k : (t : T) → V t → Kind)
    (t : T) (x : LocalEnd (V t) (k t)) :
    localMate (familyEnd k t x)=familyEnd k t (localMate x) := rfl

end IntegralCharacterVarieties.OccurrenceIncidence

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_RoutedFamilies
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

/-- All nonprincipal facet names remain explicit and may repeat. The new disk parent is a separate name, not a replacement or quotient of old facet names. -/
def Kind.SecondaryNames (F : Type) : Kind → Type
  | .passage m _ => Fin m → F
  | .splitting a b c _ => F × (Fin a → F) × (Fin b → F) × (Fin c → F)

def Kind.freshDecoration : (k : Kind) → k.SecondaryNames F → Decoration k (Option F)
  | .passage _ t, kids => passageDecoration t none (fun j => some (kids j))
  | .splitting _ _ _ r, labels =>
    splittingDecoration r none (some labels.1) (fun j => some (labels.2.1 j))
      (fun j => some (labels.2.2.1 j)) (fun j => some (labels.2.2.2 j))

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_FreshGallery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Ranked galleries with fresh parents

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical

/-- The main parent has its own occurrence label. All secondary facet labels
remain available without any distinctness requirement. -/
def freshRank {F : Type} (N : ℕ) (r : F → ℕ) : Option F → ℕ
  | none => N
  | some a => r a

variable {F : Type} {N : ℕ} {r : F → ℕ}

lemma listRank_some (a : List F) : listRank (freshRank N r) (a.map some) = listRank r a := by
  simp [listRank, List.map_map, freshRank, Function.comp_def]

/-- A property of an actual ranked program, not an assumed property of a band
chosen from its weaker original specification. -/
def RankedChain.Fresh {a b : List (Option F)}
    (c : RankedChain (freshRank N r) none a b) : Prop :=
  match c with
  | .refl _ => True
  | .step s _ p => (∃ d : s.kind.SecondaryNames F,
      s.decoration = s.kind.freshDecoration d) ∧ p.Fresh

namespace RankedChain

lemma fresh_trans {a b c : List (Option F)}
    (p : RankedChain (freshRank N r) none a b)
    (q : RankedChain (freshRank N r) none b c) (hp : p.Fresh) (hq : q.Fresh) :
    (p.trans q).Fresh := by
  induction p with
  | refl _ => exact hq
  | step s hs p ih => exact ⟨hp.1, ih q hp.2 hq⟩

lemma fresh_single {a b : List (Option F)}
    (s : OrderedStep none a b) (hs : s.decoration.Conservative (freshRank N r))
    (h : ∃ d : s.kind.SecondaryNames F, s.decoration = s.kind.freshDecoration d) :
    (single s hs).Fresh := ⟨h,trivial⟩

end RankedChain

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.DirectedSort
open scoped Classical
variable {α : Type} [LinearOrder α]

/-- A directed adjacent sorting gallery. Labels here are occurrences, not
facet names. Every crossing removes an inversion in the target order. -/
inductive Program : List α → List α → Type
  | refl (a : List α) : Program a a
  | step (left : List α) (a b : α) (right : List α) (h : b < a)
      {out : List α} (next : Program (left ++ b :: a :: right) out) :
      Program (left ++ a :: b :: right) out

namespace Program
variable {a b c : List α}
def events : {a b : List α} → Program a b → List (α × α)
  | _,_,.refl _ => []
  | _,_,.step _ a b _ _ p => (b,a) :: p.events

def trans : {a b c : List α} → Program a b → Program b c → Program a c
  | _,_,_,.refl _,q => q
  | _,_,_,.step l x y r h p,q => .step l x y r h (p.trans q)

lemma events_trans (p : Program a b) (q : Program b c) :
    (p.trans q).events = p.events ++ q.events := by
  induction p with
  | refl _ => rfl
  | step l x y r h p ih => exact congrArg (List.cons (y,x)) (ih q)

def reindex {a b a' b' : List α} (ha : a = a') (hb : b = b')
    (p : Program a b) : Program a' b' := ha ▸ hb ▸ p

lemma events_reindex {a b a' b' : List α} (ha : a = a') (hb : b = b')
    (p : Program a b) : (p.reindex ha hb).events = p.events := by
  subst a'
  subst b'
  rfl

def prepend (l : List α) : {a b : List α} → Program a b → Program (l ++ a) (l ++ b)
  | _,_,.refl a => .refl (l++a)
  | _,_,.step k x y r h p =>
    (Program.step (l++k) x y r h
      ((p.prepend l).reindex (List.append_assoc l k (y::x::r)).symm rfl)).reindex
      (List.append_assoc l k (x::y::r)) rfl

lemma events_prepend (l : List α) (p : Program a b) :
    (p.prepend l).events = p.events := by
  induction p with
  | refl a => rfl
  | step k x y r h p ih =>
    simp only [prepend, events_reindex, events, ih]

/-- Insertion moves the one new label right, crossing each encountered label
at most once. The recursive tail sorting never involves this new occurrence. -/
theorem insert (x : α) (l : List α) (hl : l.Nodup) :
    ∃ p : Program (x :: l) (l.orderedInsert (· ≤ ·) x),
      p.events.Nodup ∧ ∀ e ∈ p.events, e.2 = x ∧ e.1 ∈ l ∧ e.1 < x := by
  induction l with
  | nil => exact ⟨.refl [x],List.nodup_nil,by simp [events]⟩
  | cons y l ih =>
    by_cases hxy : x ≤ y
    · rw [List.orderedInsert_cons_of_le _ _ hxy]
      exact ⟨.refl _,List.nodup_nil,by simp [events]⟩
    · rw [List.orderedInsert_of_not_le _ _ hxy]
      obtain ⟨p,hp,hm⟩ := ih hl.of_cons
      let q : Program (x :: y :: l) (y :: l.orderedInsert (· ≤ ·) x) :=
        .step [] x y l (lt_of_not_ge hxy) (p.prepend [y])
      refine ⟨q,?_,?_⟩
      · change ((y,x)::(p.prepend [y]).events).Nodup
        rw [events_prepend,List.nodup_cons]
        refine ⟨?_,hp⟩
        intro he
        exact (List.nodup_cons.mp hl).1 (hm _ he).2.1
      · intro e he
        change e ∈ (y,x)::(p.prepend [y]).events at he
        rw [events_prepend,List.mem_cons] at he
        rcases he with rfl|he
        · exact ⟨rfl,List.mem_cons_self,lt_of_not_ge hxy⟩
        · exact ⟨(hm _ he).1,List.mem_cons_of_mem _ (hm _ he).2.1,(hm _ he).2.2⟩

/-- Constructive no-recrossing sort. Its event list names the actual pair of
occurrences exchanged at each adjacent vertex, and contains no repetition. -/
theorem sort (l : List α) (hl : l.Nodup) :
    ∃ p : Program l (l.insertionSort (· ≤ ·)), p.events.Nodup ∧
      ∀ e ∈ p.events, e.1 ∈ l ∧ e.2 ∈ l ∧ e.1 < e.2 := by
  induction l with
  | nil => exact ⟨.refl [],List.nodup_nil,by simp [events]⟩
  | cons x l ih =>
    change ∃ p : Program (x::l) ((l.insertionSort (· ≤ ·)).orderedInsert (· ≤ ·) x),
      p.events.Nodup ∧ ∀ e ∈ p.events, e.1 ∈ x::l ∧ e.2 ∈ x::l ∧ e.1 < e.2
    obtain ⟨p,hp,hm⟩ := ih hl.of_cons
    have hsorted : (l.insertionSort (· ≤ ·)).Nodup :=
      (List.perm_insertionSort _ _).nodup_iff.mpr hl.of_cons
    obtain ⟨q,hq,hn⟩ := insert x (l.insertionSort (· ≤ ·)) hsorted
    refine ⟨(p.prepend [x]).trans q,?_,?_⟩
    · rw [events_trans,events_prepend,List.nodup_append]
      refine ⟨hp,hq,?_⟩
      intro e he e' he' heq
      subst e'
      have h := (hm _ he).2.1
      rw [(hn _ he').1] at h
      exact (List.nodup_cons.mp hl).1 h
    · intro e he
      rw [events_trans,events_prepend,List.mem_append] at he
      rcases he with he|he
      · exact ⟨List.mem_cons_of_mem _ (hm _ he).1,
          List.mem_cons_of_mem _ (hm _ he).2.1,(hm _ he).2.2⟩
      · exact ⟨List.mem_cons_of_mem _ ((List.mem_insertionSort _).mp (hn _ he).2.1),
          (hn _ he).1 ▸ List.mem_cons_self, (hn _ he).1 ▸ (hn _ he).2.2⟩
end Program
end IntegralCharacterVarieties.DirectedSort

namespace IntegralCharacterVarieties.DirectedSort.Program
open scoped Classical
/-- Sorting an arbitrary finite enumeration ends at the literal target order;
no abstract change of labels is applied afterwards. -/
theorem sort_equiv {m n : ℕ} (e : Fin m ≃ Fin n) :
    ∃ p : Program (List.ofFn e) (List.finRange n), p.events.Nodup := by
  have hn : (List.ofFn e).Nodup := List.nodup_ofFn.mpr e.injective
  have hperm : (List.ofFn e).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange n)).mpr
    intro k
    constructor
    · intro _; exact List.mem_finRange _
    · intro _; exact List.mem_ofFn.mpr ⟨e.symm k,e.apply_symm_apply k⟩
  have hs : (List.ofFn e).insertionSort (· ≤ ·) = List.finRange n := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hab hba)
      (List.pairwise_insertionSort _ _) (List.pairwise_le_finRange n)
    exact (List.perm_insertionSort _ _).trans hperm
  obtain ⟨p,hp,_⟩ := sort (List.ofFn e) hn
  exact ⟨p.reindex rfl hs,by rwa [events_reindex]⟩
end IntegralCharacterVarieties.DirectedSort.Program
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

def adjacentIndex (l : List F) (x y : F) (r : List F) :
    Fin ((l ++ x :: y :: r).length - 1) :=
  ⟨l.length,by simp only [List.length_append,List.length_cons]; omega⟩

lemma adjacent_ofFn (l : List F) (x y : F) (r : List F) :
    List.ofFn ((l ++ x :: y :: r).get ∘
      (Passage.interchange (adjacentIndex l x y r)).permutation.symm) =
    l ++ y :: x :: r := by
  apply List.ext_getElem (by simp [Nat.add_assoc])
  intro k hk hk'
  simp only [List.getElem_ofFn,Function.comp_apply,Passage.permutation,Equiv.symm_swap,
    Equiv.swap_apply_def,adjacentIndex,Fin.ext_iff,Fin.val_mk]
  by_cases hka : k = l.length
  · subst k
    simp [List.get_eq_getElem,List.getElem_append_right]
  · by_cases hkb : k = l.length+1
    · subst k
      simp [List.get_eq_getElem,List.getElem_append_right]
    · simp only [hka,hkb,ite_false, if_false,List.get_eq_getElem]
      by_cases hkl : k < l.length
      · rw [List.getElem_append_left hkl,List.getElem_append_left hkl]
      · rw [List.getElem_append_right (by omega),List.getElem_append_right (by omega)]
        have hz : k-l.length ≠ 0 := by omega
        have ho : k-l.length-1 ≠ 0 := by omega
        simp [List.getElem_cons,hz,ho]

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

/-- Literal child lists for one adjacent event; the decoration is exactly the
allowed passage table, with its full two-block identified quotient. -/
def OrderedStep.adjacent (parent : F) (l : List F) (x y : F) (r : List F) :
    OrderedStep parent (l ++ x :: y :: r) (l ++ y :: x :: r) where
  kind := .passage (l ++ x :: y :: r).length (.interchange (adjacentIndex l x y r))
  decoration := passageDecoration (.interchange (adjacentIndex l x y r)) parent
    (l ++ x :: y :: r).get
  input_parent := rfl
  output_parent := rfl
  input_children := List.ofFn_get _
  output_children := adjacent_ofFn l x y r

def OrderedStep.reindex {parent : F} {a b a' b' : List F}
    (s : OrderedStep parent a b) (ha : a = a') (hb : b = b') : OrderedStep parent a' b' where
  kind := s.kind
  decoration := s.decoration
  input_parent := s.input_parent
  output_parent := s.output_parent
  input_children := s.input_children.trans ha
  output_children := s.output_children.trans hb

lemma OrderedStep.adjacent_conservative (rnk : F → ℕ) (parent : F)
    (l : List F) (x y : F) (r : List F)
    (h : rnk parent = listRank rnk (l ++ x :: y :: r)) :
    (adjacent parent l x y r).decoration.Conservative rnk :=
  passage_conservative rnk parent _ _ (by simpa only [List.ofFn_get] using h)

lemma OrderedStep.adjacent_fresh (l : List F) (x y : F) (r : List F) :
    let s := adjacent none (l.map some) (some x) (some y) (r.map some)
    ∃ d : s.kind.SecondaryNames F, s.decoration = s.kind.freshDecoration d := by
  dsimp only
  refine ⟨(fun j => (l ++ x :: y :: r).get
    (Fin.cast (by simp [Nat.add_assoc]) j)), ?_⟩
  simp only [adjacent,Kind.freshDecoration]
  congr 1
  funext j
  simp only [List.get_eq_getElem,Fin.val_cast,← List.map_cons,← List.map_append,
    List.getElem_map]

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
namespace IntegralCharacterVarieties.DirectedSort.Program
open scoped Classical
open OccurrenceIncidence.VertexTable
variable {α F : Type} [LinearOrder α] {a b : List α} {N : ℕ} {r : F → ℕ}

/-- A direct realization of the displayed program, one literal passage for
each recorded adjacent crossing. It does not choose an arbitrary permutation
word after forgetting the no-recrossing property. -/
noncomputable def ranked (f : α → F) (p : Program a b)
    (hp : N = listRank r (a.map f)) :
    RankedChain (freshRank N r) none ((a.map f).map some) ((b.map f).map some) := by
  induction p with
  | refl a => exact .refl _
  | step l x y rt hyx p ih =>
    let s0 := OrderedStep.adjacent none ((l.map f).map some) (some (f x)) (some (f y))
      ((rt.map f).map some)
    let s : OrderedStep none (((l++x::y::rt).map f).map some)
        (((l++y::x::rt).map f).map some) := s0.reindex (by simp only [List.map_append,List.map_cons])
      (by simp only [List.map_append,List.map_cons])
    have hs : s.decoration.Conservative (freshRank N r) := by
      apply OrderedStep.adjacent_conservative
      simpa only [← List.map_cons,← List.map_append,listRank_some,freshRank] using hp
    have hn : N = listRank r ((l++y::x::rt).map f) := by
      simpa only [List.map_append,List.map_cons,listRank_append,listRank_cons,
        add_comm,add_left_comm,add_assoc] using hp
    exact .step s hs (ih hn)

lemma ranked_fresh (f : α → F) (p : Program a b) (hp : N = listRank r (a.map f)) :
    (p.ranked f hp).Fresh := by
  induction p with
  | refl a => trivial
  | step l x y rt hyx p ih =>
    change (∃ d : (OrderedStep.adjacent none ((l.map f).map some) (some (f x))
      (some (f y)) ((rt.map f).map some)).kind.SecondaryNames F, _) ∧ _
    exact ⟨OrderedStep.adjacent_fresh (l.map f) (f x) (f y) (rt.map f), ih _⟩

end IntegralCharacterVarieties.DirectedSort.Program
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

/-- Actual crossing pairs read from the literal vertex decoration, with the
right (moving left) label first. Splits, merges and continuations do not add
crossings. This retains occurrence labels when the colours label occurrences. -/
def Decoration.crossings : {k : Kind} → Decoration k F → List (F × F)
  | .passage _ (.interchange i),d =>
    [(d.color ⟨false,some ⟨i.val+1,by omega⟩⟩,
      d.color ⟨false,some ⟨i.val,by omega⟩⟩)]
  | .passage _ .continuation,_ => []
  | .splitting _ _ _ _,_ => []

lemma OrderedStep.adjacent_crossings (parent : F) (l : List F) (x y : F) (r : List F) :
    (adjacent parent l x y r).decoration.crossings = [(y,x)] := by
  simp [adjacent,Decoration.crossings,passageDecoration,adjacentIndex,
    List.get_eq_getElem,List.getElem_append_right]

namespace RankedChain
variable {r : F → ℕ} {parent : F}
def crossings : {a b : List F} → RankedChain r parent a b → List (F × F)
  | _,_,.refl _ => []
  | _,_,.step s _ p => s.decoration.crossings ++ p.crossings

lemma crossings_trans {a b c : List F} (p : RankedChain r parent a b)
    (q : RankedChain r parent b c) : (p.trans q).crossings = p.crossings ++ q.crossings := by
  induction p with
  | refl a => rfl
  | step s hs p ih => simp only [trans,crossings,ih,List.append_assoc]
end RankedChain
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.DirectedSort.Program
open scoped Classical
open OccurrenceIncidence.VertexTable
variable {α F : Type} [LinearOrder α] {a b : List α} {N : ℕ} {r : F → ℕ}

lemma ranked_crossings (f : α → F) (p : Program a b) (hp : N = listRank r (a.map f)) :
    (p.ranked f hp).crossings = p.events.map (fun e => (some (f e.1),some (f e.2))) := by
  induction p with
  | refl a => rfl
  | step l x y rt hyx p ih =>
    change (OrderedStep.adjacent none ((l.map f).map some) (some (f x)) (some (f y))
      ((rt.map f).map some)).decoration.crossings ++ (p.ranked f _).crossings = _
    rw [OrderedStep.adjacent_crossings,ih]
    rfl

lemma ranked_no_recrossing (f : α → F) (hf : Function.Injective f)
    (p : Program a b) (hp : N = listRank r (a.map f)) (he : p.events.Nodup) :
    (p.ranked f hp).crossings.Nodup := by
  rw [ranked_crossings]
  apply he.map
  intro u v huv
  apply Prod.ext
  · exact hf (Option.some.inj (congrArg Prod.fst huv))
  · exact hf (Option.some.inj (congrArg Prod.snd huv))

end IntegralCharacterVarieties.DirectedSort.Program
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type} {N : ℕ} {r : F → ℕ}

namespace RankedChain
variable {a b a' b' : List (Option F)}
def reindex (p : RankedChain (freshRank N r) none a b) (ha : a=a') (hb : b=b') :
    RankedChain (freshRank N r) none a' b' := ha ▸ hb ▸ p
lemma reindex_fresh (p : RankedChain (freshRank N r) none a b) (ha : a=a') (hb : b=b')
    (hp : p.Fresh) : (p.reindex ha hb).Fresh := by subst a'; subst b'; exact hp
lemma reindex_crossings (p : RankedChain (freshRank N r) none a b) (ha : a=a') (hb : b=b') :
    (p.reindex ha hb).crossings=p.crossings := by subst a'; subst b'; rfl
end RankedChain

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_VertexFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[simp] lemma congr_trans (e : α ≃ β) (f : β ≃ γ) :
    (congr (R:=R) e).trans (congr f) = congr (e.trans f) := by
  apply ext <;> ext i j <;>
    simp [congr,reindex,refl,trans,Matrix.one_apply,
      Equiv.eq_symm_apply,eq_comm]

@[simp] lemma congr_reindex {δ ε : Type*} [Fintype δ] [Fintype ε]
    (e : α ≃ β) (f : δ ≃ α) (g : ε ≃ β) :
    (congr (R:=R) e).reindex f g = congr (f.trans (e.trans g.symm)) := by
  apply ext <;> ext i j <;>
    simp [congr,reindex,refl,Matrix.one_apply,Equiv.eq_symm_apply,
      eq_comm]

@[simp] lemma congr_sum {α' β' : Type*} [Fintype α'] [Fintype β']
    (e : α ≃ β) (f : α' ≃ β') :
    (congr (R:=R) e).sum (congr f) = congr (Equiv.sumCongr e f) := by
  apply ext <;> ext i j <;> cases i <;> cases j <;>
    simp [congr,reindex,refl,sum,Matrix.fromBlocks,Matrix.one_apply]

end IntegralCharacterVarieties.MatrixIso
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[simp] lemma trans_assoc (x : MatrixIso R α β) (y : MatrixIso R β γ)
    {δ : Type*} [Fintype δ] (z : MatrixIso R γ δ) :
    (x.trans y).trans z=x.trans (y.trans z) := by
  apply ext <;> simp only [trans,Matrix.mul_assoc]

@[simp] lemma reindex_refl_eq (x : MatrixIso R α β) :
    x.reindex (Equiv.refl _) (Equiv.refl _)=x := by cases x; rfl

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_AtomicFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Frames from labeled atoms

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical

/-- A literal local decomposition into labeled atoms. It remembers the same
atom across every paired germ and the unique child containing each parent atom.
In applications atoms are the actual simultaneous graded basis vectors, not
just intersection dimensions. -/
structure AtomicData (k : Kind) (A : Type*) where
  atoms : (p : k.table.Port) × Option (k.table.Child p) → Set A
  corner : ∀ z, atoms (k.table.mate z)=atoms z
  child_subset : ∀ p c, atoms ⟨p,some c⟩ ⊆ atoms ⟨p,none⟩
  partition : ∀ p t, t∈atoms ⟨p,none⟩ → ∃! c, t∈atoms ⟨p,some c⟩

namespace AtomicData
variable {k : Kind} {A : Type*} (D : AtomicData k A)
abbrev Fiber (z : (p : k.table.Port) × Option (k.table.Child p)) := {t // t∈D.atoms z}
variable [Fintype A]
def rank (z : (p : k.table.Port) × Option (k.table.Child p)) : ℕ := Fintype.card (D.Fiber z)
def enum (z : (p : k.table.Port) × Option (k.table.Child p)) : D.Fiber z ≃ Fin (D.rank z) :=
  Fintype.equivFin _

end AtomicData
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
end
noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
namespace AtomicData
variable {k : Kind} {A : Type*} (D : AtomicData k A)

def flattenFun (p : k.table.Port) :
    ((c : k.table.Child p) × D.Fiber ⟨p,some c⟩) → D.Fiber ⟨p,none⟩
  | ⟨c,i⟩ => ⟨i.val,D.child_subset p c i.property⟩

lemma flattenFun_bijective (p : k.table.Port) : Function.Bijective (D.flattenFun p) := by
  constructor
  · rintro ⟨c,i⟩ ⟨d,j⟩ h
    have hij : i.val=j.val := congrArg Subtype.val h
    have hc := D.partition p i.val (D.child_subset p c i.property)
    have hcd : c=d := hc.unique i.property (hij.symm ▸ j.property)
    subst d
    have : i=j := Subtype.ext hij
    subst j
    rfl
  · intro i
    obtain ⟨c,hc,_⟩ := D.partition p i.val i.property
    exact ⟨⟨c,⟨i.val,hc⟩⟩,rfl⟩

def flatten (p : k.table.Port) :
    ((c : k.table.Child p) × D.Fiber ⟨p,some c⟩) ≃ D.Fiber ⟨p,none⟩ :=
  Equiv.ofBijective _ (D.flattenFun_bijective p)

variable [Fintype A]

lemma sum_rank (p : k.table.Port) : D.rank ⟨p,none⟩ = ∑ c, D.rank ⟨p,some c⟩ := by
  have h := Fintype.card_congr (D.flatten p)
  simpa only [rank,Fintype.card_sigma] using h.symm

def localRanks : LocalRanks k where
  rank p c := D.rank ⟨p,c⟩
  corner z := congrArg (fun s : Set A => Fintype.card {t // t∈s}) (D.corner z)
  sum := D.sum_rank

/-- Literal ordered child basis into the parent's basis, preserving atom names. -/
def portEquiv (p : k.table.Port) : D.localRanks.Columns p ≃ D.localRanks.Parent p :=
  (Equiv.sigmaCongrRight (fun c => (D.enum ⟨p,some c⟩).symm)).trans
    ((D.flatten p).trans (D.enum ⟨p,none⟩))

variable {R : Type*} [CommRing R]
def frame (p : k.table.Port) : MatrixIso R (D.localRanks.Columns p) (D.localRanks.Parent p) :=
  MatrixIso.congr (D.portEquiv p)

end AtomicData
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_AtomicGallery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Atom-conserving galleries associated with a common refinement of two flags.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type} {A : Type*}

/-- The occupancy of a specified old simultaneous basis atom in a facet. -/
def atomWeight (s : F → Set A) (t : A) (f : F) : ℕ := if t∈s f then 1 else 0

namespace Decoration
variable {k : Kind} (d : Decoration k F) (s : F → Set A)

/-- Occurrence-sensitive atom conservation, stronger than dimension conservation. -/
def AtomConservative : Prop := ∀ t, d.Conservative (atomWeight s t)

lemma atom_sum (h : d.AtomConservative s) (p : k.table.Port) (t : A) :
    (if t∈s (d.color ⟨p,none⟩) then 1 else 0 : ℕ) =
      Fintype.card {c : k.table.Child p // t∈s (d.color ⟨p,some c⟩)} := by
  have H := (d.conservative_iff (atomWeight s t)).mp (h t) p
  simpa [atomWeight,Finset.sum_boole,Fintype.card_subtype] using H

/-- A checked literal partition, derived from atom conservation at all ports.
No coverage hypothesis about solution varieties is introduced here. -/
def atomicData (h : d.AtomConservative s) : AtomicData k A where
  atoms z := s (d.color z)
  corner z := congrArg s (d.corner z)
  child_subset p c t ht := by
    by_contra hn
    have H : Fintype.card {j : k.table.Child p // t∈s (d.color ⟨p,some j⟩)}=0 := by
      simpa only [if_neg hn] using (d.atom_sum s h p t).symm
    have : IsEmpty {j : k.table.Child p // t∈s (d.color ⟨p,some j⟩)} :=
      Fintype.card_eq_zero_iff.mp H
    exact isEmptyElim (⟨c,ht⟩ : {j : k.table.Child p // t∈s (d.color ⟨p,some j⟩)})
  partition p t ht := by
    have H : Fintype.card {j : k.table.Child p // t∈s (d.color ⟨p,some j⟩)}=1 := by
      simpa only [if_pos ht] using (d.atom_sum s h p t).symm
    obtain ⟨c,hc⟩ := Fintype.card_eq_one_iff.mp H
    exact ⟨c.val,c.property,fun j hj => congrArg Subtype.val (hc ⟨j,hj⟩)⟩

end Decoration

namespace RankedChain
variable {F : Type} {r : F → ℕ} {parent : F}

/-- Additional conservation on the same concrete ranked program. -/
def ForRank (q : F → ℕ) : {a b : List F} → RankedChain r parent a b → Prop
  | _,_,.refl _ => True
  | _,_,.step s _ p => s.decoration.Conservative q ∧ p.ForRank q

lemma forRank_trans {a b c : List F} (p : RankedChain r parent a b)
    (z : RankedChain r parent b c) (q : F → ℕ)
    (hp : p.ForRank q) (hz : z.ForRank q) : (p.trans z).ForRank q := by
  induction p with
  | refl a => exact hz
  | step s hs p ih => exact ⟨hp.1,ih z hp.2 hz⟩

lemma forRank_single {a b : List F} (s : OrderedStep parent a b)
    (hs : s.decoration.Conservative r) (q : F → ℕ)
    (hq : s.decoration.Conservative q) : (single s hs).ForRank q := ⟨hq,trivial⟩

lemma forRank_walk {a b : List F} (p : RankedChain r parent a b) (q : F → ℕ)
    (h : p.ForRank q) : p.forget.walk.Conservative (r:=q) := by
  induction p with
  | refl a => intro j; exact Fin.elim0 j
  | step s hs p ih => exact OrderedWalk.conservative_cons s p.forget.walk h.1 (ih h.2)

lemma forRank_reindex {F : Type} {N : ℕ} {r : F → ℕ}
    {a b a' b' : List (Option F)} (p : RankedChain (freshRank N r) none a b)
    (ha : a=a') (hb : b=b') (q : Option F → ℕ) (h : p.ForRank q) :
    (p.reindex ha hb).ForRank q := by
  subst a'; subst b'; exact h

end RankedChain
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
end

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F I : Type}

/-- The same fresh, crossing-free gallery conserves every labeled weight.
Weights are instantiated below by atom occupancies; hence this records actual
partitions and not only the numerical rank equation. -/
def WeightedCleanGallery (N : ℕ) (r : F → ℕ) (M : I → ℕ) (w : I → F → ℕ)
    (a b : List F) : Prop :=
  ∃ p : RankedChain (freshRank N r) none (a.map some) (b.map some),
    p.Fresh ∧ p.crossings=[] ∧ ∀ i, p.ForRank (freshRank (M i) (w i))
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F I : Type} {N : ℕ} {r : F → ℕ} {M : I → ℕ} {w : I → F → ℕ}

namespace WeightedCleanGallery
lemma refl (a : List F) : WeightedCleanGallery N r M w a a := ⟨.refl _,trivial,rfl,fun _ => trivial⟩
lemma trans {a b c : List F} (p : WeightedCleanGallery N r M w a b) (q : WeightedCleanGallery N r M w b c) :
    WeightedCleanGallery N r M w a c := by
  obtain ⟨p,hp,hpc,hpw⟩ := p
  obtain ⟨q,hq,hqc,hqw⟩ := q
  exact ⟨p.trans q,p.fresh_trans q hp hq,by rw [RankedChain.crossings_trans,hpc,hqc]; rfl,
    fun i => p.forRank_trans q _ (hpw i) (hqw i)⟩

lemma split (big : F) (left mid right : List F)
    (hp : N = listRank r (left ++ big :: right)) (hm : r big = listRank r mid)
    (hwp : ∀ i, M i = listRank (w i) (left ++ big :: right))
    (hwm : ∀ i, w i big = listRank (w i) mid) :
    WeightedCleanGallery N r M w (left ++ big :: right) (left ++ (mid ++ right)) := by
  have hp' : freshRank N r none = listRank (freshRank N r)
      (left.map some ++ some big :: right.map some) := by
    simpa only [← List.map_cons, ← List.map_append, listRank_some, freshRank] using hp
  have hm' : freshRank N r (some big) = listRank (freshRank N r) (mid.map some) := by
    simpa only [listRank_some, freshRank] using hm
  let c := RankedChain.split (some big) (left.map some) (mid.map some) (right.map some) hp' hm'
  have h : c.Fresh := by
    refine RankedChain.fresh_single _ _ ?_
    refine ⟨(big, (fun j => left.get (Fin.cast (List.length_map ..) j)),
      (fun j => mid.get (Fin.cast (List.length_map ..) j)),
      (fun j => right.get (Fin.cast (List.length_map ..) j))), ?_⟩
    simp only [OrderedStep.split, splitLists, Kind.freshDecoration]
    congr 1 <;> funext j <;> simp [List.get_eq_getElem]
  let p : RankedChain (freshRank N r) none ((left ++ big :: right).map some)
      ((left ++ (mid ++ right)).map some) := c.reindex (by simp only [List.map_append,List.map_cons])
    (by simp only [List.map_append])
  refine ⟨p,c.reindex_fresh _ _ h,by rw [RankedChain.reindex_crossings]; rfl,?_⟩
  intro i
  apply c.forRank_reindex
  apply RankedChain.forRank_single
  apply splitLists_conservative
  · simpa only [← List.map_cons,← List.map_append,listRank_some,freshRank] using hwp i
  · simpa only [listRank_some,freshRank] using hwm i

lemma merge (big : F) (left mid right : List F)
    (hp : N = listRank r (left ++ big :: right)) (hm : r big = listRank r mid)
    (hwp : ∀ i, M i = listRank (w i) (left ++ big :: right))
    (hwm : ∀ i, w i big = listRank (w i) mid) :
    WeightedCleanGallery N r M w (left ++ (mid ++ right)) (left ++ big :: right) := by
  have hp' : freshRank N r none = listRank (freshRank N r)
      (left.map some ++ some big :: right.map some) := by
    simpa only [← List.map_cons, ← List.map_append, listRank_some, freshRank] using hp
  have hm' : freshRank N r (some big) = listRank (freshRank N r) (mid.map some) := by
    simpa only [listRank_some, freshRank] using hm
  let c := RankedChain.merge (some big) (left.map some) (mid.map some) (right.map some) hp' hm'
  have h : c.Fresh := by
    refine RankedChain.fresh_single _ _ ?_
    refine ⟨(big, (fun j => left.get (Fin.cast (List.length_map ..) j)),
      (fun j => mid.get (Fin.cast (List.length_map ..) j)),
      (fun j => right.get (Fin.cast (List.length_map ..) j))), ?_⟩
    simp only [OrderedStep.merge, splitLists, Kind.freshDecoration]
    congr 1 <;> funext j <;> simp [List.get_eq_getElem]
  let p : RankedChain (freshRank N r) none ((left ++ (mid ++ right)).map some)
      ((left ++ big :: right).map some) := c.reindex (by simp only [List.map_append])
    (by simp only [List.map_append,List.map_cons])
  refine ⟨p,c.reindex_fresh _ _ h,by rw [RankedChain.reindex_crossings]; rfl,?_⟩
  intro i
  apply c.forRank_reindex
  apply RankedChain.forRank_single
  apply splitLists_conservative
  · simpa only [← List.map_cons,← List.map_append,listRank_some,freshRank] using hwp i
  · simpa only [listRank_some,freshRank] using hwm i

end WeightedCleanGallery
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F I : Type} {N : ℕ} {r : F → ℕ} {M : I → ℕ} {w : I → F → ℕ}
namespace WeightedCleanGallery

lemma refine_rows (rows : List (F × List F)) (left right : List F)
    (hp : N=listRank r (left++(rows.map Prod.fst++right)))
    (hr : ∀ x∈rows,r x.1=listRank r x.2)
    (hwp : ∀ i,M i=listRank (w i) (left++(rows.map Prod.fst++right)))
    (hwr : ∀ i x,x∈rows → w i x.1=listRank (w i) x.2) :
    WeightedCleanGallery N r M w (left++(rows.map Prod.fst++right))
      (left++(rows.flatMap Prod.snd++right)) ∧
    WeightedCleanGallery N r M w (left++(rows.flatMap Prod.snd++right))
      (left++(rows.map Prod.fst++right)) := by
  induction rows generalizing left with
  | nil => exact ⟨refl _,refl _⟩
  | cons x rows ih =>
    have hx := hr x (by simp)
    have ht : ∀ y∈rows,r y.1=listRank r y.2 := fun y hy => hr y (by simp [hy])
    have hp' : N=listRank r ((left++x.2)++(rows.map Prod.fst++right)) := by
      simpa only [List.map_cons,listRank_append,listRank_cons,hx,add_assoc] using hp
    have hwx : ∀ i,w i x.1=listRank (w i) x.2 := fun i => hwr i x (by simp)
    have hwt : ∀ i y,y∈rows → w i y.1=listRank (w i) y.2 :=
      fun i y hy => hwr i y (by simp [hy])
    have hwp' : ∀ i,M i=listRank (w i) ((left++x.2)++(rows.map Prod.fst++right)) := by
      intro i
      simpa only [List.map_cons,listRank_append,listRank_cons,hwx i,add_assoc] using hwp i
    obtain ⟨p,q⟩ := ih (left++x.2) hp' ht hwp' hwt
    constructor
    · have h := (split x.1 left x.2 (rows.map Prod.fst++right) hp hx hwp hwx).trans
        (by simpa only [List.append_assoc] using p)
      simpa only [List.map_cons,List.flatMap_cons,List.cons_append,List.append_assoc] using h
    · have h := q.trans (by simpa only [List.append_assoc] using
        (merge x.1 left x.2 (rows.map Prod.fst++right) hp hx hwp hwx))
      simpa only [List.map_cons,List.flatMap_cons,List.cons_append,List.append_assoc] using h

end WeightedCleanGallery
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.DirectedSort.Program
open scoped Classical
open OccurrenceIncidence.VertexTable
variable {α F : Type} [LinearOrder α] {a b : List α} {N : ℕ} {r : F → ℕ}

/-- The original no-recrossing program conserves each atom on the very same
literal passage, not on a separately chosen permutation word. -/
lemma ranked_forRank (f : α → F) (p : Program a b) (hp : N=listRank r (a.map f))
    (M : ℕ) (w : F → ℕ) (hw : M=listRank w (a.map f)) :
    (p.ranked f hp).ForRank (freshRank M w) := by
  induction p with
  | refl a => trivial
  | step l x y rt hyx p ih =>
    change (OrderedStep.adjacent none ((l.map f).map some) (some (f x)) (some (f y))
      ((rt.map f).map some)).decoration.Conservative (freshRank M w) ∧ _
    constructor
    · apply OrderedStep.adjacent_conservative
      simpa only [←List.map_cons,←List.map_append,listRank_some,freshRank] using hw
    · apply ih
      simpa only [List.map_append,List.map_cons,listRank_append,listRank_cons,
        add_comm,add_left_comm,add_assoc] using hw
end IntegralCharacterVarieties.DirectedSort.Program

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F I : Type} {N : ℕ} {r : F → ℕ} {M : I → ℕ} {w : I → F → ℕ}

/-- A fresh, directed/no-recrossing family-conserving gallery. -/
def WeightedReducedGallery (N : ℕ) (r : F → ℕ) (M : I → ℕ) (w : I → F → ℕ)
    (a b : List F) : Prop :=
  ∃ p : RankedChain (freshRank N r) none (a.map some) (b.map some),
    p.Fresh ∧ p.crossings.Nodup ∧ ∀ i,p.ForRank (freshRank (M i) (w i))

namespace WeightedReducedGallery
lemma clean_left {a b c : List F} (p : WeightedCleanGallery N r M w a b)
    (q : WeightedReducedGallery N r M w b c) : WeightedReducedGallery N r M w a c := by
  obtain ⟨p,hp,hpc,hpw⟩ := p
  obtain ⟨q,hq,hqc,hqw⟩ := q
  refine ⟨p.trans q,p.fresh_trans q hp hq,?_,fun i => p.forRank_trans q _ (hpw i) (hqw i)⟩
  rw [RankedChain.crossings_trans,hpc]
  exact hqc

lemma clean_right {a b c : List F} (p : WeightedReducedGallery N r M w a b)
    (q : WeightedCleanGallery N r M w b c) : WeightedReducedGallery N r M w a c := by
  obtain ⟨p,hp,hpc,hpw⟩ := p
  obtain ⟨q,hq,hqc,hqw⟩ := q
  refine ⟨p.trans q,p.fresh_trans q hp hq,?_,fun i => p.forRank_trans q _ (hpw i) (hqw i)⟩
  rw [RankedChain.crossings_trans,hqc,List.append_nil]
  exact hpc

end WeightedReducedGallery
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F I : Type} {N : ℕ} {r : F → ℕ} {M : I → ℕ} {w : I → F → ℕ}
namespace WeightedReducedGallery
lemma rectangular {m n : ℕ} (f : Fin m → Fin n → F)
    (hinj : Function.Injective (fun p : Fin m × Fin n => f p.1 p.2))
    (hf : N = listRank r ((List.ofFn fun i => List.ofFn (f i)).flatten))
    (hw : ∀ t,M t=listRank (w t) ((List.ofFn fun i => List.ofFn (f i)).flatten)) :
    WeightedReducedGallery N r M w ((List.ofFn fun i => List.ofFn (f i)).flatten)
      ((List.ofFn fun j => List.ofFn fun i => f i j).flatten) := by
  let e := gridTranspose m n
  let g : Fin (n*m) → F := fun k => f (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  have hg : Function.Injective g := by
    intro x y h
    have hxy := @hinj ((finProdFinEquiv.symm x).2,(finProdFinEquiv.symm x).1)
      ((finProdFinEquiv.symm y).2,(finProdFinEquiv.symm y).1) h
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
  have ha : (List.ofFn e).map g = (List.ofFn fun i => List.ofFn (f i)).flatten := by
    rw [List.map_ofFn]
    have H : (fun k : Fin (m*n) => g (e k)) =
        (fun k : Fin (m*n) => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
      funext k
      change f (finProdFinEquiv.symm (finProdFinEquiv
        ((finProdFinEquiv.symm k).2,(finProdFinEquiv.symm k).1))).2
        (finProdFinEquiv.symm (finProdFinEquiv
        ((finProdFinEquiv.symm k).2,(finProdFinEquiv.symm k).1))).1 = _
      rw [Equiv.symm_apply_apply]
    change List.ofFn (fun k => g (e k)) = _
    rw [H,matrix_list]
  have hb : (List.finRange (n*m)).map g =
      (List.ofFn fun j => List.ofFn fun i => f i j).flatten := by
    rw [← List.ofFn_id,List.map_ofFn]
    exact matrix_list (fun j i => f i j)
  obtain ⟨p,hp⟩ := DirectedSort.Program.sort_equiv e
  have hrank : N = listRank r ((List.ofFn e).map g) := ha.symm ▸ hf
  let q := p.ranked g hrank
  let q' : RankedChain (freshRank N r) none
      (((List.ofFn fun i => List.ofFn (f i)).flatten).map some)
      (((List.ofFn fun j => List.ofFn fun i => f i j).flatten).map some) :=
    q.reindex (congrArg (List.map some) ha) (congrArg (List.map some) hb)
  refine ⟨q',q.reindex_fresh _ _ (p.ranked_fresh g hrank),?_,?_⟩
  · rw [RankedChain.reindex_crossings]
    exact p.ranked_no_recrossing g hg hrank hp
  · intro t
    apply q.forRank_reindex
    exact p.ranked_forRank g hrank (M t) (w t) (ha.symm ▸ hw t)

end WeightedReducedGallery
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F I : Type} {N : ℕ} {r : F → ℕ} {M : I → ℕ} {w : I → F → ℕ}
namespace WeightedReducedGallery

/-- The lower gallery is produced with both ordinary ranks and every atom
occupancy conserved, while retaining the literal fresh/no-recrossing program. -/
theorem two_flag_gallery {m n : ℕ} (row : Fin m → F) (col : Fin n → F)
    (grid : Fin m → Fin n → F)
    (hinj : Function.Injective (fun p : Fin m × Fin n => grid p.1 p.2))
    (hp : N=∑ i,r (row i))
    (hr : ∀ i,r (row i)=∑ j,r (grid i j))
    (hc : ∀ j,r (col j)=∑ i,r (grid i j))
    (hwp : ∀ t,M t=∑ i,w t (row i))
    (hwr : ∀ t i,w t (row i)=∑ j,w t (grid i j))
    (hwc : ∀ t j,w t (col j)=∑ i,w t (grid i j)) :
    WeightedReducedGallery N r M w (List.ofFn row) (List.ofFn col) := by
  have hpc : N=∑ j,r (col j) := by
    rw [hp]
    simp_rw [hr,hc]
    exact Finset.sum_comm
  have hwpc : ∀ t,M t=∑ j,w t (col j) := by
    intro t
    rw [hwp t]
    simp_rw [hwr t,hwc t]
    exact Finset.sum_comm
  have Hrows : ∀ x∈(List.ofFn fun i => (row i,List.ofFn (grid i))),
      r x.1=listRank r x.2 := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    simpa only [listRank_ofFn] using hr i
  have Hcols : ∀ x∈(List.ofFn fun j => (col j,List.ofFn fun i => grid i j)),
      r x.1=listRank r x.2 := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    simpa only [listRank_ofFn] using hc j
  have HWrows : ∀ t x,x∈(List.ofFn fun i => (row i,List.ofFn (grid i))) →
      w t x.1=listRank (w t) x.2 := by
    intro t x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    simpa only [listRank_ofFn] using hwr t i
  have HWcols : ∀ t x,x∈(List.ofFn fun j => (col j,List.ofFn fun i => grid i j)) →
      w t x.1=listRank (w t) x.2 := by
    intro t x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    simpa only [listRank_ofFn] using hwc t j
  have hrow := (WeightedCleanGallery.refine_rows
    (List.ofFn fun i => (row i,List.ofFn (grid i))) [] []
    (by simpa only [List.nil_append,List.append_nil,List.map_ofFn,Function.comp_apply,listRank_ofFn] using hp)
    Hrows
    (by simpa only [List.nil_append,List.append_nil,List.map_ofFn,Function.comp_apply,listRank_ofFn] using hwp)
    HWrows).1
  have hcol := (WeightedCleanGallery.refine_rows
    (List.ofFn fun j => (col j,List.ofFn fun i => grid i j)) [] []
    (by simpa only [List.nil_append,List.append_nil,List.map_ofFn,Function.comp_apply,listRank_ofFn] using hpc)
    Hcols
    (by simpa only [List.nil_append,List.append_nil,List.map_ofFn,Function.comp_apply,listRank_ofFn] using hwpc)
    HWcols).2
  simp only [List.nil_append,List.append_nil,List.flatMap_def,List.map_ofFn] at hrow hcol
  have hgrid : N=listRank r ((List.ofFn fun i => List.ofFn (grid i)).flatten) := by
    simp only [listRank_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,listRank_ofFn]
    simpa only [hr] using hp
  have hwgrid : ∀ t,M t=listRank (w t) ((List.ofFn fun i => List.ofFn (grid i)).flatten) := by
    intro t
    simp only [listRank_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,listRank_ofFn]
    simpa only [hwr t] using hwp t
  exact clean_left hrow (clean_right (rectangular grid hinj hgrid hwgrid) hcol)

end WeightedReducedGallery
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.TwoFlagBand
open scoped Classical
open OccurrenceIncidence.VertexTable

/-- Occurrence labels for the lower strips; the maximal parent is deliberately
not a constructor. Equal ranks or isomorphic modules do not identify labels. -/
inductive Secondary (n m : ℕ)
  | row : Fin n → Secondary n m
  | col : Fin m → Secondary n m
  | cell : Fin n → Fin m → Secondary n m
  deriving DecidableEq, Fintype

namespace RankShape
variable {n m r : ℕ} (d : RankShape n m r)
def secondaryRank : Secondary n m → ℕ
  | .row i => ∑ j, (d.val (i,j)).val
  | .col j => ∑ i, (d.val (i,j)).val
  | .cell i j => (d.val (i,j)).val

lemma fresh_parent_row_rank : r = ∑ i, d.secondaryRank (.row i) :=
  d.property.symm.trans (Fintype.sum_prod_type (fun p : Fin n × Fin m => (d.val p).val))


/-- Actual names of the common-graded basis vectors, including empty cells. -/
abbrev Atom := (p : Fin n × Fin m) × Fin (d.val p).val

def secondaryAtoms : Secondary n m → Set d.Atom
  | .row i => {t | t.1.1=i}
  | .col j => {t | t.1.2=j}
  | .cell i j => {t | t.1=(i,j)}

def facetAtoms : Option (Secondary n m) → Set d.Atom
  | none => Set.univ
  | some s => d.secondaryAtoms s

end RankShape
end IntegralCharacterVarieties.TwoFlagBand

namespace IntegralCharacterVarieties.TwoFlagBand
open scoped Classical
open OccurrenceIncidence.VertexTable
namespace RankShape
variable {n m r : ℕ} (d : RankShape n m r)

lemma atom_parent_sum (t : d.Atom) :
    (1 : ℕ)=∑ i, atomWeight d.secondaryAtoms t (.row i) := by
  simp [atomWeight,secondaryAtoms,eq_comm]

lemma atom_row_sum (t : d.Atom) (i : Fin n) :
    atomWeight d.secondaryAtoms t (.row i)=∑ j, atomWeight d.secondaryAtoms t (.cell i j) := by
  by_cases h : t.1.1=i
  · simp [atomWeight,secondaryAtoms,Prod.ext_iff,h]
  · simp [atomWeight,secondaryAtoms,Prod.ext_iff,h]

lemma atom_col_sum (t : d.Atom) (j : Fin m) :
    atomWeight d.secondaryAtoms t (.col j)=∑ i, atomWeight d.secondaryAtoms t (.cell i j) := by
  by_cases h : t.1.2=j
  · simp [atomWeight,secondaryAtoms,Prod.ext_iff,h]
  · simp [atomWeight,secondaryAtoms,Prod.ext_iff,h]

lemma cell_injective : Function.Injective (fun p : Fin n × Fin m => Secondary.cell p.1 p.2) := by
  intro p q h
  exact Prod.ext (Secondary.cell.inj h).1 (Secondary.cell.inj h).2

lemma weighted_band : WeightedReducedGallery r d.secondaryRank (fun _ : d.Atom => 1)
    (atomWeight d.secondaryAtoms) (List.ofFn Secondary.row) (List.ofFn Secondary.col) :=
  WeightedReducedGallery.two_flag_gallery Secondary.row Secondary.col Secondary.cell
    cell_injective d.fresh_parent_row_rank (fun _ => rfl) (fun _ => rfl)
    d.atom_parent_sum d.atom_row_sum d.atom_col_sum

end RankShape
end IntegralCharacterVarieties.TwoFlagBand

noncomputable section
namespace IntegralCharacterVarieties.TwoFlagBand
open scoped Classical
open OccurrenceIncidence.VertexTable
namespace RankShape
variable {n m r : ℕ} (d : RankShape n m r)

def atomicChain : RankedChain (freshRank r d.secondaryRank) none
    ((List.ofFn Secondary.row).map some) ((List.ofFn Secondary.col).map some) :=
  d.weighted_band.choose

def atomicBand : RealizedBand (F:=Option (Secondary n m)) none ((List.ofFn Secondary.row).map some)
    ((List.ofFn Secondary.col).map some) := d.atomicChain.forget.walk.realize

lemma atomicBand_conservative (v) :
    (d.atomicBand.decoration v).Conservative (freshRank r d.secondaryRank) := by
  apply d.atomicChain.forget.walk.realize_conservative d.atomicChain.walk_conservative
  simpa only [listRank_some,listRank_ofFn,freshRank] using d.fresh_parent_row_rank

lemma facet_atomWeight (t : d.Atom) : atomWeight d.facetAtoms t=
    freshRank 1 (atomWeight d.secondaryAtoms t) := by
  funext f
  cases f <;> simp only [atomWeight,facetAtoms,freshRank,Set.mem_univ,ite_true, if_true]
  rfl

lemma atomicBand_atoms (v) : (d.atomicBand.decoration v).AtomConservative d.facetAtoms := by
  intro t
  rw [d.facet_atomWeight t]
  apply d.atomicChain.forget.walk.realize_conservative
    (d.atomicChain.forRank_walk _ (d.weighted_band.choose_spec.2.2 t))
  simpa only [listRank_some,listRank_ofFn,freshRank] using d.atom_parent_sum t

def vertexAtoms (v) : AtomicData (d.atomicBand.kind v) d.Atom :=
  (d.atomicBand.decoration v).atomicData d.facetAtoms (d.atomicBand_atoms v)

end RankShape
end IntegralCharacterVarieties.TwoFlagBand
end

noncomputable section
namespace IntegralCharacterVarieties.TwoFlagBand
open scoped Classical
open OccurrenceIncidence.VertexTable
namespace RankShape
variable {n m r : ℕ} (d : RankShape n m r)

def rowAtomsEquiv (i : Fin n) :
    ((j : Fin m) × Fin (d.val (i,j)).val) ≃ {t : d.Atom // t∈d.secondaryAtoms (.row i)} :=
  Equiv.ofBijective (fun t => ⟨⟨(i,t.1),t.2⟩,rfl⟩) (by
    constructor
    · rintro ⟨j,k⟩ ⟨l,p⟩ h
      have e := congrArg Subtype.val h
      have e' : j=l := congrArg (fun t : d.Atom => t.1.2) e
      subst l
      have e'' : k=p := eq_of_heq (Sigma.mk.inj_iff.mp e).2
      subst p
      rfl
    · rintro ⟨⟨⟨i',j⟩,k⟩,h⟩
      change i'=i at h
      subst i'
      exact ⟨⟨j,k⟩,rfl⟩)

def colAtomsEquiv (j : Fin m) :
    ((i : Fin n) × Fin (d.val (i,j)).val) ≃ {t : d.Atom // t∈d.secondaryAtoms (.col j)} :=
  Equiv.ofBijective (fun t => ⟨⟨(t.1,j),t.2⟩,rfl⟩) (by
    constructor
    · rintro ⟨i,k⟩ ⟨l,p⟩ h
      have e := congrArg Subtype.val h
      have e' : i=l := congrArg (fun t : d.Atom => t.1.1) e
      subst l
      have e'' : k=p := eq_of_heq (Sigma.mk.inj_iff.mp e).2
      subst p
      rfl
    · rintro ⟨⟨⟨i,j'⟩,k⟩,h⟩
      change j'=j at h
      subst j'
      exact ⟨⟨i,k⟩,rfl⟩)

def cellAtomsEquiv (i : Fin n) (j : Fin m) :
    Fin (d.val (i,j)).val ≃ {t : d.Atom // t∈d.secondaryAtoms (.cell i j)} :=
  Equiv.ofBijective (fun k => ⟨⟨(i,j),k⟩,rfl⟩) (by
    constructor
    · intro k l h
      exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
    · rintro ⟨⟨p,k⟩,h⟩
      change p=(i,j) at h
      subst p
      exact ⟨k,rfl⟩)

lemma card_secondaryAtoms (s : Secondary n m) :
    Fintype.card {t : d.Atom // t∈d.secondaryAtoms s}=d.secondaryRank s := by
  cases s with
  | row i =>
    simpa [secondaryRank,Fintype.card_sigma] using (Fintype.card_congr (d.rowAtomsEquiv i)).symm
  | col j =>
    simpa [secondaryRank,Fintype.card_sigma] using (Fintype.card_congr (d.colAtomsEquiv j)).symm
  | cell i j =>
    simpa [secondaryRank] using (Fintype.card_congr (d.cellAtomsEquiv i j)).symm

lemma card_atoms : Fintype.card d.Atom=r := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using d.property

lemma card_facetAtoms (f : Option (Secondary n m)) :
    Fintype.card {t : d.Atom // t∈d.facetAtoms f}=freshRank r d.secondaryRank f := by
  cases f with
  | none => simpa [facetAtoms,freshRank] using d.card_atoms
  | some s => exact d.card_secondaryAtoms s

lemma vertexAtoms_rank (v) (z) :
    (d.vertexAtoms v).rank z=freshRank r d.secondaryRank ((d.atomicBand.decoration v).color z) :=
  d.card_facetAtoms _

end RankShape
end IntegralCharacterVarieties.TwoFlagBand
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_Grafting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Doubled bands and grafts of ordered whole-port assemblies.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical

/-- The orientation reverse is again one of the literal allowed vertices. -/
def Kind.mirror : Kind → Kind
  | .passage m t => .passage m t
  | .splitting a b c r => .splitting a b c (!r)

@[simp] theorem Kind.mirror_mirror (k : Kind) : k.mirror.mirror=k := by
  cases k with
  | passage m t => rfl
  | splitting a b c r => cases r <;> rfl

def Kind.mirrorPort (k : Kind) : k.table.Port ≃ k.mirror.table.Port := by
  cases k with
  | passage m t => exact Equiv.boolNot
  | splitting a b c r => cases r <;> exact Equiv.refl _

def Kind.mirrorChild (k : Kind) (p : k.table.Port) :
    k.table.Child p ≃ k.mirror.table.Child (k.mirrorPort p) := by
  cases k with
  | passage m t => exact Equiv.refl _
  | splitting a b c r => cases r <;> exact Equiv.refl _

def Kind.mirrorEnd (k : Kind) :
    ((p : k.table.Port) × Option (k.table.Child p)) ≃
      ((p : k.mirror.table.Port) × Option (k.mirror.table.Child p)) :=
  Equiv.sigmaCongr k.mirrorPort (fun p => Equiv.optionCongr (k.mirrorChild p))

@[simp] theorem Kind.mirror_endpoint (k : Kind) (p : k.table.Port) :
    k.mirror.table.endpoint (k.mirrorPort p) = !(k.table.endpoint p) := by
  cases k with
  | passage m t => cases p <;> rfl
  | splitting a b c r => cases r <;> cases p <;> rfl

lemma Passage.permutation_symm {m : ℕ} (t : Passage m) :
    t.permutation.symm=t.permutation := by
  cases t with
  | continuation => rfl
  | interchange i => exact Equiv.symm_swap _ _

/-- Reversal preserves every paired child occurrence, including repetitions. -/
lemma Kind.mirror_mate (k : Kind) (x : (p : k.table.Port) × Option (k.table.Child p)) :
    k.mirrorEnd (k.table.mate x) = k.mirror.table.mate (k.mirrorEnd x) := by
  cases k with
  | passage m t =>
    rcases x with ⟨p,c⟩
    cases p <;> cases c <;>
      simp [Kind.mirrorEnd,Kind.mirrorPort,Kind.mirrorChild,Kind.mirror,
        Kind.table,Passage.table,VertexTable.passage,Passage.permutation_symm,
        Equiv.sigmaCongr,Equiv.sigmaCongrLeft,Equiv.sigmaCongrRight] <;> rfl
  | splitting a b c r =>
    cases r <;> rcases x with ⟨p,z⟩ <;> cases p <;> cases z with
    | none => rfl
    | some z => first | rfl | (rcases z with q|q|q <;> rfl)


@[simp] theorem Kind.mirror_arity (k : Kind) (p : k.table.Port) :
    k.mirror.arity (k.mirrorPort p)=k.arity p := by
  cases k with
  | passage m t => rfl
  | splitting a b c r => cases r <;> cases p <;> rfl

lemma Kind.mirror_childEnumeration (k : Kind) (p : k.table.Port) (c : k.table.Child p) :
    k.mirror.childEnumeration (k.mirrorPort p) (k.mirrorChild p c)=
      finCongr (k.mirror_arity p).symm (k.childEnumeration p c) := by
  cases k with
  | passage m t => rfl
  | splitting a b c r => cases r <;> cases p <;> rfl

/-- The mirror uses the same color on the same literal occurrence. -/
def Decoration.mirror {F : Type} {k : Kind} (d : Decoration k F) : Decoration k.mirror F where
  color x := d.color (k.mirrorEnd.symm x)
  corner x := by
    have hm := k.mirror_mate (k.mirrorEnd.symm x)
    rw [k.mirrorEnd.apply_symm_apply] at hm
    rw [← hm,k.mirrorEnd.symm_apply_apply]
    exact d.corner _

@[simp] lemma Decoration.mirror_color {F : Type} {k : Kind} (d : Decoration k F)
    (x : (p : k.table.Port) × Option (k.table.Child p)) :
    d.mirror.color (k.mirrorEnd x)=d.color x := by
  simp [Decoration.mirror]

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable

variable {V : Type} (kind : V → Kind)

def mirrorKind (v : V) : Kind := (kind v).mirror

def mirrorPortAt (b : Bool) : PortAt kind b ≃ PortAt (mirrorKind kind) (!b) where
  toFun p := ⟨⟨p.val.1,(kind p.val.1).mirrorPort p.val.2⟩,by
    change (kind p.val.1).mirror.table.endpoint ((kind p.val.1).mirrorPort p.val.2)=_
    rw [Kind.mirror_endpoint,p.property]⟩
  invFun p := ⟨⟨p.val.1,(kind p.val.1).mirrorPort.symm p.val.2⟩,by
    have h := (kind p.val.1).mirror_endpoint ((kind p.val.1).mirrorPort.symm p.val.2)
    erw [(kind p.val.1).mirrorPort.apply_symm_apply] at h
    have hp := p.property
    change (kind p.val.1).mirror.table.endpoint p.val.2 = !b at hp
    rw [hp] at h
    simpa only [Bool.not_not] using congrArg Bool.not h.symm⟩
  left_inv p := by apply Subtype.ext; dsimp; congr 1; exact (kind p.val.1).mirrorPort.symm_apply_apply _
  right_inv p := by apply Subtype.ext; dsimp; congr 1; exact (kind p.val.1).mirrorPort.apply_symm_apply _

@[simp] lemma mirrorPortAt_arity (b : Bool) (p : PortAt kind b) :
    (mirrorKind kind (mirrorPortAt kind b p).val.1).arity (mirrorPortAt kind b p).val.2=
      (kind p.val.1).arity p.val.2 := (kind p.val.1).mirror_arity p.val.2

variable {W : Type} (other : W → Kind)

def sumKind : V ⊕ W → Kind := Sum.elim kind other

/-- A disjoint union of vertex sets retains every whole ordered port. -/
def sumPortAt (b : Bool) : PortAt kind b ⊕ PortAt other b ≃ PortAt (sumKind kind other) b where
  toFun
    | .inl p => ⟨⟨.inl p.val.1,p.val.2⟩,p.property⟩
    | .inr p => ⟨⟨.inr p.val.1,p.val.2⟩,p.property⟩
  invFun p := match p.val.1,p.val.2,p.property with
    | .inl v,q,h => .inl ⟨⟨v,q⟩,h⟩
    | .inr w,q,h => .inr ⟨⟨w,q⟩,h⟩
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨⟨v,q⟩,h⟩; cases v <;> rfl

namespace PortPatch
variable {kind other} {I A B : Type} (P : PortPatch kind I A B)

/-- Split off ONE genuine short-end from an exhaustive interface; all other
ports remain explicitly enumerated, never silently thrown away. -/
noncomputable def markInterface {T : Type} (t : T) : Unit ⊕ {u : T // u ≠ t} ≃ T where
  toFun | .inl _ => t | .inr u => u.val
  invFun u := if h : u=t then .inl () else .inr ⟨u,h⟩
  left_inv u := by
    cases u with
    | inl u => cases u; simp
    | inr u => simp [u.property]
  right_inv u := by by_cases h : u=t <;> simp [h]

variable {J C E : Type}
/-- Index bookkeeping for the literal doubled patch. The first two summands
are the two longitudinal sewings; the last two are ALL transverse branches. -/
abbrev DoubleInternal (I A B : Type) := (I ⊕ I) ⊕ (A ⊕ B)

def doublePlusIndex : DoubleInternal I A B ⊕ Bool ≃
    (I ⊕ (Unit ⊕ A)) ⊕ (I ⊕ (Unit ⊕ B)) where
  toFun
    | .inl (.inl (.inl i)) => .inl (.inl i)
    | .inl (.inl (.inr i)) => .inr (.inl i)
    | .inl (.inr (.inl a)) => .inl (.inr (.inr a))
    | .inl (.inr (.inr b)) => .inr (.inr (.inr b))
    | .inr false => .inl (.inr (.inl ()))
    | .inr true => .inr (.inr (.inl ()))
  invFun
    | .inl (.inl i) => .inl (.inl (.inl i))
    | .inr (.inl i) => .inl (.inl (.inr i))
    | .inl (.inr (.inr a)) => .inl (.inr (.inl a))
    | .inr (.inr (.inr b)) => .inl (.inr (.inr b))
    | .inl (.inr (.inl _)) => .inr false
    | .inr (.inr (.inl _)) => .inr true
  left_inv x := by rcases x with ((i|i)|(a|b))|b <;> first | rfl | (cases b <;> rfl)
  right_inv x := by rcases x with (i|u|a)|(i|u|b) <;> rfl

def doubleMinusIndex : DoubleInternal I A B ⊕ Bool ≃
    (I ⊕ (Unit ⊕ B)) ⊕ (I ⊕ (Unit ⊕ A)) where
  toFun
    | .inl (.inl (.inl i)) => .inl (.inl i)
    | .inl (.inl (.inr i)) => .inr (.inl i)
    | .inl (.inr (.inl a)) => .inr (.inr (.inr a))
    | .inl (.inr (.inr b)) => .inl (.inr (.inr b))
    | .inr false => .inr (.inr (.inl ()))
    | .inr true => .inl (.inr (.inl ()))
  invFun
    | .inl (.inl i) => .inl (.inl (.inl i))
    | .inr (.inl i) => .inl (.inl (.inr i))
    | .inr (.inr (.inr a)) => .inl (.inr (.inl a))
    | .inl (.inr (.inr b)) => .inl (.inr (.inr b))
    | .inr (.inr (.inl _)) => .inr false
    | .inl (.inr (.inl _)) => .inr true
  left_inv x := by rcases x with ((i|i)|(a|b))|b <;> first | rfl | (cases b <;> rfl)
  right_inv x := by rcases x with (i|u|b)|(i|u|a) <;> rfl

/-- Double an open band and sew every non-short-end interface across the two
copies. Exactly four short ends remain. This is an exhaustive whole-port
construction, not merely a list of proposed endpoints. -/
noncomputable def double (a₀ : A) (b₀ : B) :
    PortPatch (sumKind kind (mirrorKind kind))
      (DoubleInternal I {a : A // a ≠ a₀} {b : B // b ≠ b₀}) Bool Bool := by
  let pa : I ⊕ (Unit ⊕ {a : A // a ≠ a₀}) ≃ PortAt kind true :=
    (Equiv.sumCongr (Equiv.refl I) (markInterface a₀)).trans P.plus
  let pb : I ⊕ (Unit ⊕ {b : B // b ≠ b₀}) ≃ PortAt kind false :=
    (Equiv.sumCongr (Equiv.refl I) (markInterface b₀)).trans P.minus
  let pl := (doublePlusIndex (I:=I) (A:={a : A // a ≠ a₀}) (B:={b : B // b ≠ b₀})).trans
    ((Equiv.sumCongr pa (pb.trans (mirrorPortAt kind false))).trans
      (sumPortAt kind (mirrorKind kind) true))
  let mi := (doubleMinusIndex (I:=I) (A:={a : A // a ≠ a₀}) (B:={b : B // b ≠ b₀})).trans
    ((Equiv.sumCongr pb (pa.trans (mirrorPortAt kind true))).trans
      (sumPortAt kind (mirrorKind kind) false))
  refine ⟨pl,mi,?_⟩
  intro i
  rcases i with (i|i)|(a|b)
  · exact P.internalArity i
  · change (kind (P.plus (.inl i)).val.1).mirror.arity
        ((kind (P.plus (.inl i)).val.1).mirrorPort (P.plus (.inl i)).val.2) =
      (kind (P.minus (.inl i)).val.1).mirror.arity
        ((kind (P.minus (.inl i)).val.1).mirrorPort (P.minus (.inl i)).val.2)
    rw [Kind.mirror_arity,Kind.mirror_arity]
    exact (P.internalArity i).symm
  · exact (kind (P.plus (.inr a.val)).val.1).mirror_arity _
  · exact ((kind (P.minus (.inr b.val)).val.1).mirror_arity _).symm

@[simp] lemma double_plus_short (a₀ : A) (b₀ : B) (b : Bool) :
    (P.double a₀ b₀).plus (.inr b) =
      if b then sumPortAt kind (mirrorKind kind) true (.inr (mirrorPortAt kind false (P.minus (.inr b₀))))
      else sumPortAt kind (mirrorKind kind) true (.inl (P.plus (.inr a₀))) := by
  cases b <;> rfl

@[simp] lemma double_minus_short (a₀ : A) (b₀ : B) (b : Bool) :
    (P.double a₀ b₀).minus (.inr b) =
      if b then sumPortAt kind (mirrorKind kind) false (.inl (P.minus (.inr b₀)))
      else sumPortAt kind (mirrorKind kind) false (.inr (mirrorPortAt kind true (P.plus (.inr a₀)))) := by
  cases b <;> rfl

/-- Identifying matching short ends supplies an honest closed occurrence
assembly; the external matching is itself equal-arity, as required. -/
noncomputable def doubledWiring (a₀ : A) (b₀ : B) : PortWiring (sumKind kind (mirrorKind kind)) :=
  (P.double a₀ b₀).complete (Equiv.refl Bool) (by
    intro b
    cases b
    · exact (kind (P.plus (.inr a₀)).val.1).mirror_arity _
    · exact ((kind (P.minus (.inr b₀)).val.1).mirror_arity _).symm)


end PortPatch
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
variable {V F : Type} {kind : V → Kind} (W : PortWiring kind)
    (d : (v : V) → Decoration (kind v) F)

/-- Literal ordered color matching for a whole seam. Repeated names retain
separate coordinates; child reindexing is forced by the seam's arity equality. -/
def PortWiring.ColorMatch : Prop := ∀ (p : W.Seam) (i : Option (Fin (W.seamArity p))),
    (d p.val.1).portColor p.val.2 i =
      (d (W.wire p).val.1).portColor (W.wire p).val.2
        (i.map (finCongr (W.arity p).symm))

noncomputable def PortWiring.seamColor : Side W.Seam W.seamArity → F
  | ⟨p,i⟩ => (d p.val.1).portColor p.val.2 i

lemma portColor_some_congr (p q : LocalPort V kind) (hp : p=q)
    (i : Fin ((kind p.1).arity p.2)) (j : Fin ((kind q.1).arity q.2))
    (hij : i.val=j.val) : (d p.1).portColor p.2 (some i) =
      (d q.1).portColor q.2 (some j) := by
  subst q
  have hi : i=j := Fin.ext hij
  subst j
  rfl

lemma val_transport {a b : ℕ} (h : a=b) (x : Fin a) :
    ((h ▸ x) : Fin b).val=x.val := by cases h; rfl

lemma PortWiring.seamColor_atPort (h : W.ColorMatch d) (p : LocalPort V kind)
    (c : Option ((kind p.1).table.Child p.2)) :
    W.seamColor d (W.sideOf ⟨p.1,p.2,c⟩)=(d p.1).color ⟨p.2,c⟩ := by
  obtain ⟨⟨s,b⟩,rfl⟩ := W.attach.symm.surjective p
  cases b
  · change Option ((kind (W.wire s).val.1).table.Child (W.wire s).val.2) at c
    change W.seamColor d (W.sideOf ⟨(W.wire s).val.1,(W.wire s).val.2,c⟩)=(d (W.wire s).val.1).color ⟨(W.wire s).val.2,c⟩
    have he : W.endOf (W.wire s).val=(s,false) := W.endOf_portAt (s,false)
    cases c with
    | none =>
      have hh := h s none
      change (d s.val.1).color ⟨s.val.2,none⟩ =
        (d (W.wire s).val.1).color ⟨(W.wire s).val.2,none⟩ at hh
      dsimp only [PortWiring.sideOf,PortWiring.seamColor,PortWiring.attach,
        Decoration.portColor,Option.map_none,PortWiring.seamArity,Equiv.coe_fn_mk]
      erw [he]
      exact hh
    | some c =>
      have hh := h s (some (finCongr (W.arity s) ((kind (W.wire s).val.1).childEnumeration
        (W.wire s).val.2 c)))
      change (d s.val.1).portColor s.val.2
          (some (finCongr (W.arity s) ((kind (W.wire s).val.1).childEnumeration (W.wire s).val.2 c))) =
        (d (W.wire s).val.1).portColor (W.wire s).val.2
          (some (finCongr (W.arity s).symm (finCongr (W.arity s)
            ((kind (W.wire s).val.1).childEnumeration (W.wire s).val.2 c)))) at hh
      have hi : finCongr (W.arity s).symm (finCongr (W.arity s)
            ((kind (W.wire s).val.1).childEnumeration (W.wire s).val.2 c)) =
          (kind (W.wire s).val.1).childEnumeration (W.wire s).val.2 c := Fin.ext rfl
      rw [hi,Decoration.portColor_child] at hh
      apply Eq.trans _ hh
      apply portColor_some_congr d _ _
        (congrArg (fun z : W.Seam × Bool => z.1.val) he)
      exact val_transport _ _
  · change Option ((kind s.val.1).table.Child s.val.2) at c
    change W.seamColor d (W.sideOf ⟨s.val.1,s.val.2,c⟩)=(d s.val.1).color ⟨s.val.2,c⟩
    have he : W.endOf s.val=(s,true) := W.endOf_portAt (s,true)
    cases c with
    | none =>
      dsimp only [PortWiring.seamColor,PortWiring.sideOf,Option.map_none,
        PortWiring.attach,Decoration.portColor,Option.map_none,PortWiring.seamArity,Equiv.coe_fn_mk]
      erw [he]
    | some c =>
      apply Eq.trans _ ((d s.val.1).portColor_child s.val.2 c)
      apply portColor_some_congr d _ _
        (congrArg (fun z : W.Seam × Bool => z.1.val) he)
      exact val_transport _ _

lemma PortWiring.seamColor_sideOf (h : W.ColorMatch d) (x : LocalEnd V kind) :
    W.seamColor d (W.sideOf x)=(d x.1).color x.2 :=
  W.seamColor_atPort d h ⟨x.1,x.2.1⟩ x.2.2

/-- Local decorations with proved complete seam matching produce an actual
allowed occurrence assembly, not only rank/port endpoint lists. -/
noncomputable def PortWiring.colored (h : W.ColorMatch d) : PortAssembly F W.Seam V W.seamArity :=
  W.assemble (W.seamColor d) (by
    intro x
    rw [W.seamColor_sideOf d h,W.seamColor_sideOf d h]
    exact (d x.1).corner x.2)

end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type} {k : Kind}

noncomputable def Decoration.signature (d : Decoration k F) (p : k.table.Port) : F × List F :=
  (d.portColor p none,d.children p)

@[simp] lemma Decoration.mirror_signature (d : Decoration k F) (p : k.table.Port) :
    d.mirror.signature (k.mirrorPort p)=d.signature p := by
  cases k with
  | passage m t => cases p <;> rfl
  | splitting a b c r => cases r <;> cases p <;> rfl

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
variable {V F : Type} {kind : V → Kind} (d : (v : V) → Decoration (kind v) F)

noncomputable def portSignature (p : LocalPort V kind) : F × List F :=
  (d p.1).signature p.2

lemma PortWiring.colorMatch_of_signature (W : PortWiring kind)
    (h : ∀ p,portSignature d p.val=portSignature d (W.wire p).val) : W.ColorMatch d := by
  intro p i
  have hh := h p
  cases i with
  | none => exact congrArg Prod.fst hh
  | some i => exact children_ext _ _ _ _ (congrArg Prod.snd hh) (W.arity p).symm i

variable {I A B : Type} (P : PortPatch kind I A B)

/-- Complete ordered names on each internal whole seam, before closing the
four short-end interfaces. -/
def PortPatch.SignatureMatch : Prop := ∀ i,
  portSignature d (P.plus (.inl i)).val=portSignature d (P.minus (.inl i)).val

lemma PortPatch.complete_colorMatch (e : A ≃ B)
    (ha : ∀ a,(kind (P.minus (.inr (e a))).val.1).arity (P.minus (.inr (e a))).val.2=
      (kind (P.plus (.inr a)).val.1).arity (P.plus (.inr a)).val.2)
    (hi : P.SignatureMatch d)
    (he : ∀ a,portSignature d (P.plus (.inr a)).val=portSignature d (P.minus (.inr (e a))).val) :
    (P.complete e ha).ColorMatch d := by
  apply PortWiring.colorMatch_of_signature
  intro p
  obtain ⟨z,rfl⟩ := P.plus.surjective p
  cases z with
  | inl i => rw [P.complete_internal]; exact hi i
  | inr a => rw [P.complete_external]; exact he a

noncomputable def doubleDecoration : (v : V ⊕ V) → Decoration (sumKind kind (mirrorKind kind) v) F
  | .inl v => d v
  | .inr v => (d v).mirror

@[simp] lemma doubleSignature_left (p : LocalPort V kind) :
    portSignature (doubleDecoration d) ⟨.inl p.1,p.2⟩=portSignature d p := rfl
@[simp] lemma doubleSignature_right (p : LocalPort V kind) :
    portSignature (doubleDecoration d) ⟨.inr p.1,(kind p.1).mirrorPort p.2⟩=portSignature d p :=
  (d p.1).mirror_signature p.2

lemma PortPatch.double_signatureMatch (h : P.SignatureMatch d) (a₀ : A) (b₀ : B) :
    (P.double a₀ b₀).SignatureMatch (doubleDecoration d) := by
  intro i
  rcases i with (i|i)|(a|b)
  · exact h i
  · change (d (P.minus (.inl i)).val.1).mirror.signature
        ((kind (P.minus (.inl i)).val.1).mirrorPort (P.minus (.inl i)).val.2)=
      (d (P.plus (.inl i)).val.1).mirror.signature
        ((kind (P.plus (.inl i)).val.1).mirrorPort (P.plus (.inl i)).val.2)
    simp only [Decoration.mirror_signature]
    exact (h i).symm
  · exact ((d (P.plus (.inr a.val)).val.1).mirror_signature _).symm
  · exact (d (P.minus (.inr b.val)).val.1).mirror_signature _

lemma PortPatch.doubledWiring_colorMatch (h : P.SignatureMatch d) (a₀ : A) (b₀ : B) :
    (P.doubledWiring a₀ b₀).ColorMatch (doubleDecoration d) := by
  apply PortPatch.complete_colorMatch
  · exact P.double_signatureMatch d h a₀ b₀
  · intro b
    cases b
    · exact ((d (P.plus (.inr a₀)).val.1).mirror_signature _).symm
    · exact (d (P.minus (.inr b₀)).val.1).mirror_signature _

end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

lemma Decoration.signature_eq_of_colors {k l : Kind} (d : Decoration k F) (e : Decoration l F)
    (p : k.table.Port) (q : l.table.Port) (ha : k.arity p=l.arity q)
    (h : ∀ i, d.portColor p i=e.portColor q (i.map (finCongr ha))) :
    d.signature p=e.signature q := by
  apply Prod.ext (h none)
  change List.ofFn (fun i => d.portColor p (some i))=List.ofFn (fun i => e.portColor q (some i))
  rw [List.ofFn_congr ha]
  congr 1
  funext i
  have hi := h (some (finCongr ha.symm i))
  have hh : finCongr ha (finCongr ha.symm i)=i := Fin.ext rfl
  change d.portColor p (some (finCongr ha.symm i))=
    e.portColor q (some (finCongr ha (finCongr ha.symm i))) at hi
  rw [hh] at hi
  exact hi

namespace RealizedBand
variable {parent : F} {a b : List F} (B : RealizedBand parent a b)

lemma patch_signatureMatch : B.patch.SignatureMatch B.decoration := by
  intro i
  change (B.decoration i.succ).signature (B.kind i.succ).input=
    (B.decoration i.castSucc).signature (B.kind i.castSucc).output
  exact (Decoration.signature_eq_of_colors _ _ _ _ (B.arity_match i) (B.color_match i)).symm

noncomputable def shortFirst :=
  (⟨VariableGallery.input B.kind 0,VariableGallery.first_exposed B.kind⟩ :
    {p : PortAt B.kind true // p∉Set.range (VariableGallery.internalPlus B.kind)})
noncomputable def shortLast :=
  (⟨VariableGallery.output B.kind (Fin.last B.length),VariableGallery.last_exposed B.kind⟩ :
    {p : PortAt B.kind false // p∉Set.range (VariableGallery.internalMinus B.kind)})

noncomputable def doublePatch := B.patch.double B.shortFirst B.shortLast
noncomputable def doubleWiring := B.patch.doubledWiring B.shortFirst B.shortLast

lemma double_colorMatch : B.doubleWiring.ColorMatch (doubleDecoration B.decoration) :=
  B.patch.doubledWiring_colorMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast

/-- All longitudinal and transverse whole seams are present, with precisely
matching original ordered color occurrences. No independent child-germ
matching is used. Short ends here are closed against their mirror copies;
splicing them into the old exterior remains a separate necessary operation. -/
noncomputable def doubleAssembly : PortAssembly F B.doubleWiring.Seam
    (Fin (B.length+1) ⊕ Fin (B.length+1)) B.doubleWiring.seamArity :=
  B.doubleWiring.colored (doubleDecoration B.decoration) B.double_colorMatch

@[simp] lemma doubleAssembly_color (x : LocalEnd (Fin (B.length+1) ⊕ Fin (B.length+1))
    (sumKind B.kind (mirrorKind B.kind))) :
    B.doubleAssembly.facet (B.doubleWiring.sideOf x)=
      (doubleDecoration B.decoration x.1).color x.2 :=
  B.doubleWiring.seamColor_sideOf _ B.double_colorMatch x

end RealizedBand
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace PortAssembly
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity)

/-- Enumerate the genuine ends of the old whole seams. -/
def portAt (b : Bool) : S ≃ PortAt A.kind b where
  toFun s := ⟨A.attach.symm (s,b),by rw [← A.endpoint]; simp⟩
  invFun p := (A.attach p.val).1
  left_inv s := by simp
  right_inv p := by
    apply Subtype.ext
    change A.attach.symm ((A.attach p.val).1,b)=p.val
    have he : ((A.attach p.val).1,b)=A.attach p.val :=
      Prod.ext rfl ((A.endpoint p.val).trans p.property).symm
    rw [he]
    exact A.attach.symm_apply_apply p.val

@[simp] lemma attach_portAt (s : S) (b : Bool) :
    A.attach (A.portAt b s).val=(s,b) := A.attach.apply_symm_apply _

@[simp] lemma portAt_arity (s : S) (b : Bool) :
    (A.kind (A.portAt b s).val.1).arity (A.portAt b s).val.2=arity s := by
  have h := A.count (A.portAt b s).val
  rw [A.attach_portAt] at h
  exact h.symm

/-- Decoration extracted from the actual old incidence, not chosen colors. -/
noncomputable def decoration (v : V) : Decoration (A.kind v) F where
  color x := A.facet (A.realize ⟨v,x⟩).1
  corner x := A.vertexAssembly.facetContinuation ⟨v,x⟩

lemma decoration_portColor (p : LocalPort V A.kind)
    (i : Option (Fin ((A.kind p.1).arity p.2))) :
    (A.decoration p.1).portColor p.2 i=
      A.facet ⟨(A.attach p).1,i.map (finCongr (A.count p).symm)⟩ := by
  cases i with
  | none => rfl
  | some i =>
    change A.facet ⟨(A.attach p).1,some (finCongr (A.count p).symm
      ((A.kind p.1).childEnumeration p.2 ((A.kind p.1).childEnumeration p.2 |>.symm <| i)))⟩=_
    rw [Equiv.apply_symm_apply]
    rfl

noncomputable def seamSignature (s : S) : F × List F :=
  (A.facet ⟨s,none⟩,List.ofFn (fun i => A.facet ⟨s,some i⟩))

lemma decoration_signature (p : LocalPort V A.kind) :
    portSignature A.decoration p=A.seamSignature (A.attach p).1 := by
  apply Prod.ext
  · exact A.decoration_portColor p none
  · change List.ofFn (fun i => (A.decoration p.1).portColor p.2 (some i))=_
    simp_rw [A.decoration_portColor]
    rw [List.ofFn_congr (A.count p).symm]
    rfl

@[simp] lemma portAt_signature (s : S) (b : Bool) :
    portSignature A.decoration (A.portAt b s).val=A.seamSignature s := by
  rw [A.decoration_signature,A.attach_portAt]

end PortAssembly
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type} {k l : Kind}
lemma Decoration.arity_of_signature (d : Decoration k F) (e : Decoration l F)
    {p : k.table.Port} {q : l.table.Port} (h : d.signature p=e.signature q) :
    k.arity p=l.arity q := by
  have hh := congrArg (fun z : F × List F => z.2.length) h
  simpa [Decoration.signature,Decoration.children] using hh
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
variable {F S V W I : Type} {arity : S → ℕ}
    (A : PortAssembly F S V arity) {kind : W → Kind}
    (P : PortPatch kind I Bool Bool) (d : (w : W) → Decoration (kind w) F)

noncomputable def graftDecoration : (v : V ⊕ W) → Decoration (sumKind A.kind kind v) F
  | .inl v => A.decoration v
  | .inr w => d w

noncomputable def graftPlus : S ⊕ (I ⊕ Bool) ≃ PortAt (sumKind A.kind kind) true :=
  (Equiv.sumCongr (A.portAt true) P.plus).trans (sumPortAt A.kind kind true)
noncomputable def graftMinus : S ⊕ (I ⊕ Bool) ≃ PortAt (sumKind A.kind kind) false :=
  (Equiv.sumCongr (A.portAt false) P.minus).trans (sumPortAt A.kind kind false)

/-- The SAME seam handle cut has exactly this three-cycle, not identity
closure: the outer ends lengthen its old boundary, and the mirror gallery
self-closes as the new inner boundary. -/
noncomputable def graftCycle (q : S) : Equiv.Perm (S ⊕ (I ⊕ Bool)) :=
  Equiv.swap (.inl q) (.inr (.inr false)) * Equiv.swap (.inl q) (.inr (.inr true))

@[simp] lemma graftCycle_q (q : S) : graftCycle (I:=I) q (.inl q)=.inr (.inr true) := by
  simp [graftCycle,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
@[simp] lemma graftCycle_false (q : S) : graftCycle (I:=I) q (.inr (.inr false))=.inl q := by
  simp [graftCycle,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
@[simp] lemma graftCycle_true (q : S) : graftCycle (I:=I) q (.inr (.inr true))=.inr (.inr false) := by
  simp [graftCycle,Equiv.Perm.mul_apply]
@[simp] lemma graftCycle_internal (q : S) (i : I) :
    graftCycle q (.inr (.inl i))=.inr (.inl i) := by
  simp [graftCycle,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
lemma graftCycle_old (q s : S) (h : s≠q) : graftCycle (I:=I) q (.inl s)=.inl s := by
  simp [graftCycle,Equiv.Perm.mul_apply,Equiv.swap_apply_def,h]

lemma graft_signature (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q)
    (z : S ⊕ (I ⊕ Bool)) :
    portSignature (graftDecoration A d) (graftPlus A P z).val=
      portSignature (graftDecoration A d) (graftMinus A P (graftCycle q z)).val := by
  rcases z with s|(i|b)
  · by_cases hs : s=q
    · subst s
      rw [graftCycle_q]
      change portSignature A.decoration (A.portAt true q).val=portSignature d (P.minus (.inr true)).val
      rw [A.portAt_signature,hm]
    · rw [graftCycle_old q s hs]
      change portSignature A.decoration (A.portAt true s).val=portSignature A.decoration (A.portAt false s).val
      rw [A.portAt_signature,A.portAt_signature]
  · rw [graftCycle_internal]
    exact hi i
  · cases b
    · rw [graftCycle_false]
      change portSignature d (P.plus (.inr false)).val=portSignature A.decoration (A.portAt false q).val
      rw [hp,A.portAt_signature]
    · rw [graftCycle_true]
      exact (hp true).trans (hm false).symm

/-- Literal whole-port inverse-band wiring on the disjoint union of the old
vertices and ALL band vertices. -/
noncomputable def graftWiring (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q) :
    PortWiring (sumKind A.kind kind) where
  wire := (graftPlus A P).symm |>.trans (graftCycle q) |>.trans (graftMinus A P)
  arity p := by
    obtain ⟨z,rfl⟩ := (graftPlus A P).surjective p
    have he : (((graftPlus A P).symm.trans (graftCycle q)).trans (graftMinus A P))
        (graftPlus A P z)=graftMinus A P (graftCycle q z) := by simp
    exact (congrArg (fun p : PortAt (sumKind A.kind kind) false =>
      (sumKind A.kind kind p.val.1).arity p.val.2) he).trans
      (Decoration.arity_of_signature _ _ (graft_signature A P d q hi hp hm z)).symm

lemma graftWiring_colorMatch (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q) :
    (graftWiring A P d q hi hp hm).ColorMatch (graftDecoration A d) := by
  apply PortWiring.colorMatch_of_signature
  intro p
  obtain ⟨z,rfl⟩ := (graftPlus A P).surjective p
  change portSignature _ _=portSignature _ ((graftMinus A P) (graftCycle q ((graftPlus A P).symm ((graftPlus A P) z)))).val
  rw [Equiv.symm_apply_apply]
  exact graft_signature A P d q hi hp hm z

noncomputable def graftAssembly (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q) :=
  (graftWiring A P d q hi hp hm).colored (graftDecoration A d)
    (graftWiring_colorMatch A P d q hi hp hm)

end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F G : Type}

@[simp] lemma Decoration.map_portColor {k : Kind} (d : Decoration k F) (f : F → G)
    (p : k.table.Port) (i : Option (Fin (k.arity p))) :
    (d.map f).portColor p i=f (d.portColor p i) := rfl
@[simp] lemma Decoration.map_children {k : Kind} (d : Decoration k F) (f : F → G)
    (p : k.table.Port) : (d.map f).children p=(d.children p).map f := by
  simp only [Decoration.children,List.map_ofFn]
  rfl

namespace RealizedBand
variable {parent : F} {a b : List F} (B : RealizedBand parent a b)

lemma first_signature : portSignature B.decoration (B.patch.plus (.inr B.shortFirst)).val=(parent,a) := by
  exact Prod.ext B.input_parent B.input_children
lemma last_signature : portSignature B.decoration (B.patch.minus (.inr B.shortLast)).val=(parent,b) := by
  exact Prod.ext B.output_parent B.output_children

lemma double_signature_plus (i : Bool) :
    portSignature (doubleDecoration B.decoration) (B.doublePatch.plus (.inr i)).val=
      (parent,if i then b else a) := by
  cases i
  · exact B.first_signature
  · exact ((B.decoration (Fin.last B.length)).mirror_signature _).trans B.last_signature
lemma double_signature_minus (i : Bool) :
    portSignature (doubleDecoration B.decoration) (B.doublePatch.minus (.inr i)).val=
      (parent,if i then b else a) := by
  cases i
  · exact ((B.decoration 0).mirror_signature _).trans B.first_signature
  · exact B.last_signature
end RealizedBand
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace PortAssembly
variable {F G S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity)

def mapFacet (f : F → G) : PortAssembly G S V arity where
  kind := A.kind
  attach := A.attach
  count := A.count
  endpoint := A.endpoint
  facet s := f (A.facet s)
  facetContinuation x := congrArg f (A.facetContinuation x)

noncomputable def seamChildren (q : S) : List F := List.ofFn (fun i => A.facet ⟨q,some i⟩)

/-- A actual gallery at the two old ends, including genuine transverse seams,
is spliced by the same-q inverse-cut three-cycle. The endpoint lists are those
of the OLD seam, so each original child occurrence survives in its own slot. -/
noncomputable def graftBand (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q)) :=
  graftAssembly A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl)

end PortAssembly
end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace PortWiring
variable {V F : Type} {kind : V → Kind} (W : PortWiring kind)

lemma sideOf_positive_parent (p : W.Seam) :
    W.sideOf ⟨p.val.1,p.val.2,none⟩=⟨p,none⟩ := by
  apply sideNumber_injective
  rw [W.sideOf_number]
  have h := W.endOf_portAt (p,true)
  change W.endOf p.val=(p,true) at h
  rw [h]
  rfl

lemma sideOf_negative_parent (p : PortAt kind false) :
    W.sideOf ⟨p.val.1,p.val.2,none⟩=⟨W.wire.symm p,none⟩ := by
  apply sideNumber_injective
  rw [W.sideOf_number]
  have h := W.endOf_portAt (W.wire.symm p,false)
  change W.endOf (W.wire (W.wire.symm p)).val=(W.wire.symm p,false) at h
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  rfl

lemma parent_next (d : (v : V) → Decoration (kind v) F) (hd : W.ColorMatch d)
    (p : W.Seam) (u : PortAt kind false)
    (hm : localMate (⟨p.val.1,p.val.2,none⟩ : LocalEnd V kind)=⟨u.val.1,u.val.2,none⟩) :
    (W.colored d hd).vertexAssembly.corners.boundaryNext ⟨p,none⟩=
      ⟨W.wire.symm u,none⟩ := by
  rw [← W.sideOf_positive_parent p]
  change (W.assemble _ _).vertexAssembly.corners.boundaryNext _=_
  rw [W.boundaryNext_local _ _ _ (by exact p.property),hm,W.sideOf_negative_parent]
end PortWiring

variable {F S V W I : Type} {arity : S → ℕ} (A : PortAssembly F S V arity)
    {kind : W → Kind} (P : PortPatch kind I Bool Bool) (d : (w : W) → Decoration (kind w) F)
variable (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q)

lemma graft_wire_plus (z : S ⊕ (I ⊕ Bool)) :
    (graftWiring A P d q hi hp hm).wire (graftPlus A P z)=
      graftMinus A P (graftCycle q z) := by
  change graftMinus A P (graftCycle q ((graftPlus A P).symm (graftPlus A P z)))=_
  rw [Equiv.symm_apply_apply]

namespace PortPatch
variable {U J C E : Type} {k : U → Kind} (Q : PortPatch k J C E) (a : C) (b : E)
@[simp] lemma double_plus_original (j : J) :
    (Q.double a b).plus (.inl (.inl (.inl j)))=
      sumPortAt k (mirrorKind k) true (.inl (Q.plus (.inl j))) := rfl
@[simp] lemma double_minus_original (j : J) :
    (Q.double a b).minus (.inl (.inl (.inl j)))=
      sumPortAt k (mirrorKind k) false (.inl (Q.minus (.inl j))) := rfl
@[simp] lemma double_plus_mirror (j : J) :
    (Q.double a b).plus (.inl (.inl (.inr j)))=
      sumPortAt k (mirrorKind k) true (.inr (mirrorPortAt k false (Q.minus (.inl j)))) := rfl
@[simp] lemma double_minus_mirror (j : J) :
    (Q.double a b).minus (.inl (.inl (.inr j)))=
      sumPortAt k (mirrorKind k) false (.inr (mirrorPortAt k true (Q.plus (.inl j)))) := rfl
end PortPatch
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace BandGraft
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))

abbrev kind := sumKind A.kind (sumKind B.kind (mirrorKind B.kind))
noncomputable abbrev wiring := graftWiring A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl)

noncomputable def oldPort (s : S) (b : Bool) : PortAt (kind A q B) b :=
  sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) b (.inl (A.portAt b s))
noncomputable def originalPort (v : Fin (B.length+1)) (b : Bool) : PortAt (kind A q B) b :=
  sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) b (.inr
    (sumPortAt B.kind (mirrorKind B.kind) b (.inl
      (if h : b=true then h ▸ VariableGallery.input B.kind v
        else (Bool.eq_false_iff.mpr h) ▸ VariableGallery.output B.kind v))))
noncomputable def mirrorInput (v : Fin (B.length+1)) : PortAt (kind A q B) false :=
  sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) false (.inr
    (sumPortAt B.kind (mirrorKind B.kind) false (.inr
      (mirrorPortAt B.kind true (VariableGallery.input B.kind v)))))
noncomputable def mirrorOutput (v : Fin (B.length+1)) : PortAt (kind A q B) true :=
  sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) true (.inr
    (sumPortAt B.kind (mirrorKind B.kind) true (.inr
      (mirrorPortAt B.kind false (VariableGallery.output B.kind v)))))

lemma original_corner (v : Fin (B.length+1)) :
    localMate (⟨(originalPort A q B v true).val.1,(originalPort A q B v true).val.2,none⟩ :
      LocalEnd _ (kind A q B))=
    ⟨(originalPort A q B v false).val.1,(originalPort A q B v false).val.2,none⟩ := by
  change (⟨.inr (.inl v),(B.kind v).table.mate ⟨(B.kind v).input,none⟩⟩ : LocalEnd _ (kind A q B))=_
  rw [Kind.principal_corner]
  rfl

lemma mirror_corner (v : Fin (B.length+1)) :
    localMate (⟨(mirrorOutput A q B v).val.1,(mirrorOutput A q B v).val.2,none⟩ :
      LocalEnd _ (kind A q B))=
    ⟨(mirrorInput A q B v).val.1,(mirrorInput A q B v).val.2,none⟩ := by
  have hi := (B.kind v).table.involutive ⟨(B.kind v).input,none⟩
  rw [Kind.principal_corner] at hi
  have hm := (B.kind v).mirror_mate ⟨(B.kind v).output,none⟩
  rw [hi] at hm
  exact congrArg (fun z => (⟨.inr (.inr v),z⟩ : LocalEnd _ (kind A q B))) hm.symm

lemma wire_original (j : Fin B.length) :
    (wiring A q B).wire (originalPort A q B j.succ true)=
      originalPort A q B j.castSucc false := by
  have h := graft_wire_plus A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl)
    (.inr (.inl (.inl (.inl j))))
  rw [graftCycle_internal] at h
  exact h

lemma wire_mirror (j : Fin B.length) :
    (wiring A q B).wire (mirrorOutput A q B j.castSucc)=
      mirrorInput A q B j.succ := by
  have h := graft_wire_plus A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl)
    (.inr (.inl (.inl (.inr j))))
  rw [graftCycle_internal] at h
  exact h

lemma wire_first : (wiring A q B).wire (originalPort A q B 0 true)=oldPort A q B q false := by
  have h := graft_wire_plus A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl) (.inr (.inr false))
  rw [graftCycle_false] at h
  exact h

lemma wire_last : (wiring A q B).wire (oldPort A q B q true)=
    originalPort A q B (Fin.last B.length) false := by
  have h := graft_wire_plus A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl) (.inl q)
  rw [graftCycle_q] at h
  exact h

lemma wire_mirror_wrap : (wiring A q B).wire (mirrorOutput A q B (Fin.last B.length))=
    mirrorInput A q B 0 := by
  have h := graft_wire_plus A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl) (.inr (.inr true))
  rw [graftCycle_true] at h
  exact h

lemma wire_old (s : S) (hs : s≠q) :
    (wiring A q B).wire (oldPort A q B s true)=oldPort A q B s false := by
  have h := graft_wire_plus A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl) (.inl s)
  rwa [graftCycle_old q s hs] at h

end BandGraft
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace BandGraft
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))

noncomputable abbrev decoration := graftDecoration A (doubleDecoration B.decoration)
noncomputable abbrev colorMatch := graftWiring_colorMatch A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl)
noncomputable abbrev next := (A.graftBand q B).vertexAssembly.corners.boundaryNext
noncomputable def oldSide (s : S) : Side (wiring A q B).Seam (wiring A q B).seamArity :=
  ⟨oldPort A q B s true,none⟩
noncomputable def originalSide (v : Fin (B.length+1)) : Side (wiring A q B).Seam (wiring A q B).seamArity :=
  ⟨originalPort A q B v true,none⟩
noncomputable def mirrorSide (v : Fin (B.length+1)) : Side (wiring A q B).Seam (wiring A q B).seamArity :=
  ⟨mirrorOutput A q B v,none⟩

lemma next_original (j : Fin B.length) :
    next A q B (originalSide A q B j.castSucc)=originalSide A q B j.succ := by
  have h := (wiring A q B).parent_next (decoration A q B) (colorMatch A q B)
    (originalPort A q B j.castSucc true) (originalPort A q B j.castSucc false)
    (original_corner A q B j.castSucc)
  rw [← wire_original A q B j,Equiv.symm_apply_apply] at h
  exact h

lemma next_original_last : next A q B (originalSide A q B (Fin.last B.length))=oldSide A q B q := by
  have h := (wiring A q B).parent_next (decoration A q B) (colorMatch A q B)
    (originalPort A q B (Fin.last B.length) true) (originalPort A q B (Fin.last B.length) false)
    (original_corner A q B (Fin.last B.length))
  rw [← wire_last A q B,Equiv.symm_apply_apply] at h
  exact h

lemma next_mirror (j : Fin B.length) :
    next A q B (mirrorSide A q B j.succ)=mirrorSide A q B j.castSucc := by
  have h := (wiring A q B).parent_next (decoration A q B) (colorMatch A q B)
    (mirrorOutput A q B j.succ) (mirrorInput A q B j.succ) (mirror_corner A q B j.succ)
  rw [← wire_mirror A q B j,Equiv.symm_apply_apply] at h
  exact h

lemma next_mirror_zero : next A q B (mirrorSide A q B 0)=mirrorSide A q B (Fin.last B.length) := by
  have h := (wiring A q B).parent_next (decoration A q B) (colorMatch A q B)
    (mirrorOutput A q B 0) (mirrorInput A q B 0) (mirror_corner A q B 0)
  rw [← wire_mirror_wrap A q B,Equiv.symm_apply_apply] at h
  exact h

end BandGraft
namespace PortAssembly
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity)
lemma realize_portAt_parent (s : S) (b : Bool) :
    A.realize ⟨(A.portAt b s).val.1,(A.portAt b s).val.2,none⟩=(⟨s,none⟩,b) := by
  rw [A.realize_apply]
  change ((⟨(A.attach (A.portAt b s).val).1,none⟩ : Side S arity),
    (A.attach (A.portAt b s).val).2)=_
  rw [A.attach_portAt]

lemma parent_corner_of_next (s t : S)
    (h : A.vertexAssembly.corners.boundaryNext ⟨s,none⟩=⟨t,none⟩) :
    localMate (⟨(A.portAt true s).val.1,(A.portAt true s).val.2,none⟩ : LocalEnd V A.kind)=
      ⟨(A.portAt false t).val.1,(A.portAt false t).val.2,none⟩ := by
  have hm := A.vertexAssembly.corners.mate_finish (⟨s,none⟩ : Side S arity)
  change A.vertexAssembly.corners.mate (finish ⟨s,none⟩)=
    start (A.vertexAssembly.corners.boundaryNext ⟨s,none⟩) at hm
  rw [h] at hm
  apply A.realize.injective
  rw [A.realize_portAt_parent]
  have he : A.realize.symm (finish (⟨s,none⟩ : Side S arity))=
      ⟨(A.portAt true s).val.1,(A.portAt true s).val.2,none⟩ := by
    apply A.realize.injective
    rw [A.realize.apply_symm_apply,A.realize_portAt_parent]
    rfl
  change (A.realize (localMate (A.realize.symm (finish ⟨s,none⟩))))=_ at hm
  rw [he] at hm
  exact hm
end PortAssembly

namespace BandGraft
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
lemma old_corner (s t : S)
    (h : A.vertexAssembly.corners.boundaryNext ⟨s,none⟩=⟨t,none⟩) :
    localMate (⟨(oldPort A q B s true).val.1,(oldPort A q B s true).val.2,none⟩ :
      LocalEnd _ (kind A q B))=
    ⟨(oldPort A q B t false).val.1,(oldPort A q B t false).val.2,none⟩ := by
  exact congrArg (fun x : LocalEnd V A.kind => (⟨.inl x.1,x.2⟩ : LocalEnd _ (kind A q B)))
    (A.parent_corner_of_next s t h)

lemma next_old_not_cut (s t : S) (ht : t≠q)
    (h : A.vertexAssembly.corners.boundaryNext ⟨s,none⟩=⟨t,none⟩) :
    next A q B (oldSide A q B s)=oldSide A q B t := by
  have he := (wiring A q B).parent_next (decoration A q B) (colorMatch A q B)
    (oldPort A q B s true) (oldPort A q B t false) (old_corner A q B s t h)
  rw [← wire_old A q B t ht,Equiv.symm_apply_apply] at he
  exact he

lemma next_old_cut (s : S)
    (h : A.vertexAssembly.corners.boundaryNext ⟨s,none⟩=⟨q,none⟩) :
    next A q B (oldSide A q B s)=originalSide A q B 0 := by
  have he := (wiring A q B).parent_next (decoration A q B) (colorMatch A q B)
    (oldPort A q B s true) (oldPort A q B q false) (old_corner A q B s q h)
  rw [← wire_first A q B,Equiv.symm_apply_apply] at he
  exact he
end BandGraft
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable

namespace VertexTable.RealizedBand
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
lemma parent_input (v : Fin (B.length+1)) :
    (B.decoration v).portColor (B.kind v).input none=p := by
  refine Fin.induction B.input_parent (fun j ih => ?_) v
  have hc := (B.decoration j.castSucc).corner ⟨(B.kind j.castSucc).input,none⟩
  rw [Kind.principal_corner] at hc
  exact (B.color_match j none).symm.trans (hc.trans ih)
lemma parent_output (v : Fin (B.length+1)) :
    (B.decoration v).portColor (B.kind v).output none=p := by
  have hc := (B.decoration v).corner ⟨(B.kind v).input,none⟩
  rw [Kind.principal_corner] at hc
  exact hc.trans (B.parent_input v)
end VertexTable.RealizedBand

namespace BandGraft
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
lemma mirrorSide_color (v : Fin (B.length+1)) :
    (A.graftBand q B).facet (mirrorSide A q B v)=A.facet ⟨q,none⟩ :=
  ((B.decoration v).mirror_color ⟨(B.kind v).output,none⟩).trans (B.parent_output v)
end BandGraft
end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence TwoFlagBand
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)

/-- The global no-parent-child fact used above follows from the exact
normalized maximal-rank hypotheses of the manuscript reduction. -/
theorem maximal_no_child_parent (h : D.Proper)
    (hn : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩)) :
    ∀ s i,D.ports.facet ⟨s,some i⟩≠D.ports.facet ⟨q,none⟩ := by
  intro s i he
  have hl := D.proper_child_lt h s i
  have hu := hn (D.ports.facet ⟨s,none⟩)
  rw [he] at hl
  omega
end IntegralCharacterVarieties.SurfacePresentation.Diagram

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_StripForest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite trails of secondary corners in a realized band.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical

/-- The child-seam graph of a half-band: internal seams have distinct ends and
strictly increasing layer. This will be constructed from the literal whole-
port gallery below, not requested as a lower-diagram hypothesis. -/
structure LayeredTrail (N E : Type) where
  bound : ℕ
  level : N → Fin (bound+1)
  source : E ↪ N
  target : E ↪ N
  increasing : ∀ e,level (source e)<level (target e)

namespace LayeredTrail
variable {N E : Type} (T : LayeredTrail N E)

noncomputable def root (x : N) : N :=
  if h : ∃ e,T.target e=x then root (T.source h.choose) else x
termination_by (T.level x).val
decreasing_by
  have hlt := T.increasing h.choose
  rw [h.choose_spec] at hlt
  exact hlt

noncomputable def run (x : N) : List N :=
  if h : ∃ e,T.source e=x then x::run (T.target h.choose) else [x]
termination_by T.bound-(T.level x).val
decreasing_by
  have hlt := T.increasing h.choose
  rw [h.choose_spec] at hlt
  have hbd := (T.level (T.target h.choose)).isLt
  change (T.level x).val<(T.level (T.target h.choose)).val at hlt
  omega

lemma root_of_source (x : N) (h : ¬∃ e,T.target e=x) : T.root x=x := by
  rw [root,dif_neg h]
lemma root_of_edge (e : E) : T.root (T.target e)=T.root (T.source e) := by
  rw [root,dif_pos ⟨e,rfl⟩]
  congr 2
  exact T.target.injective (Classical.choose_spec (show ∃ d,T.target d=T.target e from ⟨e,rfl⟩))
lemma run_of_sink (x : N) (h : ¬∃ e,T.source e=x) : T.run x=[x] := by
  rw [run,dif_neg h]
lemma run_of_edge (e : E) : T.run (T.source e)=T.source e::T.run (T.target e) := by
  rw [run,dif_pos ⟨e,rfl⟩]
  congr 3
  exact T.source.injective (Classical.choose_spec (show ∃ d,T.source d=T.source e from ⟨e,rfl⟩))

lemma root_external (x : N) : ¬∃ e,T.target e=T.root x := by
  induction h : (T.level x).val using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : ∃ e,T.target e=x
    · obtain ⟨e,rfl⟩ := he
      rw [T.root_of_edge]
      apply ih (T.level (T.source e)).val
      · have hh := T.increasing e
        change (T.level (T.source e)).val<(T.level (T.target e)).val at hh
        omega
      · rfl
    · rw [T.root_of_source x he]
      exact he

lemma mem_run_self (x : N) : x∈T.run x := by
  rw [run]
  split_ifs <;> simp

/-- Every actual corner node belongs to the run of an exposed end. -/
lemma mem_run_root (x : N) : x∈T.run (T.root x) := by
  induction h : (T.level x).val using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : ∃ e,T.target e=x
    · obtain ⟨e,rfl⟩ := he
      have hm : T.source e∈T.run (T.root (T.source e)) := ih (T.level (T.source e)).val
        (by have hh := T.increasing e; change (T.level (T.source e)).val<(T.level (T.target e)).val at hh; omega)
        _ rfl
      rw [T.root_of_edge]
      -- Any outgoing successor of a node in a run belongs to the same run.
      suffices hs : ∀ z,T.source e∈T.run z → T.target e∈T.run z from hs _ hm
      intro z hz
      induction k : T.bound-(T.level z).val using Nat.strong_induction_on generalizing z with
      | h m ihz =>
        by_cases hf : ∃ d,T.source d=z
        · obtain ⟨d,rfl⟩ := hf
          rw [T.run_of_edge,List.mem_cons] at hz ⊢
          rcases hz with hz|hz
          · have hed := T.source.injective hz
            subst d
            exact Or.inr (T.mem_run_self _)
          · exact Or.inr (ihz (T.bound-(T.level (T.target d)).val)
              (by have hh := T.increasing d; have hb := (T.level (T.target d)).isLt
                  change (T.level (T.source d)).val<(T.level (T.target d)).val at hh; omega)
              _ hz rfl)
        · rw [T.run_of_sink z hf,List.mem_singleton] at hz
          exact (hf ⟨e,hz⟩).elim
    · rw [T.root_of_source x he]
      exact T.mem_run_self x

end LayeredTrail
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence.LayeredTrail
open scoped Classical
variable {N E : Type} (T : LayeredTrail N E)

/-- Both endpoints of each literal strip run are exposed. -/
def reverse : LayeredTrail N E where
  bound := T.bound
  level x := (T.level x).rev
  source := T.target
  target := T.source
  increasing e := by simpa only [Fin.rev_lt_rev] using T.increasing e

noncomputable def tip (x : N) := T.reverse.root x

lemma tip_of_sink (x : N) (h : ¬∃ e,T.source e=x) : T.tip x=x := T.reverse.root_of_source x h
lemma tip_of_edge (e : E) : T.tip (T.source e)=T.tip (T.target e) := T.reverse.root_of_edge e

lemma tip_eq_of_mem_run {x y : N} (hy : y∈T.run x) : T.tip y=T.tip x := by
  induction h : T.bound-(T.level x).val using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : ∃ e,T.source e=x
    · obtain ⟨e,rfl⟩ := he
      rw [T.run_of_edge,List.mem_cons] at hy
      rcases hy with rfl|hy
      · rfl
      · refine (ih (T.bound-(T.level (T.target e)).val) ?_ hy rfl).trans (T.tip_of_edge e).symm
        have hh := T.increasing e
        have hb := (T.level (T.target e)).isLt
        change (T.level (T.source e)).val<(T.level (T.target e)).val at hh
        omega
    · rw [T.run_of_sink x he,List.mem_singleton] at hy
      subst y
      rfl

lemma tip_root (x : N) : T.tip (T.root x)=T.tip x := (T.tip_eq_of_mem_run (T.mem_run_root x)).symm

end IntegralCharacterVarieties.OccurrenceIncidence.LayeredTrail
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
namespace Kind

/-- One oriented SECONDARY corner of an actual allowed vertex. Removing the
principal parent corner is essential: this is the graph of the lower strips. -/
def SecondaryNode (k : Kind) :=
  {z : (p : k.table.Port) × Option (k.table.Child p) //
    k.table.endpoint z.1≠z.2.isNone ∧ z≠⟨k.output,none⟩}

def inputNode (k : Kind) (c : k.table.Child k.input) : k.SecondaryNode :=
  ⟨⟨k.input,some c⟩,by simp [Kind.input_endpoint],by
    intro h; have hh := congrArg (fun z : (p : k.table.Port) × Option (k.table.Child p) => z.2.isNone) h
    exact Bool.noConfusion hh⟩

def outputNode (k : Kind) (c : k.table.Child k.output) : k.SecondaryNode :=
  ⟨k.table.mate ⟨k.output,some c⟩,by
    have hh := k.table.orientation ⟨k.output,some c⟩
    have hn : k.table.endpoint k.output=(some c).isNone := k.output_endpoint
    exact fun he => (hh.mp he) hn,by
    intro h
    have hh := congrArg k.table.mate h
    rw [k.table.involutive] at hh
    have hi := k.table.involutive ⟨k.input,none⟩
    rw [Kind.principal_corner] at hi
    rw [hi] at hh
    have hx := congrArg (fun z : (p : k.table.Port) × Option (k.table.Child p) => z.2.isNone) hh
    exact Bool.noConfusion hx⟩

lemma inputNode_injective (k : Kind) : Function.Injective k.inputNode := by
  intro c d h
  have hh := congrArg Subtype.val h
  simpa only [inputNode,Sigma.mk.inj_iff,heq_eq_eq,true_and,Option.some.injEq] using hh
lemma outputNode_injective (k : Kind) : Function.Injective k.outputNode := by
  intro c d h
  have hh := congrArg k.table.mate (congrArg Subtype.val h)
  change k.table.mate (k.table.mate ⟨k.output,some c⟩)=k.table.mate (k.table.mate ⟨k.output,some d⟩) at hh
  rw [k.table.involutive,k.table.involutive] at hh
  simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and,Option.some.injEq] using hh

lemma node_not_output (k : Kind) (z : k.SecondaryNode) : z.val.1≠k.output := by
  rcases z with ⟨⟨p,c⟩,hn,hp⟩
  intro h
  change p=k.output at h
  subst p
  cases c with
  | none => exact hp rfl
  | some c => exact hn k.output_endpoint

lemma node_mate_not_input (k : Kind) (z : k.SecondaryNode) : (k.table.mate z.val).1≠k.input := by
  have hpos := (k.table.orientation z.val).mpr z.property.1
  intro h
  have hb : (k.table.mate z.val).2.isNone=true :=
    hpos.symm.trans ((congrArg k.table.endpoint h).trans k.input_endpoint)
  have hnone : (k.table.mate z.val).2=none := Option.isNone_iff_eq_none.mp hb
  have he : k.table.mate z.val=⟨k.input,none⟩ := by
    cases hm : k.table.mate z.val with
    | mk p c =>
      have hc : c=none := Option.isNone_iff_eq_none.mp
        ((congrArg (fun z : (p : k.table.Port) × Option (k.table.Child p) => z.2.isNone) hm).symm.trans hb)
      have hp : p=k.input := (congrArg Sigma.fst hm).symm.trans h
      subst p
      subst c
      rfl
  have he' := congrArg k.table.mate he
  rw [k.table.involutive,k.principal_corner] at he'
  exact z.property.2 he'

end Kind
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)

abbrev StripNode := (v : Fin (B.length+1)) × (B.kind v).SecondaryNode
abbrev StripEdge := (j : Fin B.length) × Fin ((B.kind j.castSucc).arity (B.kind j.castSucc).output)

noncomputable def stripSource (e : B.StripEdge) : B.StripNode :=
  ⟨e.1.castSucc,(B.kind e.1.castSucc).outputNode
    (((B.kind e.1.castSucc).childEnumeration (B.kind e.1.castSucc).output).symm e.2)⟩
noncomputable def stripTarget (e : B.StripEdge) : B.StripNode :=
  ⟨e.1.succ,(B.kind e.1.succ).inputNode
    (((B.kind e.1.succ).childEnumeration (B.kind e.1.succ).input).symm
      (finCongr (B.arity_match e.1) e.2))⟩

lemma stripSource_injective : Function.Injective B.stripSource := by
  rintro ⟨j,i⟩ ⟨k,t⟩ h
  have hjk : j.castSucc=k.castSucc := congrArg Sigma.fst h
  have hjk' := Fin.castSucc_injective _ hjk
  subst k
  have hc := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have he := (B.kind j.castSucc).outputNode_injective hc
  have ht := ((B.kind j.castSucc).childEnumeration (B.kind j.castSucc).output).symm.injective he
  exact congrArg (Sigma.mk j) ht

lemma stripTarget_injective : Function.Injective B.stripTarget := by
  rintro ⟨j,i⟩ ⟨k,t⟩ h
  have hjk : j.succ=k.succ := congrArg Sigma.fst h
  have hjk' := Fin.succ_injective _ hjk
  subst k
  have hc := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have he := (B.kind j.succ).inputNode_injective hc
  have ht := ((B.kind j.succ).childEnumeration (B.kind j.succ).input).symm.injective he
  have hi := (finCongr (B.arity_match j)).injective ht
  exact congrArg (Sigma.mk j) hi

/-- Produced from all and only the actual internally sewn child-port
occurrences. In particular no transverse branch is treated as internal. -/
noncomputable def stripForest : LayeredTrail B.StripNode B.StripEdge where
  bound := B.length
  level := Sigma.fst
  source := ⟨B.stripSource,B.stripSource_injective⟩
  target := ⟨B.stripTarget,B.stripTarget_injective⟩
  increasing e := by change e.1.val<e.1.val+1; omega

def stripColor (x : B.StripNode) : F := (B.decoration x.1).color x.2.val

lemma stripColor_edge (e : B.StripEdge) : B.stripColor (B.stripSource e)=B.stripColor (B.stripTarget e) := by
  change (B.decoration e.1.castSucc).color ((B.kind e.1.castSucc).table.mate
    ⟨(B.kind e.1.castSucc).output,some (((B.kind e.1.castSucc).childEnumeration
      (B.kind e.1.castSucc).output).symm e.2)⟩)=_
  rw [(B.decoration e.1.castSucc).corner]
  exact B.color_match e.1 (some e.2)

lemma stripColor_root (x : B.StripNode) : B.stripColor (B.stripForest.root x)=B.stripColor x := by
  induction h : x.1.val using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : ∃ e,B.stripTarget e=x
    · obtain ⟨e,rfl⟩ := he
      change B.stripColor (B.stripForest.root (B.stripForest.target e))=_
      rw [B.stripForest.root_of_edge]
      exact (ih e.1.val (by change e.1.val+1=n at h; omega) _ rfl).trans (B.stripColor_edge e)
    · rw [B.stripForest.root_of_source x he]

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind
open scoped Classical
variable (k : Kind)
lemma node_at_input (z : k.SecondaryNode) (h : z.val.1=k.input) :
    ∃ c,z=k.inputNode c := by
  rcases z with ⟨⟨p,c⟩,hn,hp⟩
  change p=k.input at h
  subst p
  cases c with
  | none => exact (hn k.input_endpoint).elim
  | some c => exact ⟨c,rfl⟩

lemma node_at_output (z : k.SecondaryNode) (h : (k.table.mate z.val).1=k.output) :
    ∃ c,z=k.outputNode c := by
  have hpos := (k.table.orientation z.val).mpr z.property.1
  cases hm : k.table.mate z.val with
  | mk p c =>
    have hp : p=k.output := (congrArg Sigma.fst hm).symm.trans h
    subst p
    have hb : c.isNone=false := by
      exact ((congrArg (fun a : (p : k.table.Port) × Option (k.table.Child p) => a.2.isNone) hm).symm.trans
        (hpos.symm.trans ((congrArg k.table.endpoint h).trans k.output_endpoint)))
    cases c with
    | none => exact Bool.noConfusion hb
    | some c =>
      refine ⟨c,Subtype.ext ?_⟩
      exact (k.table.involutive z.val).symm.trans (congrArg k.table.mate hm)
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
lemma input_predecessor (j : Fin B.length) (c : (B.kind j.succ).table.Child (B.kind j.succ).input) :
    ∃ e,B.stripTarget e=⟨j.succ,(B.kind j.succ).inputNode c⟩ := by
  refine ⟨⟨j,(finCongr (B.arity_match j)).symm (((B.kind j.succ).childEnumeration (B.kind j.succ).input) c)⟩,?_⟩
  simp only [stripTarget,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

lemma output_successor (j : Fin B.length) (c : (B.kind j.castSucc).table.Child (B.kind j.castSucc).output) :
    ∃ e,B.stripSource e=⟨j.castSucc,(B.kind j.castSucc).outputNode c⟩ := by
  refine ⟨⟨j,((B.kind j.castSucc).childEnumeration (B.kind j.castSucc).output) c⟩,?_⟩
  simp only [stripSource,Equiv.symm_apply_apply]

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
noncomputable def inputStrip (c : (B.kind 0).table.Child (B.kind 0).input) : B.StripNode :=
  ⟨0,(B.kind 0).inputNode c⟩
noncomputable def outputStrip (c : (B.kind (Fin.last B.length)).table.Child (B.kind (Fin.last B.length)).output) : B.StripNode :=
  ⟨Fin.last B.length,(B.kind (Fin.last B.length)).outputNode c⟩
lemma inputStrip_external (c) : ¬∃ e,B.stripTarget e=B.inputStrip c := by
  rintro ⟨e,he⟩
  have h := congrArg (fun x : B.StripNode => x.1.val) he
  change e.1.val+1=0 at h
  omega
lemma outputStrip_external (c) : ¬∃ e,B.stripSource e=B.outputStrip c := by
  rintro ⟨e,he⟩
  have h := congrArg (fun x : B.StripNode => x.1.val) he
  change e.1.val=B.length at h
  exact (Nat.ne_of_lt e.1.isLt) h
lemma inputStrip_color (c) : B.stripColor (B.inputStrip c)∈a := by
  apply Eq.mp (congrArg (fun l => B.stripColor (B.inputStrip c)∈l) B.input_children)
  change (B.decoration 0).color ⟨(B.kind 0).input,some c⟩ ∈ _
  rw [←(B.decoration 0).portColor_child]
  exact List.mem_ofFn.mpr ⟨((B.kind 0).childEnumeration (B.kind 0).input) c,rfl⟩
lemma outputStrip_color (c) : B.stripColor (B.outputStrip c)∈b := by
  apply Eq.mp (congrArg (fun l => B.stripColor (B.outputStrip c)∈l) B.output_children)
  change (B.decoration (Fin.last B.length)).color ((B.kind (Fin.last B.length)).table.mate
    ⟨(B.kind (Fin.last B.length)).output,some c⟩) ∈ _
  rw [(B.decoration (Fin.last B.length)).corner,←(B.decoration (Fin.last B.length)).portColor_child]
  exact List.mem_ofFn.mpr ⟨((B.kind (Fin.last B.length)).childEnumeration (B.kind (Fin.last B.length)).output) c,rfl⟩

/-- Run colors rather than rank sums rule out a strip joining the two short
ends. This is false after forgetting occurrence labels, so proved first on the
named band, before attachment to possibly repeated old facets. -/
lemma no_short_to_short (h : List.Disjoint a b) (c) (d) :
    B.stripForest.root (B.outputStrip d)≠B.inputStrip c := by
  intro he
  have hc := B.stripColor_root (B.outputStrip d)
  rw [he] at hc
  exact List.disjoint_left.mp h (B.inputStrip_color c) (hc ▸ B.outputStrip_color d)
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand

namespace IntegralCharacterVarieties.TwoFlagBand.RankShape
open scoped Classical
open OccurrenceIncidence.VertexTable
variable {n m r : ℕ} (d : RankShape n m r)
lemma atomic_short_disjoint : List.Disjoint
    ((List.ofFn (Secondary.row : Fin n → Secondary n m)).map some)
    ((List.ofFn (Secondary.col : Fin m → Secondary n m)).map some) := by
  simp only [List.disjoint_left,List.mem_map,List.mem_ofFn]
  rintro x ⟨y,⟨i,rfl⟩,rfl⟩ ⟨z,⟨j,rfl⟩,he⟩
  cases he
end IntegralCharacterVarieties.TwoFlagBand.RankShape

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_DoubledStrips
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Boundary circuits and germ exhaustion of doubled secondary strips.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace PortWiring
variable {V : Type} {k : V → Kind} (W : PortWiring k)
lemma endOf_positive (p : PortAt k true) : W.endOf p.val=(p,true) :=
  W.endOf_portAt (p,true)
lemma endOf_negative (p : PortAt k false) : W.endOf p.val=(W.wire.symm p,false) := by
  have h := W.endOf_portAt (W.wire.symm p,false)
  change W.endOf (W.wire (W.wire.symm p)).val=_ at h
  rw [Equiv.apply_symm_apply] at h
  exact h
lemma sideOf_wired (p : PortAt k true) (q : PortAt k false) (hw : W.wire p=q)
    (c : Option ((k p.val.1).table.Child p.val.2))
    (d : Option ((k q.val.1).table.Child q.val.2))
    (hc : c.map (fun i => ((k p.val.1).childEnumeration p.val.2 i).val)=
      d.map (fun i => ((k q.val.1).childEnumeration q.val.2 i).val)) :
    W.sideOf ⟨p.val.1,p.val.2,c⟩=W.sideOf ⟨q.val.1,q.val.2,d⟩ := by
  apply W.sideOf_eq _ _ _ hc
  change (W.endOf p.val).1=(W.endOf q.val).1
  rw [W.endOf_positive,W.endOf_negative,←hw,Equiv.symm_apply_apply]

end PortWiring
namespace PortPatch
variable {V I A B : Type} {k : V → Kind} (P : PortPatch k I A B) (a₀ : A) (b₀ : B)
lemma double_wire_original (i : I) :
    (P.doubledWiring a₀ b₀).wire
      (sumPortAt k (mirrorKind k) true (.inl (P.plus (.inl i))))=
      sumPortAt k (mirrorKind k) false (.inl (P.minus (.inl i))) :=
  (P.double a₀ b₀).complete_internal (Equiv.refl Bool) _ (.inl (.inl i))
lemma double_wire_mirror (i : I) :
    (P.doubledWiring a₀ b₀).wire
      (sumPortAt k (mirrorKind k) true (.inr (mirrorPortAt k false (P.minus (.inl i)))))=
      sumPortAt k (mirrorKind k) false (.inr (mirrorPortAt k true (P.plus (.inl i)))) :=
  (P.double a₀ b₀).complete_internal (Equiv.refl Bool) _ (.inl (.inr i))
lemma double_wire_exposed_plus (a : A) :
    (P.doubledWiring a₀ b₀).wire
      (sumPortAt k (mirrorKind k) true (.inl (P.plus (.inr a))))=
      sumPortAt k (mirrorKind k) false (.inr (mirrorPortAt k true (P.plus (.inr a)))) := by
  by_cases h : a=a₀
  · subst a
    exact (P.double a₀ b₀).complete_external (Equiv.refl Bool) _ false
  · exact (P.double a₀ b₀).complete_internal (Equiv.refl Bool) _ (.inr (.inl ⟨a,h⟩))
lemma double_wire_exposed_minus (b : B) :
    (P.doubledWiring a₀ b₀).wire
      (sumPortAt k (mirrorKind k) true (.inr (mirrorPortAt k false (P.minus (.inr b)))))=
      sumPortAt k (mirrorKind k) false (.inl (P.minus (.inr b))) := by
  by_cases h : b=b₀
  · subst b
    exact (P.double a₀ b₀).complete_external (Equiv.refl Bool) _ true
  · exact (P.double a₀ b₀).complete_internal (Equiv.refl Bool) _ (.inr (.inr ⟨b,h⟩))
end PortPatch
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
lemma Kind.mirror_isNone (k : Kind) (z : (p : k.table.Port) × Option (k.table.Child p)) :
    (k.mirrorEnd z).2.isNone=z.2.isNone := by
  rcases z with ⟨p,c⟩
  cases c <;> rfl
lemma Kind.mirror_negative (k : Kind) (z : (p : k.table.Port) × Option (k.table.Child p))
    (h : k.table.endpoint z.1≠z.2.isNone) :
    k.mirror.table.endpoint (k.mirrorEnd z).1=(k.mirrorEnd z).2.isNone := by
  change k.mirror.table.endpoint (k.mirrorPort z.1)=_
  rw [Kind.mirror_endpoint,Kind.mirror_isNone]
  cases he : k.table.endpoint z.1 <;> cases hn : z.2.isNone <;> simp_all
namespace RealizedBand
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
abbrev DoubleEnd := LocalEnd (Fin (B.length+1) ⊕ Fin (B.length+1)) (sumKind B.kind (mirrorKind B.kind))
def origEnd (x : LocalEnd (Fin (B.length+1)) B.kind) : B.DoubleEnd := ⟨.inl x.1,x.2⟩
def mirrorEnd (x : LocalEnd (Fin (B.length+1)) B.kind) : B.DoubleEnd :=
  ⟨.inr x.1,(B.kind x.1).mirrorEnd x.2⟩
noncomputable def origStripSide (x : B.StripNode) :=
  B.doubleWiring.sideOf (B.origEnd ⟨x.1,(B.kind x.1).table.mate x.2.val⟩)
noncomputable def mirrorStripSide (x : B.StripNode) :=
  B.doubleWiring.sideOf (B.mirrorEnd ⟨x.1,x.2.val⟩)
lemma origStrip_next (x : B.StripNode) :
    B.doubleAssembly.vertexAssembly.corners.boundaryNext (B.origStripSide x)=
      B.doubleWiring.sideOf (B.origEnd ⟨x.1,x.2.val⟩) := by
  change (B.doubleWiring.assemble _ _).vertexAssembly.corners.boundaryNext _=_
  rw [origStripSide,B.doubleWiring.boundaryNext_local _ _
    (B.origEnd ⟨x.1,(B.kind x.1).table.mate x.2.val⟩)
    (by exact (B.kind x.1).table.orientation x.2.val |>.mpr x.2.property.1)]
  change B.doubleWiring.sideOf ⟨.inl x.1,(B.kind x.1).table.mate ((B.kind x.1).table.mate x.2.val)⟩=_
  rw [(B.kind x.1).table.involutive]
  rfl
lemma mirrorStrip_next (x : B.StripNode) :
    B.doubleAssembly.vertexAssembly.corners.boundaryNext (B.mirrorStripSide x)=
      B.doubleWiring.sideOf (B.mirrorEnd ⟨x.1,(B.kind x.1).table.mate x.2.val⟩) := by
  change (B.doubleWiring.assemble _ _).vertexAssembly.corners.boundaryNext _=_
  rw [mirrorStripSide,B.doubleWiring.boundaryNext_local _ _ (B.mirrorEnd ⟨x.1,x.2.val⟩)
    (by exact (B.kind x.1).mirror_negative x.2.val x.2.property.1)]
  change B.doubleWiring.sideOf ⟨.inr x.1,(B.kind x.1).mirror.table.mate ((B.kind x.1).mirrorEnd x.2.val)⟩=_
  rw [←(B.kind x.1).mirror_mate]
  rfl

lemma origStrip_edge (e : B.StripEdge) :
    B.doubleAssembly.vertexAssembly.corners.boundaryNext (B.origStripSide (B.stripTarget e))=
      B.origStripSide (B.stripSource e) := by
  rw [B.origStrip_next]
  change B.doubleWiring.sideOf ⟨.inl e.1.succ,_,some _⟩=
    B.doubleWiring.sideOf ⟨.inl e.1.castSucc,(B.kind e.1.castSucc).table.mate ((B.kind e.1.castSucc).table.mate ⟨_,some _⟩)⟩
  rw [(B.kind e.1.castSucc).table.involutive]
  apply B.doubleWiring.sideOf_wired
    (sumPortAt B.kind (mirrorKind B.kind) true (.inl (VariableGallery.input B.kind e.1.succ)))
    (sumPortAt B.kind (mirrorKind B.kind) false (.inl (VariableGallery.output B.kind e.1.castSucc)))
    (B.patch.double_wire_original B.shortFirst B.shortLast e.1)
  change some ((((B.kind e.1.succ).childEnumeration (B.kind e.1.succ).input)
      (((B.kind e.1.succ).childEnumeration (B.kind e.1.succ).input).symm
        (finCongr (B.arity_match e.1) e.2))).val)=
    some ((((B.kind e.1.castSucc).childEnumeration (B.kind e.1.castSucc).output)
      (((B.kind e.1.castSucc).childEnumeration (B.kind e.1.castSucc).output).symm e.2)).val)
  simp only [Equiv.apply_symm_apply]
  rfl

lemma mirrorStrip_edge (e : B.StripEdge) :
    B.doubleAssembly.vertexAssembly.corners.boundaryNext (B.mirrorStripSide (B.stripSource e))=
      B.mirrorStripSide (B.stripTarget e) := by
  rw [B.mirrorStrip_next]
  change B.doubleWiring.sideOf (B.mirrorEnd ⟨e.1.castSucc,(B.kind e.1.castSucc).table.mate
    ((B.kind e.1.castSucc).table.mate ⟨_,some _⟩)⟩)=_
  rw [(B.kind e.1.castSucc).table.involutive]
  apply B.doubleWiring.sideOf_wired
    (sumPortAt B.kind (mirrorKind B.kind) true (.inr (mirrorPortAt B.kind false (VariableGallery.output B.kind e.1.castSucc))))
    (sumPortAt B.kind (mirrorKind B.kind) false (.inr (mirrorPortAt B.kind true (VariableGallery.input B.kind e.1.succ))))
    (B.patch.double_wire_mirror B.shortFirst B.shortLast e.1)
  dsimp only [sumPortAt,mirrorPortAt,VariableGallery.input,VariableGallery.output,sumKind,mirrorKind]
  change some (((B.kind e.1.castSucc).mirror.childEnumeration _ ((B.kind e.1.castSucc).mirrorChild _ _)).val)=
    some (((B.kind e.1.succ).mirror.childEnumeration _ ((B.kind e.1.succ).mirrorChild _ _)).val)
  rw [Kind.mirror_childEnumeration,Kind.mirror_childEnumeration]
  simp only [Equiv.apply_symm_apply]
  rfl
end RealizedBand
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
lemma root_plus_port (x : B.StripNode) (he : ¬∃ e,B.stripTarget e=x) :
    ¬ ∃ j : Fin B.length,(⟨x.1,x.2.val.1⟩ : LocalPort _ B.kind)=(VariableGallery.internalPlus B.kind j).val := by
  rcases x with ⟨v,z⟩
  rintro ⟨j,h⟩
  have hv : v=j.succ := congrArg Sigma.fst h
  subst v
  have hp : z.val.1=(B.kind j.succ).input := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  obtain ⟨c,rfl⟩ := (B.kind j.succ).node_at_input z hp
  exact he (B.input_predecessor j c)
lemma root_minus_port (x : B.StripNode) :
    ¬ ∃ j : Fin B.length,(⟨x.1,x.2.val.1⟩ : LocalPort _ B.kind)=(VariableGallery.internalMinus B.kind j).val := by
  rcases x with ⟨v,z⟩
  rintro ⟨j,h⟩
  have hv : v=j.castSucc := congrArg Sigma.fst h
  subst v
  have hp : z.val.1=(B.kind j.castSucc).output := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (B.kind j.castSucc).node_not_output z hp
lemma tip_plus_port (x : B.StripNode) :
    ¬ ∃ j : Fin B.length,(⟨x.1,((B.kind x.1).table.mate x.2.val).1⟩ : LocalPort _ B.kind)=
      (VariableGallery.internalPlus B.kind j).val := by
  rcases x with ⟨v,z⟩
  rintro ⟨j,h⟩
  have hv : v=j.succ := congrArg Sigma.fst h
  subst v
  have hp : ((B.kind j.succ).table.mate z.val).1=(B.kind j.succ).input := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (B.kind j.succ).node_mate_not_input z hp
lemma tip_minus_port (x : B.StripNode) (he : ¬∃ e,B.stripSource e=x) :
    ¬ ∃ j : Fin B.length,(⟨x.1,((B.kind x.1).table.mate x.2.val).1⟩ : LocalPort _ B.kind)=
      (VariableGallery.internalMinus B.kind j).val := by
  rcases x with ⟨v,z⟩
  rintro ⟨j,h⟩
  have hv : v=j.castSucc := congrArg Sigma.fst h
  subst v
  have hp : ((B.kind j.castSucc).table.mate z.val).1=(B.kind j.castSucc).output := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  obtain ⟨c,rfl⟩ := (B.kind j.castSucc).node_at_output z hp
  exact he (B.output_successor j c)
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
lemma double_exposed_side (x : LocalEnd (Fin (B.length+1)) B.kind)
    (hp : ¬∃ j : Fin B.length,(⟨x.1,x.2.1⟩ : LocalPort _ B.kind)=(VariableGallery.internalPlus B.kind j).val)
    (hm : ¬∃ j : Fin B.length,(⟨x.1,x.2.1⟩ : LocalPort _ B.kind)=(VariableGallery.internalMinus B.kind j).val) :
    B.doubleWiring.sideOf (B.origEnd x)=B.doubleWiring.sideOf (B.mirrorEnd x) := by
  cases hh : (B.kind x.1).table.endpoint x.2.1 with
  | true =>
    let q : PortAt B.kind true := ⟨⟨x.1,x.2.1⟩,hh⟩
    have hq : q∉Set.range (VariableGallery.internalPlus B.kind) := by
      rintro ⟨j,hj⟩
      exact hp ⟨j,(congrArg Subtype.val hj).symm⟩
    have hw := B.patch.double_wire_exposed_plus B.shortFirst B.shortLast ⟨q,hq⟩
    apply B.doubleWiring.sideOf_wired
      (sumPortAt B.kind (mirrorKind B.kind) true (.inl q))
      (sumPortAt B.kind (mirrorKind B.kind) false (.inr (mirrorPortAt B.kind true q))) hw
    change x.2.2.map (fun i => ((B.kind x.1).childEnumeration x.2.1 i).val)=
      (x.2.2.map ((B.kind x.1).mirrorChild x.2.1)).map
        (fun i => ((B.kind x.1).mirror.childEnumeration ((B.kind x.1).mirrorPort x.2.1) i).val)
    cases x.2.2 with
    | none => rfl
    | some c => simp only [Option.map_some,Kind.mirror_childEnumeration]; rfl
  | false =>
    let q : PortAt B.kind false := ⟨⟨x.1,x.2.1⟩,hh⟩
    have hq : q∉Set.range (VariableGallery.internalMinus B.kind) := by
      rintro ⟨j,hj⟩
      exact hm ⟨j,(congrArg Subtype.val hj).symm⟩
    have hw := B.patch.double_wire_exposed_minus B.shortFirst B.shortLast ⟨q,hq⟩
    symm
    apply B.doubleWiring.sideOf_wired
      (sumPortAt B.kind (mirrorKind B.kind) true (.inr (mirrorPortAt B.kind false q)))
      (sumPortAt B.kind (mirrorKind B.kind) false (.inl q)) hw
    change (x.2.2.map ((B.kind x.1).mirrorChild x.2.1)).map
        (fun i => ((B.kind x.1).mirror.childEnumeration ((B.kind x.1).mirrorPort x.2.1) i).val)=
      x.2.2.map (fun i => ((B.kind x.1).childEnumeration x.2.1 i).val)
    cases x.2.2 with
    | none => rfl
    | some c => simp only [Option.map_some,Kind.mirror_childEnumeration]; rfl
lemma origStrip_root (x : B.StripNode) (he : ¬∃ e,B.stripTarget e=x) :
    B.doubleAssembly.vertexAssembly.corners.boundaryNext (B.origStripSide x)=B.mirrorStripSide x := by
  rw [B.origStrip_next]
  exact B.double_exposed_side ⟨x.1,x.2.val⟩ (B.root_plus_port x he) (B.root_minus_port x)
lemma mirrorStrip_tip (x : B.StripNode) (he : ¬∃ e,B.stripSource e=x) :
    B.doubleAssembly.vertexAssembly.corners.boundaryNext (B.mirrorStripSide x)=B.origStripSide x := by
  rw [B.mirrorStrip_next]
  exact (B.double_exposed_side ⟨x.1,(B.kind x.1).table.mate x.2.val⟩
    (B.tip_plus_port x) (B.tip_minus_port x he)).symm
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
lemma origStrip_sameRoot (x : B.StripNode) :
    B.doubleAssembly.vertexAssembly.corners.boundaryNext.SameCycle
      (B.origStripSide x) (B.origStripSide (B.stripForest.root x)) := by
  induction h : x.1.val using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : ∃ e,B.stripTarget e=x
    · obtain ⟨e,rfl⟩ := he
      change B.doubleAssembly.vertexAssembly.corners.boundaryNext.SameCycle (B.origStripSide (B.stripForest.target e)) (B.origStripSide (B.stripForest.root (B.stripForest.target e)))
      rw [B.stripForest.root_of_edge]
      have hh := ih e.1.val (by change e.1.val+1=n at h; omega) (B.stripSource e) rfl
      exact ((B.origStrip_edge e).sameCycle _).of_apply_left.trans hh
    · rw [B.stripForest.root_of_source x he]
lemma mirrorStrip_sameRoot (x : B.StripNode) :
    B.doubleAssembly.vertexAssembly.corners.boundaryNext.SameCycle
      (B.mirrorStripSide x) (B.mirrorStripSide (B.stripForest.root x)) := by
  induction h : x.1.val using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : ∃ e,B.stripTarget e=x
    · obtain ⟨e,rfl⟩ := he
      change B.doubleAssembly.vertexAssembly.corners.boundaryNext.SameCycle (B.mirrorStripSide (B.stripForest.target e)) (B.mirrorStripSide (B.stripForest.root (B.stripForest.target e)))
      rw [B.stripForest.root_of_edge]
      have hh := ih e.1.val (by change e.1.val+1=n at h; omega) (B.stripSource e) rfl
      exact ((B.mirrorStrip_edge e).sameCycle _).of_apply_left.symm.trans hh
    · rw [B.stripForest.root_of_source x he]

def stripCycle (r : B.StripNode) : Set (Side B.doubleWiring.Seam B.doubleWiring.seamArity) :=
  {s | ∃ x,B.stripForest.root x=r ∧ (s=B.origStripSide x ∨ s=B.mirrorStripSide x)}

lemma stripCycle_next (r : B.StripNode) : Set.MapsTo
    B.doubleAssembly.vertexAssembly.corners.boundaryNext (B.stripCycle r) (B.stripCycle r) := by
  rintro s ⟨x,hx,rfl|rfl⟩
  · by_cases he : ∃ e,B.stripTarget e=x
    · obtain ⟨e,rfl⟩ := he
      have hr : B.stripForest.root (B.stripSource e)=r := (B.stripForest.root_of_edge e).symm.trans hx
      exact ⟨B.stripSource e,hr,Or.inl (B.origStrip_edge e)⟩
    · exact ⟨x,hx,Or.inr (B.origStrip_root x he)⟩
  · by_cases he : ∃ e,B.stripSource e=x
    · obtain ⟨e,rfl⟩ := he
      have hr : B.stripForest.root (B.stripTarget e)=r := (B.stripForest.root_of_edge e).trans hx
      exact ⟨B.stripTarget e,hr,Or.inr (B.mirrorStrip_edge e)⟩
    · exact ⟨x,hx,Or.inl (B.mirrorStrip_tip x he)⟩

lemma stripCycle_surj (r : B.StripNode) : Set.SurjOn
    B.doubleAssembly.vertexAssembly.corners.boundaryNext (B.stripCycle r) (B.stripCycle r) := by
  rintro s ⟨x,hx,rfl|rfl⟩
  · by_cases he : ∃ e,B.stripSource e=x
    · obtain ⟨e,rfl⟩ := he
      have hr : B.stripForest.root (B.stripTarget e)=r := (B.stripForest.root_of_edge e).trans hx
      exact ⟨B.origStripSide (B.stripTarget e),⟨B.stripTarget e,hr,Or.inl rfl⟩,B.origStrip_edge e⟩
    · exact ⟨B.mirrorStripSide x,⟨x,hx,Or.inr rfl⟩,B.mirrorStrip_tip x he⟩
  · by_cases he : ∃ e,B.stripTarget e=x
    · obtain ⟨e,rfl⟩ := he
      have hr : B.stripForest.root (B.stripSource e)=r := (B.stripForest.root_of_edge e).symm.trans hx
      exact ⟨B.mirrorStripSide (B.stripSource e),⟨B.stripSource e,hr,Or.inr rfl⟩,B.mirrorStrip_edge e⟩
    · exact ⟨B.origStripSide x,⟨x,hx,Or.inl rfl⟩,B.origStrip_root x he⟩

lemma stripCycle_sameRoot {r : B.StripNode} {s : Side B.doubleWiring.Seam B.doubleWiring.seamArity}
    (hs : s∈B.stripCycle r) : B.doubleAssembly.vertexAssembly.corners.boundaryNext.SameCycle s (B.origStripSide r) := by
  obtain ⟨x,hx,rfl|rfl⟩ := hs
  · simpa only [hx] using B.origStrip_sameRoot x
  · have h1 := B.mirrorStrip_sameRoot x
    have he : ¬∃ e,B.stripTarget e=r := hx ▸ B.stripForest.root_external x
    rw [hx] at h1
    exact h1.trans (((B.origStrip_root r he).sameCycle _).of_apply_left.symm)

/-- Each actual secondary run doubles to EXACTLY one boundary circuit. The
successors are those of the literal whole-port double, including every
transverse split/merge seam; there is no postulated replacement permutation. -/
theorem stripCycle_isCycle (r : B.StripNode) :
    B.doubleAssembly.vertexAssembly.corners.boundaryNext.IsCycleOn (B.stripCycle r) := by
  refine ⟨⟨B.stripCycle_next r,?_,B.stripCycle_surj r⟩,?_⟩
  · exact B.doubleAssembly.vertexAssembly.corners.boundaryNext.injective.injOn
  · intro x hx y hy
    exact (B.stripCycle_sameRoot hx).trans (B.stripCycle_sameRoot hy).symm
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace PortWiring
variable {V : Type} {kind : V → Kind} (W : PortWiring kind)
lemma sideOf_isNone (x : LocalEnd V kind) : (W.sideOf x).2.isNone=x.2.2.isNone := by
  rcases x with ⟨v,p,c⟩
  cases c <;> rfl

/-- Every actual side has one and only one positively oriented local germ,
not merely one endpoint at a positive port. -/
lemma oriented_side_injective (x y : LocalEnd V kind)
    (hx : (kind x.1).table.endpoint x.2.1=x.2.2.isNone)
    (hy : (kind y.1).table.endpoint y.2.1=y.2.2.isNone)
    (h : W.sideOf x=W.sideOf y) : x=y := by
  apply (W.assemble (fun _ => ()) (fun _ => rfl)).realize.injective
  rw [W.realize_assemble,W.realize_assemble]
  apply Prod.ext h
  rw [hx,hy,←W.sideOf_isNone x,←W.sideOf_isNone y,h]

lemma oriented_side_exists (a : Side W.Seam W.seamArity) :
    ∃ x : LocalEnd V kind,(kind x.1).table.endpoint x.2.1=x.2.2.isNone ∧ W.sideOf x=a := by
  let A := W.assemble (fun _ => ()) (fun _ => rfl)
  let x : LocalEnd V kind := A.realize.symm (finish a)
  have h := W.realize_assemble (fun _ => ()) (fun _ => rfl) x
  have hx : A.realize x=finish a := A.realize.apply_symm_apply _
  change A.realize x=_ at h
  have he := hx.symm.trans h
  have hs : W.sideOf x=a := (congrArg Prod.fst he).symm
  refine ⟨x,?_,hs⟩
  have hb : (kind x.1).table.endpoint x.2.1=a.2.isNone := (congrArg Prod.snd he).symm
  rw [hb,←hs,W.sideOf_isNone]
end PortWiring
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
lemma origStripSide_injective : Function.Injective B.origStripSide := by
  rintro ⟨v,x⟩ ⟨w,y⟩ h
  have hh := B.doubleWiring.oriented_side_injective
    (B.origEnd ⟨v,(B.kind v).table.mate x.val⟩)
    (B.origEnd ⟨w,(B.kind w).table.mate y.val⟩)
    ((B.kind v).table.orientation x.val |>.mpr x.property.1)
    ((B.kind w).table.orientation y.val |>.mpr y.property.1) h
  have hv : v=w := Sum.inl.inj (congrArg Sigma.fst hh)
  subst w
  have hc := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  have hx : x.val=y.val := (B.kind v).table.involutive.injective hc
  exact congrArg (Sigma.mk v) (Subtype.ext hx)
lemma mirrorStripSide_injective : Function.Injective B.mirrorStripSide := by
  rintro ⟨v,x⟩ ⟨w,y⟩ h
  have hh := B.doubleWiring.oriented_side_injective
    (B.mirrorEnd ⟨v,x.val⟩) (B.mirrorEnd ⟨w,y.val⟩)
    ((B.kind v).mirror_negative x.val x.property.1)
    ((B.kind w).mirror_negative y.val y.property.1) h
  have hv : v=w := Sum.inr.inj (congrArg Sigma.fst hh)
  subst w
  have hc := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  have hx : x.val=y.val := (B.kind v).mirrorEnd.injective hc
  exact congrArg (Sigma.mk v) (Subtype.ext hx)
lemma origStrip_ne_mirror (x y : B.StripNode) : B.origStripSide x≠B.mirrorStripSide y := by
  intro h
  have hh := B.doubleWiring.oriented_side_injective
    (B.origEnd ⟨x.1,(B.kind x.1).table.mate x.2.val⟩) (B.mirrorEnd ⟨y.1,y.2.val⟩)
    ((B.kind x.1).table.orientation x.2.val |>.mpr x.2.property.1)
    ((B.kind y.1).mirror_negative y.2.val y.2.property.1) h
  have hv : (Sum.inl x.1 : Fin (B.length+1) ⊕ Fin (B.length+1))=Sum.inr y.1 :=
    congrArg (fun z : B.DoubleEnd => z.1) hh
  cases hv

/-- Even when old facet labels repeat, distinct strip roots give disjoint
actual boundary circuits. They may therefore be assigned distinct fresh disk
facets rather than silently joining unrelated components. -/
lemma stripCycle_disjoint {r t : B.StripNode} (h : r≠t) : Disjoint (B.stripCycle r) (B.stripCycle t) := by
  apply Set.disjoint_left.mpr
  rintro s ⟨x,hx,hsx⟩ ⟨y,hy,hsy⟩
  rcases hsx with rfl|rfl <;> rcases hsy with hs|hs
  · have he := B.origStripSide_injective hs
    exact h (hx.symm.trans ((congrArg B.stripForest.root he).trans hy))
  · exact B.origStrip_ne_mirror x y hs
  · exact B.origStrip_ne_mirror y x hs.symm
  · have he := B.mirrorStripSide_injective hs
    exact h (hx.symm.trans ((congrArg B.stripForest.root he).trans hy))
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
noncomputable def origPrincipal (v : Fin (B.length+1)) :=
  B.doubleWiring.sideOf (B.origEnd ⟨v,(B.kind v).input,none⟩)
noncomputable def mirrorPrincipal (v : Fin (B.length+1)) :=
  B.doubleWiring.sideOf (B.mirrorEnd ⟨v,(B.kind v).output,none⟩)
lemma positive_classification (v : Fin (B.length+1))
    (z : (p : (B.kind v).table.Port) × Option ((B.kind v).table.Child p))
    (h : (B.kind v).table.endpoint z.1=z.2.isNone) :
    z=⟨(B.kind v).input,none⟩ ∨ ∃ x : (B.kind v).SecondaryNode,
      z=(B.kind v).table.mate x.val := by
  by_cases hz : z=⟨(B.kind v).input,none⟩
  · exact Or.inl hz
  · right
    have hn : (B.kind v).table.endpoint ((B.kind v).table.mate z).1≠
        ((B.kind v).table.mate z).2.isNone := by
      intro he
      exact (B.kind v).table.orientation z |>.mp he <| h
    have hp : (B.kind v).table.mate z≠⟨(B.kind v).output,none⟩ := by
      intro hh
      have hc := congrArg (B.kind v).table.mate hh
      rw [(B.kind v).table.involutive] at hc
      have hi := (B.kind v).table.involutive ⟨(B.kind v).input,none⟩
      rw [Kind.principal_corner] at hi
      exact hz (hc.trans hi)
    exact ⟨⟨(B.kind v).table.mate z,hn,hp⟩,((B.kind v).table.involutive z).symm⟩

/-- Exhaustion of every literal side of the doubled cut band. All facets of
lower rank arise from the enumerated secondary strips; transverse seams do not
leave hidden boundary germs. -/
theorem double_side_exhaustive (s : Side B.doubleWiring.Seam B.doubleWiring.seamArity) :
    (∃ v,s=B.origPrincipal v) ∨ (∃ v,s=B.mirrorPrincipal v) ∨
    ∃ x : B.StripNode,s=B.origStripSide x ∨ s=B.mirrorStripSide x := by
  obtain ⟨⟨v,z⟩,he,rfl⟩ := B.doubleWiring.oriented_side_exists s
  rcases v with v|v
  · obtain hz|⟨x,hx⟩ := B.positive_classification v z he
    · left; exact ⟨v,congrArg (fun z => B.doubleWiring.sideOf (B.origEnd ⟨v,z⟩)) hz⟩
    · right; right; exact ⟨⟨v,x⟩,Or.inl (congrArg (fun z => B.doubleWiring.sideOf (B.origEnd ⟨v,z⟩)) hx)⟩
  · let y := (B.kind v).mirrorEnd.symm z
    have hy : (B.kind v).mirrorEnd y=z := (B.kind v).mirrorEnd.apply_symm_apply z
    have hn : (B.kind v).table.endpoint y.1≠y.2.isNone := by
      have hi := (B.kind v).mirror_isNone y
      have hh := (B.kind v).mirror_endpoint y.1
      change (B.kind v).mirror.table.endpoint ((B.kind v).mirrorEnd y).1=!(B.kind v).table.endpoint y.1 at hh
      rw [hy] at hh hi
      change (B.kind v).mirror.table.endpoint z.1=z.2.isNone at he
      intro H
      have hnot : (!(B.kind v).table.endpoint y.1)=(B.kind v).table.endpoint y.1 := hh.symm.trans (he.trans (hi.trans H.symm))
      exact (Bool.not_eq_self _).mp hnot
    by_cases hp : y=⟨(B.kind v).output,none⟩
    · right; left; refine ⟨v,?_⟩
      exact congrArg (fun z => B.doubleWiring.sideOf (⟨.inr v,z⟩ : B.DoubleEnd))
        (hy.symm.trans (congrArg (B.kind v).mirrorEnd hp))
    · right; right; refine ⟨⟨v,⟨y,hn,hp⟩⟩,Or.inr ?_⟩
      exact congrArg (fun z => B.doubleWiring.sideOf (⟨.inr v,z⟩ : B.DoubleEnd)) hy.symm
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_PortSurgery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Whole-port rewiring and its induced boundary permutation.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
open VertexTable
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity)

/-- The old assembly's actual whole-port wiring, not an abstract end matching. -/
def toWiring : PortWiring A.kind where
  wire := (A.portAt true).symm.trans (A.portAt false)
  arity p := by
    obtain ⟨s,rfl⟩ := (A.portAt true).surjective p
    change (A.kind ((A.portAt false) ((A.portAt true).symm (A.portAt true s))).val.1).arity
      ((A.portAt false) ((A.portAt true).symm (A.portAt true s))).val.2=_
    simp only [Equiv.symm_apply_apply,A.portAt_arity]

lemma toWiring_endOf (p : LocalPort V A.kind) :
    (A.toWiring.endOf p).1=A.portAt true (A.attach p).1 := by
  cases he : (A.kind p.1).table.endpoint p.2 with
  | false =>
    have h := A.toWiring.endOf_negative ⟨p,he⟩
    rw [h]
    change (A.portAt true) ((A.portAt false).symm ⟨p,he⟩)=_
    rfl
  | true =>
    have h := A.toWiring.endOf_positive ⟨p,he⟩
    rw [h]
    exact (A.portAt true).apply_symm_apply ⟨p,he⟩ |>.symm

noncomputable def wiringSides : Side S arity ≃ Side A.toWiring.Seam A.toWiring.seamArity :=
  Equiv.sigmaCongr (A.portAt true) (fun s => Equiv.optionCongr (finCongr (A.portAt_arity s true).symm))

lemma wiringSides_number (a : Side S arity) :
    sideNumber (A.wiringSides a)=(A.portAt true a.1,a.2.map Fin.val) := by
  rcases a with ⟨s,c⟩
  cases c <;> rfl

lemma realize_number (x : LocalEnd V A.kind) :
    sideNumber (A.realize x).1=((A.attach ⟨x.1,x.2.1⟩).1,
      x.2.2.map (fun j => ((A.kind x.1).childEnumeration x.2.1 j).val)) := by
  rw [A.realize_apply]
  unfold sideNumber childEquiv
  cases x.2.2 <;> rfl

lemma toWiring_sideOf (x : LocalEnd V A.kind) :
    A.toWiring.sideOf x=A.wiringSides (A.realize x).1 := by
  apply sideNumber_injective
  refine (A.toWiring.sideOf_number x).trans ?_
  rw [A.toWiring_endOf,A.wiringSides_number]
  exact congrArg (fun z : S × Option ℕ => (A.portAt true z.1,z.2)) (A.realize_number x).symm

lemma boundaryNext_local (x : LocalEnd V A.kind)
    (hx : (A.kind x.1).table.endpoint x.2.1=x.2.2.isNone) :
    A.vertexAssembly.corners.boundaryNext (A.realize x).1=(A.realize (localMate x)).1 := by
  have he : A.realize x=finish (A.realize x).1 := by
    apply Prod.ext
    · rfl
    exact (A.realize_endpoint x).trans (hx.trans (A.realize_parent x).symm)
  change (A.realize (localMate (A.realize.symm (finish (A.realize x).1)))).1=_
  rw [←he,Equiv.symm_apply_apply]

lemma toWiring_boundary (a : Side S arity) :
    (A.toWiring.assemble (fun _ => ()) (fun _=>rfl)).vertexAssembly.corners.boundaryNext
      (A.wiringSides a)=A.wiringSides (A.vertexAssembly.corners.boundaryNext a) := by
  obtain ⟨x,hx,hxs⟩ := A.toWiring.oriented_side_exists (A.wiringSides a)
  have ha : (A.realize x).1=a := A.wiringSides.injective ((A.toWiring_sideOf x).symm.trans hxs)
  rw [←ha,←A.toWiring_sideOf x,A.toWiring.boundaryNext_local _ _ x hx,
    A.boundaryNext_local x hx,A.toWiring_sideOf]

end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace PortWiring
variable {V U : Type} {k : V → Kind} {l : U → Kind}
    (W : PortWiring k) (Z : PortWiring l)

/-- Disjoint whole-port union, before the three-port inverse-band surgery. -/
def sum : PortWiring (sumKind k l) where
  wire := (sumPortAt k l true).symm |>.trans (Equiv.sumCongr W.wire Z.wire) |>.trans (sumPortAt k l false)
  arity p := by
    obtain ⟨p,rfl⟩ := (sumPortAt k l true).surjective p
    have he : (((sumPortAt k l true).symm.trans (Equiv.sumCongr W.wire Z.wire)).trans
        (sumPortAt k l false)) (sumPortAt k l true p)=
        sumPortAt k l false ((Equiv.sumCongr W.wire Z.wire) p) := by simp
    refine (congrArg (fun p : PortAt (sumKind k l) false =>
      (sumKind k l p.val.1).arity p.val.2) he).trans ?_
    rcases p with p|p
    · exact W.arity p
    · exact Z.arity p

@[simp] lemma sum_wire_left (p : PortAt k true) :
    (W.sum Z).wire (sumPortAt k l true (.inl p))=sumPortAt k l false (.inl (W.wire p)) := by
  change (sumPortAt k l false) ((Equiv.sumCongr W.wire Z.wire) ((sumPortAt k l true).symm ((sumPortAt k l true) (.inl p))))=_
  rw [Equiv.symm_apply_apply]
  rfl
@[simp] lemma sum_wire_right (p : PortAt l true) :
    (W.sum Z).wire (sumPortAt k l true (.inr p))=sumPortAt k l false (.inr (Z.wire p)) := by
  change (sumPortAt k l false) ((Equiv.sumCongr W.wire Z.wire) ((sumPortAt k l true).symm ((sumPortAt k l true) (.inr p))))=_
  rw [Equiv.symm_apply_apply]
  rfl

/-- This equivalence retains each individual ordered child occurrence. -/
def sumSides : Side W.Seam W.seamArity ⊕ Side Z.Seam Z.seamArity ≃
    Side (W.sum Z).Seam (W.sum Z).seamArity where
  toFun s := match s with
    | .inl ⟨⟨⟨v,p⟩,hp⟩,c⟩ => ⟨⟨⟨.inl v,p⟩,hp⟩,c⟩
    | .inr ⟨⟨⟨u,p⟩,hp⟩,c⟩ => ⟨⟨⟨.inr u,p⟩,hp⟩,c⟩
  invFun s := match s with
    | ⟨⟨⟨.inl v,p⟩,hp⟩,c⟩ => .inl ⟨⟨⟨v,p⟩,hp⟩,c⟩
    | ⟨⟨⟨.inr u,p⟩,hp⟩,c⟩ => .inr ⟨⟨⟨u,p⟩,hp⟩,c⟩
  left_inv s := by rcases s with ⟨⟨⟨v,p⟩,hp⟩,c⟩|⟨⟨⟨u,p⟩,hp⟩,c⟩ <;> rfl
  right_inv s := by rcases s with ⟨⟨⟨v|u,p⟩,hp⟩,c⟩ <;> rfl

def leftEnd (x : LocalEnd V k) : LocalEnd (V ⊕ U) (sumKind k l) := ⟨.inl x.1,x.2⟩
def rightEnd (x : LocalEnd U l) : LocalEnd (V ⊕ U) (sumKind k l) := ⟨.inr x.1,x.2⟩

lemma sum_endOf_left (p : LocalPort V k) :
    ((W.sum Z).endOf ⟨.inl p.1,p.2⟩).1=sumPortAt k l true (.inl (W.endOf p).1) := by
  by_cases hp : (k p.1).table.endpoint p.2=true
  · have ha := (W.sum Z).endOf_positive (sumPortAt k l true (.inl ⟨p,hp⟩))
    have hb := W.endOf_positive ⟨p,hp⟩
    change (W.sum Z).endOf ⟨.inl p.1,p.2⟩=_ at ha
    rw [ha,hb]
  · have hn := Bool.eq_false_iff.mpr hp
    have ha := (W.sum Z).endOf_negative (sumPortAt k l false (.inl ⟨p,hn⟩))
    have hb := W.endOf_negative ⟨p,hn⟩
    change (W.sum Z).endOf ⟨.inl p.1,p.2⟩=_ at ha
    rw [ha,hb]
    apply (W.sum Z).wire.injective
    rw [Equiv.apply_symm_apply,W.sum_wire_left,Equiv.apply_symm_apply]

lemma sum_endOf_right (p : LocalPort U l) :
    ((W.sum Z).endOf ⟨.inr p.1,p.2⟩).1=sumPortAt k l true (.inr (Z.endOf p).1) := by
  by_cases hp : (l p.1).table.endpoint p.2=true
  · have ha := (W.sum Z).endOf_positive (sumPortAt k l true (.inr ⟨p,hp⟩))
    have hb := Z.endOf_positive ⟨p,hp⟩
    change (W.sum Z).endOf ⟨.inr p.1,p.2⟩=_ at ha
    rw [ha,hb]
  · have hn := Bool.eq_false_iff.mpr hp
    have ha := (W.sum Z).endOf_negative (sumPortAt k l false (.inr ⟨p,hn⟩))
    have hb := Z.endOf_negative ⟨p,hn⟩
    change (W.sum Z).endOf ⟨.inr p.1,p.2⟩=_ at ha
    rw [ha,hb]
    apply (W.sum Z).wire.injective
    rw [Equiv.apply_symm_apply,W.sum_wire_right,Equiv.apply_symm_apply]

lemma sumSides_number_left (s : Side W.Seam W.seamArity) :
    sideNumber (W.sumSides Z (.inl s))=(sumPortAt k l true (.inl s.1),s.2.map Fin.val) := by
  rcases s with ⟨⟨⟨v,p⟩,hp⟩,c⟩
  cases c <;> rfl
lemma sumSides_number_right (s : Side Z.Seam Z.seamArity) :
    sideNumber (W.sumSides Z (.inr s))=(sumPortAt k l true (.inr s.1),s.2.map Fin.val) := by
  rcases s with ⟨⟨⟨v,p⟩,hp⟩,c⟩
  cases c <;> rfl

lemma sum_sideOf_left (x : LocalEnd V k) :
    (W.sum Z).sideOf (leftEnd (l:=l) x)=W.sumSides Z (.inl (W.sideOf x)) := by
  apply sideNumber_injective
  refine ((W.sum Z).sideOf_number _).trans ?_
  change (((W.sum Z).endOf ⟨.inl x.1,x.2.1⟩).1,
    x.2.2.map (fun j => ((k x.1).childEnumeration x.2.1 j).val))=_
  rw [W.sum_endOf_left Z ⟨x.1,x.2.1⟩,W.sumSides_number_left]
  exact congrArg (fun z : W.Seam × Option ℕ => (sumPortAt k l true (.inl z.1),z.2)) (W.sideOf_number x).symm

lemma sum_sideOf_right (x : LocalEnd U l) :
    (W.sum Z).sideOf (rightEnd (k:=k) x)=W.sumSides Z (.inr (Z.sideOf x)) := by
  apply sideNumber_injective
  refine ((W.sum Z).sideOf_number _).trans ?_
  change (((W.sum Z).endOf ⟨.inr x.1,x.2.1⟩).1,
    x.2.2.map (fun j => ((l x.1).childEnumeration x.2.1 j).val))=_
  rw [W.sum_endOf_right Z ⟨x.1,x.2.1⟩,W.sumSides_number_right]
  exact congrArg (fun z : Z.Seam × Option ℕ => (sumPortAt k l true (.inr z.1),z.2)) (Z.sideOf_number x).symm

lemma sum_boundary_left (a : Side W.Seam W.seamArity) :
    ((W.sum Z).assemble (fun _ => ()) (fun _=>rfl)).vertexAssembly.corners.boundaryNext
      (W.sumSides Z (.inl a)) =
    W.sumSides Z (.inl ((W.assemble (fun _ => ()) (fun _=>rfl)).vertexAssembly.corners.boundaryNext a)) := by
  obtain ⟨x,hx,rfl⟩ := W.oriented_side_exists a
  rw [←W.sum_sideOf_left Z x,(W.sum Z).boundaryNext_local _ _ (leftEnd (l:=l) x) hx,
    W.boundaryNext_local _ _ x hx]
  exact W.sum_sideOf_left Z (localMate x)

lemma sum_boundary_right (a : Side Z.Seam Z.seamArity) :
    ((W.sum Z).assemble (fun _ => ()) (fun _=>rfl)).vertexAssembly.corners.boundaryNext
      (W.sumSides Z (.inr a)) =
    W.sumSides Z (.inr ((Z.assemble (fun _ => ()) (fun _=>rfl)).vertexAssembly.corners.boundaryNext a)) := by
  obtain ⟨x,hx,rfl⟩ := Z.oriented_side_exists a
  rw [←W.sum_sideOf_right Z x,(W.sum Z).boundaryNext_local _ _ (rightEnd (k:=k) x) hx,
    Z.boundaryNext_local _ _ x hx]
  exact W.sum_sideOf_right Z (localMate x)

end PortWiring
end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace PortWiring
variable {V : Type} {kind : V → Kind} (W : PortWiring kind)

/-- Rewire WHOLE ports of the same ordered arity, never individual children. -/
def rewire (C : Equiv.Perm W.Seam) (hC : ∀ s,W.seamArity (C s)=W.seamArity s) : PortWiring kind where
  wire := C.trans W.wire
  arity s := (W.arity (C s)).trans (hC s)

lemma inverse_arity (C : Equiv.Perm W.Seam) (hC : ∀ s,W.seamArity (C s)=W.seamArity s) :
    ∀ s,W.seamArity (C.symm s)=W.seamArity s := by
  intro s
  have h := hC (C.symm s)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

def mapSides (C : Equiv.Perm W.Seam) (hC : ∀ s,W.seamArity (C s)=W.seamArity s) :
    Equiv.Perm (Side W.Seam W.seamArity) :=
  Equiv.sigmaCongr C (fun s => Equiv.optionCongr (finCongr (hC s).symm))

lemma mapSides_number (C : Equiv.Perm W.Seam) (hC) (a : Side W.Seam W.seamArity) :
    sideNumber (W.mapSides C hC a)=(C a.1,a.2.map Fin.val) := by
  rcases a with ⟨s,c⟩
  cases c <;> rfl

/-- Negative endpoints are the only local ends whose side number changes
under the whole-port rewiring. The ordered child NUMBER remains identical. -/
lemma rewire_sideOf (C : Equiv.Perm W.Seam) (hC) (x : LocalEnd V kind) :
    (W.rewire C hC).sideOf x =
      if (kind x.1).table.endpoint x.2.1 then W.sideOf x
      else W.mapSides C.symm (W.inverse_arity C hC) (W.sideOf x) := by
  apply @sideNumber_injective W.Seam W.seamArity
  refine ((W.rewire C hC).sideOf_number x).trans ?_
  cases he : (kind x.1).table.endpoint x.2.1 with
  | false =>
    rw [if_neg (by simp),W.mapSides_number]
    have hf := congrArg Prod.fst (W.sideOf_number x)
    have hc := congrArg Prod.snd (W.sideOf_number x)
    change (W.sideOf x).1=(W.endOf ⟨x.1,x.2.1⟩).1 at hf
    change (W.sideOf x).2.map Fin.val=x.2.2.map (fun j => ((kind x.1).childEnumeration x.2.1 j).val) at hc
    rw [hc,hf]
    apply Prod.ext
    · dsimp only [rewire,PortWiring.endOf]
      rw [dif_neg (by simp only [he,Bool.false_eq_true,not_false_eq_true]),
        dif_neg (by simp only [he,Bool.false_eq_true,not_false_eq_true])]
      rfl
    · rfl
  | true =>
    rw [if_pos (by simp),W.sideOf_number]
    apply Prod.ext
    · dsimp only [rewire,PortWiring.endOf]
      rw [dif_pos he,dif_pos he]
    · rfl

/-- Separate parents from their individual ordered child occurrences. -/
def sideEntries : Side W.Seam W.seamArity ≃ W.Seam ⊕ ((s : W.Seam) × Fin (W.seamArity s)) where
  toFun a := match a with
    | ⟨s,none⟩ => .inl s
    | ⟨s,some i⟩ => .inr ⟨s,i⟩
  invFun a := match a with
    | .inl s => ⟨s,none⟩
    | .inr ⟨s,i⟩ => ⟨s,some i⟩
  left_inv a := by rcases a with ⟨s,c⟩; cases c <;> rfl
  right_inv a := by rcases a with s|⟨s,i⟩ <;> rfl

def entryAction (C D : Equiv.Perm W.Seam) (hD : ∀ s,W.seamArity (D s)=W.seamArity s) :
    Equiv.Perm (Side W.Seam W.seamArity) :=
  W.sideEntries.trans ((Equiv.sumCongr C (Equiv.sigmaCongr D
    (fun s => finCongr (hD s).symm))).trans W.sideEntries.symm)

def positiveRelabel (C : Equiv.Perm W.Seam) (hC : ∀ s,W.seamArity (C s)=W.seamArity s) :=
  W.entryAction (Equiv.refl _) C.symm (W.inverse_arity C hC)
def cutAction (C : Equiv.Perm W.Seam) (hC : ∀ s,W.seamArity (C s)=W.seamArity s) :=
  W.entryAction C.symm C hC

lemma positiveRelabel_sideOf (C : Equiv.Perm W.Seam) (hC) (x : LocalEnd V kind)
    (hx : (kind x.1).table.endpoint x.2.1=x.2.2.isNone) :
    (W.rewire C hC).sideOf x=W.positiveRelabel C hC (W.sideOf x) := by
  rw [W.rewire_sideOf,hx,←W.sideOf_isNone x]
  generalize W.sideOf x=a
  rcases a with ⟨s,c⟩
  cases c <;> rfl

lemma negativeRelabel_sideOf (C : Equiv.Perm W.Seam) (hC) (x : LocalEnd V kind)
    (hx : (kind x.1).table.endpoint x.2.1≠x.2.2.isNone) :
    (W.rewire C hC).sideOf x=
      W.positiveRelabel C hC (W.cutAction C hC (W.sideOf x)) := by
  have he : (kind x.1).table.endpoint x.2.1= !x.2.2.isNone := Bool.eq_not_iff.mpr hx
  rw [W.rewire_sideOf,he,←W.sideOf_isNone x]
  generalize W.sideOf x=a
  rcases a with ⟨s,c⟩
  cases c with
  | none => rfl
  | some i =>
    apply sideNumber_injective
    change (s,some i.val)=(C.symm (C s),some _)
    rw [Equiv.symm_apply_apply]
    rfl

/-- The literal boundary permutation after rewiring: inverse action on parent
occurrences, forward action on EACH ordered child occurrence. This identity is
independent of colors, ranks, or any supposed ribbon template. -/
theorem rewire_boundary (C : Equiv.Perm W.Seam) (hC) (a : Side W.Seam W.seamArity) :
    ((W.rewire C hC).assemble (fun _ => ()) (fun _ => rfl)).vertexAssembly.corners.boundaryNext
      (W.positiveRelabel C hC a) =
    W.positiveRelabel C hC (W.cutAction C hC
      ((W.assemble (fun _ => ()) (fun _ => rfl)).vertexAssembly.corners.boundaryNext a)) := by
  obtain ⟨x,hx,rfl⟩ := W.oriented_side_exists a
  rw [←W.positiveRelabel_sideOf C hC x hx,
    (W.rewire C hC).boundaryNext_local _ _ x hx,W.boundaryNext_local _ _ x hx]
  apply W.negativeRelabel_sideOf
  intro hm
  exact (kind x.1).table.orientation x.2 |>.mp hm <| hx
end PortWiring
end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
lemma PortWiring.ext_wire {V : Type} {k : V → Kind} (W Z : PortWiring k)
    (h : W.wire=Z.wire) : W=Z := by
  cases W
  cases Z
  cases h
  rfl
variable {F S V U I : Type} {arity : S → ℕ}
    (A : PortAssembly F S V arity) {kind : U → Kind}
    (P : PortPatch kind I Bool Bool) (d : (u : U) → Decoration (kind u) F)
    (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q)

include hp hm in
lemma graft_close_arity (b : Bool) :
    (kind (P.minus (.inr b)).val.1).arity (P.minus (.inr b)).val.2=
      (kind (P.plus (.inr b)).val.1).arity (P.plus (.inr b)).val.2 :=
  Decoration.arity_of_signature _ _ ((hm b).trans (hp b).symm)

noncomputable def graftBase : PortWiring (sumKind A.kind kind) :=
  A.toWiring.sum (P.complete (Equiv.refl Bool) (graft_close_arity A P d q hp hm))

lemma graftBase_wire (z : S ⊕ (I ⊕ Bool)) :
    (graftBase A P d q hp hm).wire (graftPlus A P z)=graftMinus A P z := by
  rcases z with s|(i|b)
  · change (A.toWiring.sum _).wire (sumPortAt A.kind kind true (.inl (A.portAt true s)))=_
    rw [PortWiring.sum_wire_left]
    change sumPortAt A.kind kind false (.inl (A.portAt false ((A.portAt true).symm (A.portAt true s))))=_
    rw [Equiv.symm_apply_apply]
    rfl
  · change (A.toWiring.sum _).wire (sumPortAt A.kind kind true (.inr (P.plus (.inl i))))=_
    erw [PortWiring.sum_wire_right,P.complete_internal]
    rfl
  · change (A.toWiring.sum _).wire (sumPortAt A.kind kind true (.inr (P.plus (.inr b))))=_
    erw [PortWiring.sum_wire_right,P.complete_external]
    rfl

noncomputable def graftPerm : Equiv.Perm (PortAt (sumKind A.kind kind) true) :=
  (graftPlus A P).symm.trans ((graftCycle q).trans (graftPlus A P))

@[simp] lemma graftPerm_apply (z : S ⊕ (I ⊕ Bool)) :
    graftPerm A P q (graftPlus A P z)=graftPlus A P (graftCycle q z) := by
  simp [graftPerm]

lemma graftPerm_wire (p : PortAt (sumKind A.kind kind) true) :
    (graftBase A P d q hp hm).wire (graftPerm A P q p)=
      (graftWiring A P d q hi hp hm).wire p := by
  obtain ⟨z,rfl⟩ := (graftPlus A P).surjective p
  rw [graftPerm_apply,graftBase_wire]
  change _=graftMinus A P (graftCycle q ((graftPlus A P).symm (graftPlus A P z)))
  rw [Equiv.symm_apply_apply]

include hi in
lemma graftPerm_arity (p : PortAt (sumKind A.kind kind) true) :
    (graftBase A P d q hp hm).seamArity (graftPerm A P q p)=
      (graftBase A P d q hp hm).seamArity p := by
  have h := (graftBase A P d q hp hm).arity (graftPerm A P q p)
  rw [graftPerm_wire A P d q hi hp hm] at h
  exact h.symm.trans ((graftWiring A P d q hi hp hm).arity p)

/-- The actual inverse-band assembly, not a guessed cyclic template, is the
three-port surgery of the disjoint old assembly and its closed doubled band. -/
theorem graftWiring_eq_rewire :
    graftWiring A P d q hi hp hm=
      (graftBase A P d q hp hm).rewire (graftPerm A P q)
        (graftPerm_arity A P d q hi hp hm) := by
  have hw : (graftWiring A P d q hi hp hm).wire=
      ((graftBase A P d q hp hm).rewire (graftPerm A P q)
        (graftPerm_arity A P d q hi hp hm)).wire := by
    apply Equiv.ext
    intro p
    exact (graftPerm_wire A P d q hi hp hm p).symm
  exact PortWiring.ext_wire _ _ hw

end IntegralCharacterVarieties.OccurrenceIncidence
namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
open Equiv Equiv.Perm
variable {α : Type} (N : Equiv.Perm α) (s t : Finset α) (x y : α)
    (hs : N.IsCycleOn (s : Set α)) (ht : N.IsCycleOn (t : Set α))
    (hx : x∈s) (hy : y∈t) (hdis : Disjoint s t)

include hs hx hy hdis in
lemma splice_pow_lt (n : ℕ) (hn : n < s.card) :
    ((Equiv.swap x y*N)^n) x=(N^n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply,mul_apply,ih (by omega)]
    have hn0 : 0<n+1 := by omega
    have hne : (N^(n+1)) x≠x := by
      intro he
      have hd := (hs.pow_apply_eq hx).mp he
      have hp := Finset.card_pos.mpr ⟨x,hx⟩
      exact (Nat.le_of_dvd hn0 hd).not_gt hn
    have hm : (N^(n+1)) x∈s := hs.1.mapsTo.iterate (n+1) hx
    have hny : (N^(n+1)) x≠y := by
      intro he
      exact Finset.disjoint_left.mp hdis (he ▸ hm) hy
    simpa only [pow_succ',mul_apply] using Equiv.swap_apply_of_ne_of_ne hne hny

include hs hx hy hdis in
lemma splice_pow_card : ((Equiv.swap x y*N)^s.card) x=y := by
  have hp : 0 < s.card := Finset.card_pos.mpr ⟨x,hx⟩
  have hc : s.card=(s.card-1)+1 := by omega
  rw [hc,pow_succ',mul_apply,splice_pow_lt N s t x y hs hx hy hdis _ (by omega)]
  have he : N ((N^(s.card-1)) x)=x := by
    rw [←mul_apply,←pow_succ',←hc]
    exact hs.pow_card_apply hx
  rw [mul_apply,he,Equiv.swap_apply_left]

include hs ht hx hy hdis in
/-- Splicing two distinct actual boundary circuits at designated entries
joins them to ONE circuit and retains every side, including singleton loops. -/
theorem splice_isCycle : (Equiv.swap x y*N).IsCycleOn ((s∪t : Finset α) : Set α) := by
  have hxy : (Equiv.swap x y*N).SameCycle x y :=
    ⟨(s.card : ℤ),by simpa using splice_pow_card N s t x y hs hx hy hdis⟩
  have hxs : ∀ z∈s,(Equiv.swap x y*N).SameCycle x z := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := hs.exists_pow_eq hx hz
    exact ⟨(n : ℤ),by simpa using splice_pow_lt N s t x y hs hx hy hdis n hn⟩
  have hyt : ∀ z∈t,(Equiv.swap x y*N).SameCycle y z := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := ht.exists_pow_eq hy hz
    refine ⟨(n : ℤ),?_⟩
    simpa only [zpow_natCast,Equiv.swap_comm y x] using
      splice_pow_lt N t s y x ht hy hx hdis.symm n hn
  refine ⟨?_,?_⟩
  · have hN : Set.BijOn N ((s∪t : Finset α) : Set α) ((s∪t : Finset α) : Set α) := by
      simpa only [Finset.coe_union] using hs.1.union ht.1 N.injective.injOn
    exact (Equiv.bijOn_swap (by simp [hx]) (by simp [hy])).comp hN
  · intro a ha b hb
    have ha' : (Equiv.swap x y*N).SameCycle x a := by
      rcases Finset.mem_union.mp ha with h|h
      · exact hxs a h
      · exact hxy.trans (hyt a h)
    have hb' : (Equiv.swap x y*N).SameCycle x b := by
      rcases Finset.mem_union.mp hb with h|h
      · exact hxs b h
      · exact hxy.trans (hyt b h)
    exact ha'.symm.trans hb'

end IntegralCharacterVarieties.BoundarySurgery

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)

abbrev StripRoot := {x : B.StripNode // ¬∃ e,B.stripTarget e=x}
abbrev ShortChild := (B.kind 0).table.Child (B.kind 0).input ⊕
  (B.kind (Fin.last B.length)).table.Child (B.kind (Fin.last B.length)).output

lemma inputStrip_injective : Function.Injective B.inputStrip := by
  intro c d h
  exact (B.kind 0).inputNode_injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
lemma outputStrip_injective : Function.Injective B.outputStrip := by
  intro c d h
  exact (B.kind (Fin.last B.length)).outputNode_injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

lemma outputRoot_injective : Function.Injective (fun c => B.stripForest.root (B.outputStrip c)) := by
  intro c d h
  apply B.outputStrip_injective
  have ht := congrArg B.stripForest.tip h
  rw [B.stripForest.tip_root,B.stripForest.tip_root,
    B.stripForest.tip_of_sink _ (B.outputStrip_external c),
    B.stripForest.tip_of_sink _ (B.outputStrip_external d)] at ht
  exact ht

noncomputable def shortRoot : B.ShortChild → B.StripRoot
  | .inl c => ⟨B.inputStrip c,B.inputStrip_external c⟩
  | .inr c => ⟨B.stripForest.root (B.outputStrip c),B.stripForest.root_external _⟩

/-- Distinct incidence occurrences contact distinct doubled strips. In
particular a row and a column may carry the same old facet but they CANNOT be
identified before the actual gluing. -/
lemma shortRoot_injective (h : List.Disjoint a b) : Function.Injective B.shortRoot := by
  intro x y he
  have hv := congrArg Subtype.val he
  cases x with
  | inl c =>
    cases y with
    | inl d => exact congrArg Sum.inl (B.inputStrip_injective hv)
    | inr d => exact False.elim (B.no_short_to_short h c d hv.symm)
  | inr c =>
    cases y with
    | inl d => exact False.elim (B.no_short_to_short h d c hv)
    | inr d => exact congrArg Sum.inr (B.outputRoot_injective hv)

/-- These, and not cell-rank values, label the newly created disk facets. -/
abbrev FreshStrip := {r : B.StripRoot // r∉Set.range B.shortRoot}

noncomputable def stripDecomposition (h : List.Disjoint a b) :
    B.ShortChild ⊕ B.FreshStrip ≃ B.StripRoot :=
  (Equiv.sumCongr (Equiv.ofInjective B.shortRoot (B.shortRoot_injective h))
    (Equiv.refl B.FreshStrip)).trans (Equiv.sumCompl (fun r => r∈Set.range B.shortRoot))

lemma stripCycle_mem_orig (x : B.StripNode) :
    B.origStripSide x∈B.stripCycle (B.stripForest.root x) := ⟨x,rfl,Or.inl rfl⟩
lemma stripCycle_mem_mirror (x : B.StripNode) :
    B.mirrorStripSide x∈B.stripCycle (B.stripForest.root x) := ⟨x,rfl,Or.inr rfl⟩

/-- An actual short-end child occurs on a certified strip circuit, not just
in an endpoint list. -/
lemma inputContact_cycle (c) : B.mirrorStripSide (B.inputStrip c)∈
    B.stripCycle (B.shortRoot (.inl c)).val := by
  exact ⟨B.inputStrip c,B.stripForest.root_of_source _ (B.inputStrip_external c),Or.inr rfl⟩
lemma outputContact_cycle (c) : B.origStripSide (B.outputStrip c)∈
    B.stripCycle (B.shortRoot (.inr c)).val := B.stripCycle_mem_orig _

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_StripFacets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Connected-strip facet labels and the refined atomic graft.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace PortWiring
variable {V F : Type} {kind : V → Kind} (W : PortWiring kind)
noncomputable def boundaryPerm : Equiv.Perm (Side W.Seam W.seamArity) :=
  (W.assemble (fun _ => ()) (fun _ => rfl)).vertexAssembly.corners.boundaryNext
lemma boundaryPerm_local (x : LocalEnd V kind)
    (hx : (kind x.1).table.endpoint x.2.1=x.2.2.isNone) :
    W.boundaryPerm (W.sideOf x)=W.sideOf (localMate x) :=
  W.boundaryNext_local _ _ x hx

lemma cornerColor_of_boundary (f : Side W.Seam W.seamArity → F)
    (h : ∀ a,f (W.boundaryPerm a)=f a) (x : LocalEnd V kind) :
    f (W.sideOf (localMate x))=f (W.sideOf x) := by
  by_cases hx : (kind x.1).table.endpoint x.2.1=x.2.2.isNone
  · rw [←W.boundaryPerm_local x hx,h]
  · have hy := (kind x.1).table.orientation x.2 |>.mpr hx
    have hm := h (W.sideOf (localMate x))
    rw [W.boundaryPerm_local _ hy] at hm
    have hi : localMate (localMate x)=x := by
      rcases x with ⟨v,z⟩
      exact congrArg (Sigma.mk v) ((kind v).table.involutive z)
    rw [hi] at hm
    exact hm.symm

end PortWiring
end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F G : Type} {p : F} {a b : List F} (B : RealizedBand p a b)

/-- Root of the literal doubled strip containing this side, if any. Parent
sides receive none. Selection is unique by strip disjointness. -/
noncomputable def sideStripRoot (s : Side B.doubleWiring.Seam B.doubleWiring.seamArity) :
    Option B.StripRoot :=
  if h : ∃ r : B.StripRoot,s∈B.stripCycle r.val then some h.choose else none

lemma sideStripRoot_eq_some_iff (s) (r : B.StripRoot) :
    B.sideStripRoot s=some r ↔ s∈B.stripCycle r.val := by
  unfold sideStripRoot
  split_ifs with h
  · constructor
    · intro he
      have hr : h.choose=r := Option.some.inj he
      exact hr ▸ h.choose_spec
    · intro hs
      congr 1
      apply Subtype.ext
      by_contra he
      exact Set.disjoint_left.mp (B.stripCycle_disjoint he) h.choose_spec hs
  · simp only [false_iff]
    exact fun hs => h ⟨r,hs⟩

lemma sideStripRoot_of_orig (x : B.StripNode) :
    B.sideStripRoot (B.origStripSide x)=some ⟨B.stripForest.root x,B.stripForest.root_external x⟩ :=
  (B.sideStripRoot_eq_some_iff _ _).mpr (B.stripCycle_mem_orig x)
lemma sideStripRoot_of_mirror (x : B.StripNode) :
    B.sideStripRoot (B.mirrorStripSide x)=some ⟨B.stripForest.root x,B.stripForest.root_external x⟩ :=
  (B.sideStripRoot_eq_some_iff _ _).mpr (B.stripCycle_mem_mirror x)

lemma sideStripRoot_next (s) :
    B.sideStripRoot (B.doubleAssembly.vertexAssembly.corners.boundaryNext s)=B.sideStripRoot s := by
  apply Option.ext
  intro r
  rw [B.sideStripRoot_eq_some_iff,B.sideStripRoot_eq_some_iff]
  constructor
  · intro hs
    obtain ⟨t,ht,he⟩ := B.stripCycle_surj r.val hs
    exact B.doubleAssembly.vertexAssembly.corners.boundaryNext.injective he ▸ ht
  · intro hs
    exact B.stripCycle_next r.val hs

/-- Every contacted strip inherits precisely its old ordered-child facet;
every other strip is a separate new disk, even when ranks/colors coincide. -/
noncomputable def rootFacet (h : List.Disjoint a b) (contact : B.ShortChild → G) :
    B.StripRoot → G ⊕ B.FreshStrip := fun r =>
  match (B.stripDecomposition h).symm r with
  | .inl c => .inl (contact c)
  | .inr r => .inr r

noncomputable def doubleFacet (h : List.Disjoint a b) (parent : G)
    (contact : B.ShortChild → G) (s : Side B.doubleWiring.Seam B.doubleWiring.seamArity) :
    G ⊕ B.FreshStrip :=
  match B.sideStripRoot s with
  | none => .inl parent
  | some r => B.rootFacet h contact r

lemma doubleFacet_next (h : List.Disjoint a b) (parent : G) (contact : B.ShortChild → G) (s) :
    B.doubleFacet h parent contact (B.doubleAssembly.vertexAssembly.corners.boundaryNext s)=
      B.doubleFacet h parent contact s := by
  unfold doubleFacet
  rw [B.sideStripRoot_next]

@[simp] lemma stripDecomposition_inl (h : List.Disjoint a b) (c : B.ShortChild) :
    B.stripDecomposition h (.inl c)=B.shortRoot c := rfl
@[simp] lemma stripDecomposition_inr (h : List.Disjoint a b) (r : B.FreshStrip) :
    B.stripDecomposition h (.inr r)=r.val := rfl

@[simp] lemma rootFacet_contact (h : List.Disjoint a b) (contact : B.ShortChild → G) (c) :
    B.rootFacet h contact (B.shortRoot c)=.inl (contact c) := by
  unfold rootFacet
  rw [←B.stripDecomposition_inl h c,Equiv.symm_apply_apply]
@[simp] lemma rootFacet_fresh (h : List.Disjoint a b) (contact : B.ShortChild → G) (r : B.FreshStrip) :
    B.rootFacet h contact r.val=.inr r := by
  unfold rootFacet
  rw [←B.stripDecomposition_inr h r,Equiv.symm_apply_apply]

lemma doubleFacet_input (h : List.Disjoint a b) (parent : G) (contact : B.ShortChild → G) (c) :
    B.doubleFacet h parent contact (B.mirrorStripSide (B.inputStrip c))=.inl (contact (.inl c)) := by
  unfold doubleFacet
  rw [(B.sideStripRoot_eq_some_iff _ _).mpr (B.inputContact_cycle c)]
  exact B.rootFacet_contact h contact _
lemma doubleFacet_output (h : List.Disjoint a b) (parent : G) (contact : B.ShortChild → G) (c) :
    B.doubleFacet h parent contact (B.origStripSide (B.outputStrip c))=.inl (contact (.inr c)) := by
  unfold doubleFacet
  rw [(B.sideStripRoot_eq_some_iff _ _).mpr (B.outputContact_cycle c)]
  exact B.rootFacet_contact h contact _
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F G : Type} {p : F} {a b : List F} (B : RealizedBand p a b)

lemma origPrincipal_ne_origStrip (v : Fin (B.length+1)) (x : B.StripNode) :
    B.origPrincipal v≠B.origStripSide x := by
  intro he
  have hh := B.doubleWiring.oriented_side_injective
    (B.origEnd ⟨v,(B.kind v).input,none⟩)
    (B.origEnd ⟨x.1,(B.kind x.1).table.mate x.2.val⟩)
    ((B.kind v).input_endpoint)
    ((B.kind x.1).table.orientation x.2.val |>.mpr x.2.property.1) he
  have hv : v=x.1 := Sum.inl.inj (congrArg (fun z : B.DoubleEnd => z.1) hh)
  rcases x with ⟨w,x⟩
  change v=w at hv
  subst w
  have hc := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  have hmm := congrArg (B.kind v).table.mate hc
  rw [(B.kind v).principal_corner,(B.kind v).table.involutive] at hmm
  exact x.property.2 hmm.symm
lemma origPrincipal_ne_mirrorStrip (v : Fin (B.length+1)) (x : B.StripNode) :
    B.origPrincipal v≠B.mirrorStripSide x := by
  intro he
  have hh := B.doubleWiring.oriented_side_injective
    (B.origEnd ⟨v,(B.kind v).input,none⟩) (B.mirrorEnd ⟨x.1,x.2.val⟩)
    ((B.kind v).input_endpoint) ((B.kind x.1).mirror_negative x.2.val x.2.property.1) he
  have hh' : (Sum.inl v : Fin (B.length+1) ⊕ Fin (B.length+1))=Sum.inr x.1 :=
    congrArg (fun z : B.DoubleEnd => z.1) hh
  cases hh'
lemma mirrorPrincipal_ne_origStrip (v : Fin (B.length+1)) (x : B.StripNode) :
    B.mirrorPrincipal v≠B.origStripSide x := by
  intro he
  have hv : (sumKind B.kind (mirrorKind B.kind) (.inr v)).table.endpoint
      ((B.kind v).mirrorEnd ⟨(B.kind v).output,none⟩).1=
      ((B.kind v).mirrorEnd ⟨(B.kind v).output,none⟩).2.isNone := (B.kind v).mirror_negative ⟨(B.kind v).output,none⟩ (by
    change (B.kind v).table.endpoint (B.kind v).output≠true
    rw [Kind.output_endpoint]
    exact Bool.false_ne_true)
  have hh := B.doubleWiring.oriented_side_injective
    (B.mirrorEnd ⟨v,(B.kind v).output,none⟩)
    (B.origEnd ⟨x.1,(B.kind x.1).table.mate x.2.val⟩) hv
    ((B.kind x.1).table.orientation x.2.val |>.mpr x.2.property.1) he
  have hh' : (Sum.inr v : Fin (B.length+1) ⊕ Fin (B.length+1))=Sum.inl x.1 :=
    congrArg (fun z : B.DoubleEnd => z.1) hh
  cases hh'
lemma mirrorPrincipal_ne_mirrorStrip (v : Fin (B.length+1)) (x : B.StripNode) :
    B.mirrorPrincipal v≠B.mirrorStripSide x := by
  intro he
  have hv : (sumKind B.kind (mirrorKind B.kind) (.inr v)).table.endpoint
      ((B.kind v).mirrorEnd ⟨(B.kind v).output,none⟩).1=
      ((B.kind v).mirrorEnd ⟨(B.kind v).output,none⟩).2.isNone := (B.kind v).mirror_negative ⟨(B.kind v).output,none⟩ (by
    change (B.kind v).table.endpoint (B.kind v).output≠true
    rw [Kind.output_endpoint]
    exact Bool.false_ne_true)
  have hh := B.doubleWiring.oriented_side_injective
    (B.mirrorEnd ⟨v,(B.kind v).output,none⟩) (B.mirrorEnd ⟨x.1,x.2.val⟩)
    hv ((B.kind x.1).mirror_negative x.2.val x.2.property.1) he
  have hvw : v=x.1 := Sum.inr.inj (congrArg (fun z : B.DoubleEnd => z.1) hh)
  rcases x with ⟨w,x⟩
  change v=w at hvw
  subst w
  have hc := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact x.property.2 ((B.kind v).mirrorEnd.injective hc).symm

lemma sideStripRoot_origPrincipal (v : Fin (B.length+1)) :
    B.sideStripRoot (B.origPrincipal v)=none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro r hr
  have h := (B.sideStripRoot_eq_some_iff _ r).mp hr
  obtain ⟨x,_,he|he⟩ := h
  · exact B.origPrincipal_ne_origStrip v x he
  · exact B.origPrincipal_ne_mirrorStrip v x he
lemma sideStripRoot_mirrorPrincipal (v : Fin (B.length+1)) :
    B.sideStripRoot (B.mirrorPrincipal v)=none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro r hr
  have h := (B.sideStripRoot_eq_some_iff _ r).mp hr
  obtain ⟨x,_,he|he⟩ := h
  · exact B.mirrorPrincipal_ne_origStrip v x he
  · exact B.mirrorPrincipal_ne_mirrorStrip v x he

lemma doubleFacet_origPrincipal (h : List.Disjoint a b) (parent : G) (contact : B.ShortChild → G) (v) :
    B.doubleFacet h parent contact (B.origPrincipal v)=.inl parent := by
  unfold doubleFacet
  rw [B.sideStripRoot_origPrincipal]
lemma doubleFacet_mirrorPrincipal (h : List.Disjoint a b) (parent : G) (contact : B.ShortChild → G) (v) :
    B.doubleFacet h parent contact (B.mirrorPrincipal v)=.inl parent := by
  unfold doubleFacet
  rw [B.sideStripRoot_mirrorPrincipal]

lemma doubleAssembly_origStrip (x : B.StripNode) :
    B.doubleAssembly.facet (B.origStripSide x)=B.stripColor x := by
  dsimp only [origStripSide]
  rw [doubleAssembly_color]
  change (B.decoration x.1).color ((B.kind x.1).table.mate x.2.val)=_
  exact (B.decoration x.1).corner x.2.val
lemma doubleAssembly_mirrorStrip (x : B.StripNode) :
    B.doubleAssembly.facet (B.mirrorStripSide x)=B.stripColor x := by
  dsimp only [mirrorStripSide]
  rw [doubleAssembly_color]
  change (B.decoration x.1).color
    ((B.kind x.1).mirrorEnd.symm ((B.kind x.1).mirrorEnd x.2.val))=_
  rw [Equiv.symm_apply_apply]
  rfl
lemma input_parent_all (v : Fin (B.length+1)) :
    (B.decoration v).color ⟨(B.kind v).input,none⟩=p := by
  induction v using Fin.induction with
  | zero => exact B.input_parent
  | succ v ih =>
    have h := B.color_match v none
    have hc := (B.decoration v.castSucc).corner ⟨(B.kind v.castSucc).input,none⟩
    rw [Kind.principal_corner] at hc
    exact h.symm.trans (hc.trans ih)
lemma output_parent_all (v : Fin (B.length+1)) :
    (B.decoration v).color ⟨(B.kind v).output,none⟩=p := by
  have hc := (B.decoration v).corner ⟨(B.kind v).input,none⟩
  rw [Kind.principal_corner] at hc
  exact hc.trans (B.input_parent_all v)

lemma doubleAssembly_origPrincipal (v : Fin (B.length+1)) :
    B.doubleAssembly.facet (B.origPrincipal v)=p := by
  dsimp only [origPrincipal]
  rw [doubleAssembly_color]
  exact B.input_parent_all v
lemma doubleAssembly_mirrorPrincipal (v : Fin (B.length+1)) :
    B.doubleAssembly.facet (B.mirrorPrincipal v)=p := by
  dsimp only [mirrorPrincipal]
  rw [doubleAssembly_color]
  change (B.decoration v).color
    ((B.kind v).mirrorEnd.symm ((B.kind v).mirrorEnd ⟨(B.kind v).output,none⟩))=p
  rw [Equiv.symm_apply_apply]
  exact B.output_parent_all v

/-- Rank of a fresh connected strip, not a rank-only grouping of disks. -/
def refinedFacetRank (old : G → ℕ) (raw : F → ℕ) : G ⊕ B.FreshStrip → ℕ
  | .inl g => old g
  | .inr r => raw (B.stripColor r.val.val)

lemma rootFacet_rank (h : List.Disjoint a b) (old : G → ℕ) (raw : F → ℕ)
    (contact : B.ShortChild → G)
    (hc : ∀ c,old (contact c)=raw (B.stripColor (B.shortRoot c).val)) (r : B.StripRoot) :
    B.refinedFacetRank old raw (B.rootFacet h contact r)=raw (B.stripColor r.val) := by
  obtain ⟨c|r,rfl⟩ := (B.stripDecomposition h).surjective r
  · rw [B.stripDecomposition_inl,B.rootFacet_contact]
    exact hc c
  · rw [B.stripDecomposition_inr,B.rootFacet_fresh]
    rfl

lemma doubleFacet_rank (h : List.Disjoint a b) (old : G → ℕ) (raw : F → ℕ)
    (parent : G) (contact : B.ShortChild → G)
    (hp : old parent=raw p)
    (hc : ∀ c,old (contact c)=raw (B.stripColor (B.shortRoot c).val)) (s) :
    B.refinedFacetRank old raw (B.doubleFacet h parent contact s)=raw (B.doubleAssembly.facet s) := by
  obtain ⟨v,rfl⟩|⟨v,rfl⟩|⟨x,rfl|rfl⟩ := B.double_side_exhaustive s
  · rw [B.doubleFacet_origPrincipal,B.doubleAssembly_origPrincipal]
    exact hp
  · rw [B.doubleFacet_mirrorPrincipal,B.doubleAssembly_mirrorPrincipal]
    exact hp
  · unfold doubleFacet
    rw [B.sideStripRoot_of_orig,B.rootFacet_rank h old raw contact hc,B.doubleAssembly_origStrip]
    exact congrArg raw (B.stripColor_root x)
  · unfold doubleFacet
    rw [B.sideStripRoot_of_mirror,B.rootFacet_rank h old raw contact hc,B.doubleAssembly_mirrorStrip]
    exact congrArg raw (B.stripColor_root x)
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F G : Type} {p : F} {a b : List F} (B : RealizedBand p a b)

/-- Replace coarse atom colors by the actual connected strip roots on the SAME
band. Contacted strips inherit old facets; untouched strips are separate disks. -/
noncomputable def refinedDecoration (h : List.Disjoint a b) (parent : G)
    (contact : B.ShortChild → G) (v : Fin (B.length+1)) :
    Decoration (B.kind v) (G ⊕ B.FreshStrip) where
  color z := B.doubleFacet h parent contact (B.doubleWiring.sideOf (B.origEnd ⟨v,z⟩))
  corner z := B.doubleWiring.cornerColor_of_boundary
    (B.doubleFacet h parent contact) (B.doubleFacet_next h parent contact) (B.origEnd ⟨v,z⟩)

lemma refinedDecoration_input_parent (h : List.Disjoint a b) (parent : G)
    (contact : B.ShortChild → G) (v : Fin (B.length+1)) :
    (B.refinedDecoration h parent contact v).portColor (B.kind v).input none=.inl parent :=
  B.doubleFacet_origPrincipal h parent contact v
lemma refinedDecoration_output_parent (h : List.Disjoint a b) (parent : G)
    (contact : B.ShortChild → G) (v : Fin (B.length+1)) :
    (B.refinedDecoration h parent contact v).portColor (B.kind v).output none=.inl parent := by
  have hc := (B.refinedDecoration h parent contact v).corner ⟨(B.kind v).input,none⟩
  rw [Kind.principal_corner] at hc
  exact hc.trans (B.refinedDecoration_input_parent h parent contact v)

lemma refinedDecoration_chain (h : List.Disjoint a b) (parent : G)
    (contact : B.ShortChild → G) :
    VariableGallery.ColorChain B.kind B.arity_match (B.refinedDecoration h parent contact) := by
  intro j c
  apply congrArg (B.doubleFacet h parent contact)
  symm
  apply B.doubleWiring.sideOf_wired
    (sumPortAt B.kind (mirrorKind B.kind) true (.inl (VariableGallery.input B.kind j.succ)))
    (sumPortAt B.kind (mirrorKind B.kind) false (.inl (VariableGallery.output B.kind j.castSucc)))
    (B.patch.double_wire_original B.shortFirst B.shortLast j)
  cases c with
  | none => rfl
  | some i =>
    change some ((((B.kind j.succ).childEnumeration (B.kind j.succ).input)
      (((B.kind j.succ).childEnumeration (B.kind j.succ).input).symm
        (finCongr (B.arity_match j) i))).val)=
      some ((((B.kind j.castSucc).childEnumeration (B.kind j.castSucc).output)
      (((B.kind j.castSucc).childEnumeration (B.kind j.castSucc).output).symm i)).val)
    simp only [Equiv.apply_symm_apply]
    rfl

lemma refinedDecoration_input_child (h : List.Disjoint a b) (parent : G)
    (contact : B.ShortChild → G) (c : (B.kind 0).table.Child (B.kind 0).input) :
    (B.refinedDecoration h parent contact 0).color ⟨(B.kind 0).input,some c⟩=
      .inl (contact (.inl c)) := by
  change B.doubleFacet h parent contact
    (B.doubleWiring.sideOf (B.origEnd ⟨0,(B.kind 0).input,some c⟩))=_
  have he := B.double_exposed_side ⟨(B.inputStrip c).1,(B.inputStrip c).2.val⟩
    (B.root_plus_port _ (B.inputStrip_external c)) (B.root_minus_port _)
  change B.doubleWiring.sideOf (B.origEnd ⟨0,(B.kind 0).input,some c⟩)=_ at he
  rw [he]
  exact B.doubleFacet_input h parent contact c
lemma refinedDecoration_output_child (h : List.Disjoint a b) (parent : G)
    (contact : B.ShortChild → G) (c : (B.kind (Fin.last B.length)).table.Child (B.kind (Fin.last B.length)).output) :
    (B.refinedDecoration h parent contact (Fin.last B.length)).color
      ⟨(B.kind (Fin.last B.length)).output,some c⟩=.inl (contact (.inr c)) := by
  have hh := B.doubleFacet_output h parent contact c
  dsimp only [origStripSide,outputStrip,Kind.outputNode] at hh
  rw [(B.kind (Fin.last B.length)).table.involutive] at hh
  exact hh

noncomputable def refinedInput (contact : B.ShortChild → G) : List (G ⊕ B.FreshStrip) :=
  List.ofFn (fun i : Fin ((B.kind 0).arity (B.kind 0).input) =>
    .inl (contact (.inl (((B.kind 0).childEnumeration (B.kind 0).input).symm i))))
noncomputable def refinedOutput (contact : B.ShortChild → G) : List (G ⊕ B.FreshStrip) :=
  List.ofFn (fun i : Fin ((B.kind (Fin.last B.length)).arity (B.kind (Fin.last B.length)).output) =>
    .inl (contact (.inr (((B.kind (Fin.last B.length)).childEnumeration
      (B.kind (Fin.last B.length)).output).symm i))))

noncomputable def refinedBand (h : List.Disjoint a b) (parent : G) (contact : B.ShortChild → G) :
    RealizedBand (.inl parent : G ⊕ B.FreshStrip) (B.refinedInput contact) (B.refinedOutput contact) where
  length := B.length
  kind := B.kind
  decoration := B.refinedDecoration h parent contact
  arity_match := B.arity_match
  color_match := B.refinedDecoration_chain h parent contact
  input_parent := B.refinedDecoration_input_parent h parent contact 0
  output_parent := B.refinedDecoration_output_parent h parent contact (Fin.last B.length)
  input_children := by
    apply congrArg List.ofFn
    funext i
    exact B.refinedDecoration_input_child h parent contact _
  output_children := by
    apply congrArg List.ofFn
    funext i
    exact B.refinedDecoration_output_child h parent contact _

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F G : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
lemma refinedDecoration_rank (h : List.Disjoint a b) (old : G → ℕ) (raw : F → ℕ)
    (parent : G) (contact : B.ShortChild → G)
    (hp : old parent=raw p)
    (hc : ∀ c,old (contact c)=raw (B.stripColor (B.shortRoot c).val)) (v) (z) :
    B.refinedFacetRank old raw ((B.refinedDecoration h parent contact v).color z)=
      raw ((B.decoration v).color z) := by
  change B.refinedFacetRank old raw (B.doubleFacet h parent contact
    (B.doubleWiring.sideOf (B.origEnd ⟨v,z⟩)))=_
  rw [B.doubleFacet_rank h old raw parent contact hp hc,B.doubleAssembly_color]
  rfl

lemma refinedBand_conservative (h : List.Disjoint a b) (old : G → ℕ) (raw : F → ℕ)
    (parent : G) (contact : B.ShortChild → G)
    (hp : old parent=raw p)
    (hc : ∀ c,old (contact c)=raw (B.stripColor (B.shortRoot c).val))
    (hr : ∀ v,(B.decoration v).Conservative raw) (v : Fin (B.length+1)) :
    ((B.refinedBand h parent contact).decoration v).Conservative (B.refinedFacetRank old raw) := by
  change (B.refinedDecoration h parent contact v).Conservative (B.refinedFacetRank old raw)
  rw [Decoration.conservative_iff]
  intro t
  simp_rw [B.refinedDecoration_rank h old raw parent contact hp hc]
  exact (Decoration.conservative_iff _ _).mp (hr v) t
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand

namespace IntegralCharacterVarieties.TwoFlagBand.RankShape
open scoped Classical
open OccurrenceIncidence OccurrenceIncidence.VertexTable
variable {n m r : ℕ} (d : RankShape n m r)
lemma atomic_input_arity : (d.atomicBand.kind 0).arity (d.atomicBand.kind 0).input=n := by
  have h := congrArg List.length d.atomicBand.input_children
  simpa only [Decoration.children_length,List.length_map,List.length_ofFn] using h
lemma atomic_output_arity : (d.atomicBand.kind (Fin.last d.atomicBand.length)).arity
    (d.atomicBand.kind (Fin.last d.atomicBand.length)).output=m := by
  have h := congrArg List.length d.atomicBand.output_children
  simpa only [Decoration.children_length,List.length_map,List.length_ofFn] using h

noncomputable def inputIndex (c : (d.atomicBand.kind 0).table.Child (d.atomicBand.kind 0).input) : Fin n :=
  finCongr d.atomic_input_arity ((d.atomicBand.kind 0).childEnumeration (d.atomicBand.kind 0).input c)
noncomputable def outputIndex (c : (d.atomicBand.kind (Fin.last d.atomicBand.length)).table.Child
      (d.atomicBand.kind (Fin.last d.atomicBand.length)).output) : Fin m :=
  finCongr d.atomic_output_arity ((d.atomicBand.kind (Fin.last d.atomicBand.length)).childEnumeration
    (d.atomicBand.kind (Fin.last d.atomicBand.length)).output c)

variable {G : Type} (row : Fin n → G) (col : Fin m → G)
noncomputable def stripContact : d.atomicBand.ShortChild → G
  | .inl c => row (d.inputIndex c)
  | .inr c => col (d.outputIndex c)

lemma atomic_refinedInput : d.atomicBand.refinedInput (d.stripContact row col)=(List.ofFn row).map Sum.inl := by
  unfold RealizedBand.refinedInput stripContact inputIndex
  simp only [Equiv.apply_symm_apply,List.map_ofFn]
  rw [List.ofFn_congr d.atomic_input_arity]
  rfl
lemma atomic_refinedOutput : d.atomicBand.refinedOutput (d.stripContact row col)=(List.ofFn col).map Sum.inl := by
  unfold RealizedBand.refinedOutput stripContact outputIndex
  simp only [Equiv.apply_symm_apply,List.map_ofFn]
  rw [List.ofFn_congr d.atomic_output_arity]
  rfl

/-- This named-root recoloring is obtained from the exact common-atom gallery,
not existentially chosen from its rank and endpoint signature. -/
noncomputable def refinedAtomicBand (parent : G) :
    RealizedBand (Sum.inl parent : G ⊕ d.atomicBand.FreshStrip)
      ((List.ofFn row).map Sum.inl) ((List.ofFn col).map Sum.inl) :=
  { d.atomicBand.refinedBand (atomic_short_disjoint (n:=n) (m:=m)) parent (d.stripContact row col) with
    input_children := (d.atomicBand.refinedBand (atomic_short_disjoint (n:=n) (m:=m)) parent
      (d.stripContact row col)).input_children.trans (d.atomic_refinedInput row col)
    output_children := (d.atomicBand.refinedBand (atomic_short_disjoint (n:=n) (m:=m)) parent
      (d.stripContact row col)).output_children.trans (d.atomic_refinedOutput row col) }
end IntegralCharacterVarieties.TwoFlagBand.RankShape

namespace IntegralCharacterVarieties.TwoFlagBand.RankShape
open scoped Classical
open OccurrenceIncidence OccurrenceIncidence.VertexTable
variable {n m r : ℕ} (d : RankShape n m r)

lemma inputIndex_color (c) : d.atomicBand.stripColor (d.atomicBand.inputStrip c)=some (.row (d.inputIndex c)) := by
  have h := d.atomicBand.input_children
  change List.ofFn (fun i => (d.atomicBand.decoration 0).color
    ⟨(d.atomicBand.kind 0).input,some (((d.atomicBand.kind 0).childEnumeration
      (d.atomicBand.kind 0).input).symm i)⟩)=_ at h
  have h' := ((List.ofFn_congr d.atomic_input_arity _).symm).trans (h.trans (List.map_ofFn ..))
  have he := congrFun (List.ofFn_injective h') (d.inputIndex c)
  have hc : Fin.cast d.atomic_input_arity.symm (d.inputIndex c)=
      (d.atomicBand.kind 0).childEnumeration (d.atomicBand.kind 0).input c := Fin.ext rfl
  dsimp only [Function.comp_def] at he
  rw [hc,Equiv.symm_apply_apply] at he
  exact he
lemma outputIndex_color (c) : d.atomicBand.stripColor (d.atomicBand.outputStrip c)=some (.col (d.outputIndex c)) := by
  have h := d.atomicBand.output_children
  change List.ofFn (fun i => (d.atomicBand.decoration (Fin.last d.atomicBand.length)).color
    ⟨(d.atomicBand.kind (Fin.last d.atomicBand.length)).output,
      some (((d.atomicBand.kind (Fin.last d.atomicBand.length)).childEnumeration
        (d.atomicBand.kind (Fin.last d.atomicBand.length)).output).symm i)⟩)=_ at h
  have h' := ((List.ofFn_congr d.atomic_output_arity _).symm).trans (h.trans (List.map_ofFn ..))
  have he := congrFun (List.ofFn_injective h') (d.outputIndex c)
  have hc : Fin.cast d.atomic_output_arity.symm (d.outputIndex c)=
      (d.atomicBand.kind (Fin.last d.atomicBand.length)).childEnumeration
        (d.atomicBand.kind (Fin.last d.atomicBand.length)).output c := Fin.ext rfl
  dsimp only [Function.comp_def] at he
  rw [hc,Equiv.symm_apply_apply] at he
  exact ((d.atomicBand.decoration (Fin.last d.atomicBand.length)).corner _).trans he

variable {G : Type} (rank : G → ℕ) (parent : G) (row : Fin n → G) (col : Fin m → G)
lemma stripContact_rank
    (hr : ∀ i,rank (row i)=d.secondaryRank (.row i))
    (hc : ∀ j,rank (col j)=d.secondaryRank (.col j)) (c) :
    rank (d.stripContact row col c)=
      freshRank r d.secondaryRank (d.atomicBand.stripColor (d.atomicBand.shortRoot c).val) := by
  cases c with
  | inl c =>
    change rank (row (d.inputIndex c))=freshRank r d.secondaryRank
      (d.atomicBand.stripColor (d.atomicBand.inputStrip c))
    rw [d.inputIndex_color]
    exact hr _
  | inr c =>
    change rank (col (d.outputIndex c))=freshRank r d.secondaryRank
      (d.atomicBand.stripColor (d.atomicBand.stripForest.root (d.atomicBand.outputStrip c)))
    rw [d.atomicBand.stripColor_root,d.outputIndex_color]
    exact hc _

lemma refinedAtomicBand_conservative (hp : rank parent=r)
    (hr : ∀ i,rank (row i)=d.secondaryRank (.row i))
    (hc : ∀ j,rank (col j)=d.secondaryRank (.col j)) (v : Fin (d.atomicBand.length+1)) :
    ((d.refinedAtomicBand row col parent).decoration v).Conservative
      (d.atomicBand.refinedFacetRank rank (freshRank r d.secondaryRank)) :=
  d.atomicBand.refinedBand_conservative (atomic_short_disjoint (n:=n) (m:=m)) rank
    (freshRank r d.secondaryRank) parent (d.stripContact row col) hp
    (d.stripContact_rank rank row col hr hc) d.atomicBand_conservative v
end IntegralCharacterVarieties.TwoFlagBand.RankShape

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
open VertexTable TwoFlagBand
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    {r : ℕ} (d : RankShape (arity q) (arity q) r)

abbrev RefinedBandFacet (_A : PortAssembly F S V arity) (q : S) {r : ℕ}
    (d : RankShape (arity q) (arity q) r) := F ⊕ d.atomicBand.FreshStrip

noncomputable def refinedBandForSeam :
    RealizedBand (.inl (A.facet ⟨q,none⟩) : A.RefinedBandFacet q d)
      ((A.mapFacet (Sum.inl : F → A.RefinedBandFacet q d)).seamChildren q)
      ((A.mapFacet (Sum.inl : F → A.RefinedBandFacet q d)).seamChildren q) :=
  let B := d.refinedAtomicBand (fun i => A.facet ⟨q,some i⟩) (fun i => A.facet ⟨q,some i⟩)
    (A.facet ⟨q,none⟩)
  { B with
    input_children := B.input_children.trans (List.map_ofFn ..)
    output_children := B.output_children.trans (List.map_ofFn ..) }

/-- Complete occurrence assembly, with every untouched component of the literal
band double a DISTINCT fresh strip disk. No new incidence is guessed. -/
noncomputable def refinedAtomicGraft :=
  (A.mapFacet (Sum.inl : F → A.RefinedBandFacet q d)).graftBand q (A.refinedBandForSeam q d)
end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
open VertexTable TwoFlagBand
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
variable {r : ℕ} (d : RankShape (arity q) (arity q) r) (rank : F → ℕ)

noncomputable def refinedRank : A.RefinedBandFacet q d → ℕ :=
  d.atomicBand.refinedFacetRank rank (freshRank r d.secondaryRank)

lemma refinedBandForSeam_rank
    (hp : rank (A.facet ⟨q,none⟩)=r)
    (hc : ∀ i,rank (A.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,rank (A.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
    (v : Fin (d.atomicBand.length+1)) (z : (p : (d.atomicBand.kind v).table.Port) ×
      Option ((d.atomicBand.kind v).table.Child p)) :
    A.refinedRank q d rank (((A.refinedBandForSeam q d).decoration v).color z)=
      freshRank r d.secondaryRank ((d.atomicBand.decoration v).color z) :=
  d.atomicBand.refinedDecoration_rank (RankShape.atomic_short_disjoint (n:=arity q) (m:=arity q)) rank
    (freshRank r d.secondaryRank) (A.facet ⟨q,none⟩)
    (d.stripContact (fun i => A.facet ⟨q,some i⟩) (fun i => A.facet ⟨q,some i⟩)) hp
    (d.stripContact_rank rank _ _ hc hc') v z

end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly

namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
namespace PortAssembly
variable {F G S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (rank : F → ℕ)
lemma decoration_conservative
    (h : ∀ s,rank (A.facet ⟨s,none⟩)=∑ i,rank (A.facet ⟨s,some i⟩)) (v) :
    (A.decoration v).Conservative rank := by
  intro p
  have hh := A.decoration_signature ⟨v,p⟩
  have hp := congrArg Prod.fst hh
  have hc := congrArg Prod.snd hh
  change (A.decoration v).portColor p none=A.facet ⟨(A.attach ⟨v,p⟩).1,none⟩ at hp
  change (A.decoration v).children p=List.ofFn (fun i => A.facet ⟨(A.attach ⟨v,p⟩).1,some i⟩) at hc
  rw [hp,hc,listRank_ofFn]
  exact h _
end PortAssembly
namespace VertexTable
variable {F : Type} (rank : F → ℕ) {k : Kind} (d : Decoration k F)
lemma Decoration.mirror_conservative (hd : d.Conservative rank) : d.mirror.Conservative rank := by
  intro p
  obtain ⟨p,rfl⟩ := k.mirrorPort.surjective p
  have h := d.mirror_signature p
  have hp := congrArg Prod.fst h
  have hc := congrArg Prod.snd h
  change d.mirror.portColor (k.mirrorPort p) none=d.portColor p none at hp
  change d.mirror.children (k.mirrorPort p)=d.children p at hc
  rw [hp,hc]
  exact hd p
end VertexTable
namespace PortWiring
variable {F V : Type} {kind : V → Kind} (W : PortWiring kind)
    (d : (v : V) → Decoration (kind v) F) (h : W.ColorMatch d) (rank : F → ℕ)
lemma colored_seamRank (hd : ∀ v,(d v).Conservative rank) (s) :
    rank ((W.colored d h).facet ⟨s,none⟩)=∑ i,rank ((W.colored d h).facet ⟨s,some i⟩) := by
  change rank ((d s.val.1).portColor s.val.2 none)=
    ∑ i,rank ((d s.val.1).portColor s.val.2 (some i))
  simpa only [Decoration.children,listRank_ofFn] using hd s.val.1 s.val.2
end PortWiring
namespace PortAssembly
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q)) (rank : F → ℕ)
lemma graftBand_seamRank
    (hold : ∀ s,rank (A.facet ⟨s,none⟩)=∑ i,rank (A.facet ⟨s,some i⟩))
    (hband : ∀ v,(B.decoration v).Conservative rank) (s) :
    rank ((A.graftBand q B).facet ⟨s,none⟩)=∑ i,rank ((A.graftBand q B).facet ⟨s,some i⟩) := by
  apply (BandGraft.wiring A q B).colored_seamRank (BandGraft.decoration A q B)
    (BandGraft.colorMatch A q B) rank
  rintro (v|v|v)
  · exact A.decoration_conservative rank hold v
  · exact hband v
  · exact (B.decoration v).mirror_conservative rank (hband v)
end PortAssembly
end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
open VertexTable TwoFlagBand
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
variable {r : ℕ} (d : RankShape (arity q) (arity q) r)
/-- Injection is proved from the uncoloured atomic row/column topology. The
actual two endpoint lists can be identical; no false disjointness assumption
on their old facet colours is used. -/
lemma refinedBandForSeam_shortRoot_injective :
    Function.Injective (A.refinedBandForSeam q d).shortRoot := by
  have hforest : (A.refinedBandForSeam q d).stripForest=d.atomicBand.stripForest := rfl
  have he (c : (A.refinedBandForSeam q d).ShortChild) :
      ((A.refinedBandForSeam q d).shortRoot c).val=(d.atomicBand.shortRoot c).val := by
    cases c with
    | inl c => rfl
    | inr c =>
      change (A.refinedBandForSeam q d).stripForest.root _=d.atomicBand.stripForest.root _
      rw [hforest]
      rfl
  intro c e hce
  apply d.atomicBand.shortRoot_injective (RankShape.atomic_short_disjoint (n:=arity q) (m:=arity q))
  apply Subtype.ext
  exact (he c).symm.trans ((congrArg Subtype.val hce).trans (he e))
end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
open VertexTable TwoFlagBand
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
variable {r : ℕ} (d : RankShape (arity q) (arity q) r)
lemma refinedBandForSeam_shortRoot_eq :
    (A.refinedBandForSeam q d).shortRoot=d.atomicBand.shortRoot := by
  funext c
  apply Subtype.ext
  cases c with
  | inl c => rfl
  | inr c => rfl
end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_BoundarySurgery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Boundary circuits and their noncommutative words under finite splicing.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortWiring
open scoped Classical
open VertexTable
variable {V : Type} {kind : V → Kind} (W : PortWiring kind)
    (C : Equiv.Perm W.Seam) (hC : ∀ s,W.seamArity (C s)=W.seamArity s)

def parentSurgery : Equiv.Perm (Side W.Seam W.seamArity) :=
  W.entryAction C.symm (Equiv.refl _) (fun _=>rfl)
def childSurgery : Equiv.Perm (Side W.Seam W.seamArity) :=
  W.entryAction (Equiv.refl _) C hC

lemma positiveRelabel_child (a : Side W.Seam W.seamArity) :
    W.positiveRelabel C hC (W.childSurgery C hC a)=a := by
  rcases a with ⟨s,c⟩
  cases c with
  | none => rfl
  | some i =>
    apply sideNumber_injective
    change (C.symm (C s),some i.val)=(s,some i.val)
    rw [Equiv.symm_apply_apply]
lemma positiveRelabel_cut (a : Side W.Seam W.seamArity) :
    W.positiveRelabel C hC (W.cutAction C hC a)=W.parentSurgery C a := by
  rcases a with ⟨s,c⟩
  cases c with
  | none => rfl
  | some i =>
    apply sideNumber_injective
    change (C.symm (C s),some i.val)=(s,some i.val)
    rw [Equiv.symm_apply_apply]

/-- Actual successor in UNCHANGED positive-port side coordinates. Parents
are postcomposed and children are precomposed. Omitting this distinction
incorrectly assigns the old child monodromy to a new identity short side. -/
lemma rewire_boundary_unchanged (a : Side W.Seam W.seamArity) :
    ((W.rewire C hC).assemble (fun _ => ()) (fun _=>rfl)).vertexAssembly.corners.boundaryNext a=
      W.parentSurgery C (((W.assemble (fun _ => ()) (fun _=>rfl)).vertexAssembly.corners.boundaryNext)
        (W.childSurgery C hC a)) := by
  have h := W.rewire_boundary C hC (W.childSurgery C hC a)
  rw [W.positiveRelabel_child,W.positiveRelabel_cut] at h
  exact h

lemma childSurgery_number (a : Side W.Seam W.seamArity) :
    sideNumber (W.childSurgery C hC a)=
      (if a.2.isNone then a.1 else C a.1,a.2.map Fin.val) := by
  rcases a with ⟨s,c⟩
  cases c <;> rfl

lemma parentSurgery_fixed (a : Side W.Seam W.seamArity)
    (ha : a.2=none → C a.1=a.1) : W.parentSurgery C a=a := by
  rcases a with ⟨s,c⟩
  cases c with
  | none =>
    have he : C.symm s=s := C.injective (by rw [Equiv.apply_symm_apply,ha rfl])
    change (⟨C.symm s,none⟩ : Side W.Seam W.seamArity)=⟨s,none⟩
    rw [he]
  | some i => rfl
end IntegralCharacterVarieties.OccurrenceIncidence.PortWiring

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
open Equiv Equiv.Perm
variable {α ι : Type}
noncomputable def pairSwap (e : (ι × Bool) ↪ α) (i : ι) : Equiv.Perm α :=
  Equiv.swap (e (i,false)) (e (i,true))

lemma pairSwap_same (e : (ι × Bool) ↪ α) (i : ι) (b : Bool) :
    pairSwap e i (e (i,b))=e (i,!b) := by
  cases b <;> simp [pairSwap]

lemma pairSwap_other (e : (ι × Bool) ↪ α) (i j : ι) (h : j≠i) (b : Bool) :
    pairSwap e i (e (j,b))=e (j,b) := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun he => h (congrArg Prod.fst (e.injective he))
  · exact fun he => h (congrArg Prod.fst (e.injective he))

lemma pairSwap_product (e : (ι × Bool) ↪ α) (is : List ι) (hi : is.Nodup)
    (j : ι) (b : Bool) :
    (is.map (pairSwap e)).prod (e (j,b))=e (j,if j∈is then !b else b) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have hn := List.nodup_cons.mp hi
    rw [List.map_cons,List.prod_cons,mul_apply,ih hn.2]
    by_cases h : j=i
    · subst j
      simp only [hn.1,ite_false, if_false,List.mem_cons_self,ite_true, if_true]
      exact pairSwap_same e i b
    · rw [pairSwap_other e i j h]
      have he : j∈i::is ↔ j∈is := by simp [h]
      simp only [he]

lemma pairSwap_product_away (e : (ι × Bool) ↪ α) (is : List ι)
    (a : α) (ha : ∀ i∈is,∀ b,a≠e (i,b)) :
    (is.map (pairSwap e)).prod a=a := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.prod_cons,mul_apply,ih (fun j hj => ha j (List.mem_cons_of_mem i hj))]
    exact Equiv.swap_apply_of_ne_of_ne (ha i List.mem_cons_self false) (ha i List.mem_cons_self true)
end IntegralCharacterVarieties.BoundarySurgery
namespace IntegralCharacterVarieties.OccurrenceIncidence.PortWiring
open scoped Classical
open VertexTable IntegralCharacterVarieties.BoundarySurgery
variable {V : Type} {k : V → Kind} (W : PortWiring k)

def childPair (s t : W.Seam) (hst : s≠t) (ht : W.seamArity t=W.seamArity s) :
    (Fin (W.seamArity s) × Bool) ↪ Side W.Seam W.seamArity where
  toFun z := match z.2 with
    | false => ⟨s,some z.1⟩
    | true => ⟨t,some (finCongr ht.symm z.1)⟩
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c
    · have z := congrArg sideNumber h
      exact Prod.ext (Fin.ext (Option.some.inj (congrArg Prod.snd z))) rfl
    · exact False.elim (hst (congrArg Sigma.fst h))
    · exact False.elim (hst (congrArg Sigma.fst h).symm)
    · have z := congrArg sideNumber h
      exact Prod.ext (Fin.ext (Option.some.inj (congrArg Prod.snd z))) rfl

lemma swap_arity (s t : W.Seam) (ht : W.seamArity t=W.seamArity s) :
    ∀ r,W.seamArity (Equiv.swap s t r)=W.seamArity r := by
  intro r
  by_cases hs : r=s
  · subst r
    simpa using ht
  by_cases hr : r=t
  · subst r
    simpa using ht.symm
  rw [Equiv.swap_apply_of_ne_of_ne hs hr]

lemma childPair_number (s t : W.Seam) (hst : s≠t) (ht : W.seamArity t=W.seamArity s)
    (i : Fin (W.seamArity s)) (b : Bool) :
    sideNumber (W.childPair s t hst ht (i,b))=(if b then t else s,some i.val) := by
  cases b <;> rfl

lemma childSurgery_swap (s t : W.Seam) (hst : s≠t) (ht : W.seamArity t=W.seamArity s) :
    W.childSurgery (Equiv.swap s t) (W.swap_arity s t ht)=
      ((List.finRange (W.seamArity s)).map (pairSwap (W.childPair s t hst ht))).prod := by
  apply Equiv.ext
  rintro ⟨r,c⟩
  cases c with
  | none =>
    change (⟨r,none⟩ : Side W.Seam W.seamArity)=_
    symm
    apply pairSwap_product_away
    intro i hi b he
    have hz := congrArg sideNumber he
    rw [W.childPair_number] at hz
    have hz' : (none : Option ℕ)=some i.val := congrArg (fun z : W.Seam × Option ℕ => z.2) hz
    cases hz'
  | some j =>
    by_cases hs : r=s
    · subst r
      have h := pairSwap_product (W.childPair s t hst ht) (List.finRange (W.seamArity s))
        (List.nodup_finRange _) j false
      have hj : j∈List.finRange (W.seamArity s) := List.mem_finRange j
      rw [if_pos hj] at h
      change _=(_ : Equiv.Perm (Side W.Seam W.seamArity)) (W.childPair s t hst ht (j,false))
      rw [h]
      apply sideNumber_injective
      rw [W.childSurgery_number,W.childPair_number]
      simp
    by_cases hr : r=t
    · subst r
      let i := finCongr ht j
      have h := pairSwap_product (W.childPair s t hst ht) (List.finRange (W.seamArity s))
        (List.nodup_finRange _) i true
      have hi : i∈List.finRange (W.seamArity s) := List.mem_finRange i
      rw [if_pos hi] at h
      have he : W.childPair s t hst ht (i,true)=⟨t,some j⟩ := by
        apply sideNumber_injective
        rw [W.childPair_number]
        rfl
      rw [←he,h]
      apply sideNumber_injective
      change (Equiv.swap s t t,some j.val)=(s,some i.val)
      rw [Equiv.swap_apply_right]
      rfl
    · have ha : ((List.finRange (W.seamArity s)).map (pairSwap (W.childPair s t hst ht))).prod
          ⟨r,some j⟩=⟨r,some j⟩ := by
        apply pairSwap_product_away
        intro i hi b he
        have hz := congrArg sideNumber he
        rw [W.childPair_number] at hz
        cases b
        · exact hs (congrArg Prod.fst hz)
        · exact hr (congrArg Prod.fst hz)
      rw [ha]
      apply sideNumber_injective
      rw [W.childSurgery_number]
      simp [Equiv.swap_apply_of_ne_of_ne hs hr,sideNumber]

lemma childSurgery_mul (C D : Equiv.Perm W.Seam)
    (hC : ∀ s,W.seamArity (C s)=W.seamArity s)
    (hD : ∀ s,W.seamArity (D s)=W.seamArity s) :
    W.childSurgery (C*D) (fun s => (hC (D s)).trans (hD s))=
      W.childSurgery C hC * W.childSurgery D hD := by
  apply Equiv.ext
  rintro ⟨s,c⟩
  cases c with
  | none => rfl
  | some i =>
    apply sideNumber_injective
    rfl
end IntegralCharacterVarieties.OccurrenceIncidence.PortWiring

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
open Equiv Equiv.Perm
variable {α : Type} {G : Type*} [Group G]

def cycleWord (N : Equiv.Perm α) (u : α → G) (x : α) (n : ℕ) : G :=
  (((List.range n).map (fun k => u ((N^k) x))).reverse).prod

lemma cycleWord_add (N : Equiv.Perm α) (u : α → G) (x : α) (n m : ℕ) :
    cycleWord N u x (n+m)=cycleWord N u ((N^n) x) m*cycleWord N u x n := by
  unfold cycleWord
  rw [List.range_add,List.map_append,List.reverse_append,List.prod_append]
  congr 1
  rw [List.map_map]
  congr 2
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply, Nat.add_comm n k,pow_add,mul_apply]

variable (N : Equiv.Perm α) (s t : Finset α) (x y : α)
    (hs : N.IsCycleOn (s : Set α)) (ht : N.IsCycleOn (t : Set α))
    (hx : x∈s) (hy : y∈t) (hdis : Disjoint s t)

include hs hx hy hdis in
lemma splice_word_prefix (u : α → G) :
    cycleWord (Equiv.swap x y*N) u x s.card=cycleWord N u x s.card := by
  unfold cycleWord
  congr 2
  apply List.map_congr_left
  intro k hk
  rw [splice_pow_lt N s t x y hs hx hy hdis k (List.mem_range.mp hk)]

include hs ht hx hy hdis in
/-- Ordered boundary word under literal oriented-end splicing. The proof
retains the entire cyclic order, not only the number of boundary components. -/
lemma splice_cycleWord (u : α → G) :
    cycleWord (Equiv.swap x y*N) u x (s.card+t.card)=
      cycleWord N u y t.card*cycleWord N u x s.card := by
  rw [cycleWord_add,splice_pow_card N s t x y hs hx hy hdis,
    splice_word_prefix N s t x y hs hx hy hdis]
  have hyword := splice_word_prefix N t s y x ht hy hx hdis.symm u
  rw [Equiv.swap_comm y x] at hyword
  rw [hyword]

include hs hx in
lemma cycleWord_one_on (u : α → G) (h : ∀ z∈s,u z=1) :
    cycleWord N u x s.card=1 := by
  unfold cycleWord
  apply List.prod_eq_one
  intro v hv
  rw [List.mem_reverse] at hv
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
  exact h _ (hs.1.mapsTo.iterate k hx)

include hs ht hx hy hdis in
/-- A full identity-transport strip disk inserted into an old circuit leaves
its based monodromy unchanged. This is the exact full-ring word step required
by the lower-strip cut; noncommutative old coefficients remain arbitrary. -/
lemma splice_cycleWord_identity (u : α → G) (hu : ∀ z∈t,u z=1) :
    cycleWord (Equiv.swap x y*N) u x (s.card+t.card)=cycleWord N u x s.card := by
  rw [splice_cycleWord N s t x y hs ht hx hy hdis u,
    cycleWord_one_on N t y ht hy u hu,one_mul]
end IntegralCharacterVarieties.BoundarySurgery

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
open Equiv Equiv.Perm
variable {α : Type} {G : Type*} [Group G]

lemma preSplice_pow_shift (N : Equiv.Perm α) (x y z : α) (k : ℕ) :
    ((N*Equiv.swap x y)^k) (N z)=N (((Equiv.swap x y*N)^k) z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ',mul_apply,ih]

variable (N : Equiv.Perm α) (s t : Finset α) (x y : α)
    (hs : N.IsCycleOn (s : Set α)) (ht : N.IsCycleOn (t : Set α))
    (hx : x∈s) (hy : y∈t) (hdis : Disjoint s t)

include hs ht hx hy hdis in
lemma preSplice_isCycle : (N*Equiv.swap x y).IsCycleOn ((s∪t : Finset α) : Set α) := by
  rw [Equiv.mul_swap_eq_swap_mul]
  exact splice_isCycle N s t (N x) (N y) hs ht (hs.1.mapsTo hx) (ht.1.mapsTo hy) hdis

include hs hx hy hdis in
lemma preSplice_pow_lt (k : ℕ) (hk : k < s.card) :
    ((N*Equiv.swap x y)^k) (N x)=(N^k) (N x) := by
  rw [preSplice_pow_shift,splice_pow_lt N s t x y hs hx hy hdis k hk]
  exact congrArg (fun f : Equiv.Perm α => f x) (Commute.self_pow N k).eq

include hs hx hy hdis in
lemma preSplice_word_prefix (u : α → G) (k : ℕ) (hk : k ≤ s.card) :
    cycleWord (N*Equiv.swap x y) u (N x) k=cycleWord N u (N x) k := by
  unfold cycleWord
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [preSplice_pow_lt N s t x y hs hx hy hdis j (lt_of_lt_of_le (List.mem_range.mp hj) hk)]

end IntegralCharacterVarieties.BoundarySurgery

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
open Equiv Equiv.Perm
variable {α : Type} {G : Type*} [Group G]

lemma pow_eq_on {N M : Equiv.Perm α} {s : Set α} (hs : Set.MapsTo N s s)
    (he : Set.EqOn M N s) {x : α} (hx : x∈s) (k : ℕ) : (M^k) x=(N^k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_apply,mul_apply,ih]
    exact he (hs.iterate k hx)

lemma isCycleOn_eqOn {N M : Equiv.Perm α} {s : Finset α}
    (hs : N.IsCycleOn (s : Set α)) (he : Set.EqOn M N (s : Set α)) :
    M.IsCycleOn (s : Set α) := by
  refine ⟨⟨?_,M.injective.injOn,?_⟩,?_⟩
  · intro z hz
    rw [he hz]
    exact hs.1.mapsTo hz
  · intro z hz
    obtain ⟨w,hw,hwz⟩ := hs.1.surjOn hz
    exact ⟨w,hw,(he hw).trans hwz⟩
  · intro x hx y hy
    obtain ⟨k,hk,heq⟩ := hs.exists_pow_eq hx hy
    exact ⟨(k : ℤ),by simpa only [zpow_natCast,pow_eq_on hs.1.mapsTo he hx k] using heq⟩

lemma preSplice_away {N : Equiv.Perm α} {t : Finset α} (ht : N.IsCycleOn (t : Set α))
    (x y : α) (hx : x∉t) (hy : y∉t) : (N*Equiv.swap x y).IsCycleOn (t : Set α) := by
  apply isCycleOn_eqOn ht
  intro z hz
  rw [mul_apply,Equiv.swap_apply_of_ne_of_ne]
  · exact fun h => hx (h ▸ hz)
  · exact fun h => hy (h ▸ hz)

lemma cycleWord_eqOn {N M : Equiv.Perm α} {s : Set α}
    (hs : Set.MapsTo N s s) (he : Set.EqOn M N s) (u : α → G) {x : α} (hx : x∈s) (k : ℕ) :
    cycleWord M u x k=cycleWord N u x k := by
  unfold cycleWord
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [pow_eq_on hs he hx j]

end IntegralCharacterVarieties.BoundarySurgery

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
open Equiv Equiv.Perm
variable {α : Type} {G : Type*} [Group G]

lemma cycleWord_rotate (N : Equiv.Perm α) (u : α → G) (x : α) (n k : ℕ)
    (h : (N^n) x=x) :
    cycleWord N u ((N^k) x) n=
      cycleWord N u x k * cycleWord N u x n * (cycleWord N u x k)⁻¹ := by
  have he := cycleWord_add N u x n k
  have he' := cycleWord_add N u x k n
  rw [h,Nat.add_comm n k,he'] at he
  exact (eq_mul_inv_iff_mul_eq.mpr he)

variable (N : Equiv.Perm α) (s t : Finset α) (x y : α)
    (hs : N.IsCycleOn (s : Set α)) (ht : N.IsCycleOn (t : Set α))
    (hx : x∈s) (hy : y∈t) (hdis : Disjoint s t)

include hs ht hx hy hdis in
/-- Identity-strip insertion preserves the based word at EVERY old occurrence,
not only at the short-side contact chosen to describe the surgery. -/
lemma preSplice_cycleWord_allBases (u : α → G) (hu : ∀ z∈t,u z=1)
    (a : α) (ha : a∈s) :
    cycleWord (N*Equiv.swap x y) u a (s.card+t.card)=cycleWord N u a s.card := by
  have hnx : N x∈s := hs.1.mapsTo hx
  have hny : N y∈t := ht.1.mapsTo hy
  have hword : cycleWord (N*Equiv.swap x y) u (N x) (s.card+t.card)=
      cycleWord N u (N x) s.card := by
    rw [Equiv.mul_swap_eq_swap_mul]
    exact splice_cycleWord_identity N s t (N x) (N y) hs ht hnx hny hdis u hu
  have hreturn : ((N*Equiv.swap x y)^(s.card+t.card)) (N x)=N x := by
    have h := (preSplice_isCycle N s t x y hs ht hx hy hdis).pow_card_apply
      (Finset.mem_union_left t hnx)
    rw [Finset.card_union_of_disjoint hdis] at h
    exact h
  obtain ⟨k,hk,hka⟩ := hs.exists_pow_eq hnx ha
  have hmka : ((N*Equiv.swap x y)^k) (N x)=a :=
    (preSplice_pow_lt N s t x y hs hx hy hdis k hk).trans hka
  rw [←hmka,cycleWord_rotate _ _ _ _ _ hreturn,
    preSplice_word_prefix N s t x y hs hx hy hdis u k (le_of_lt hk),hword,
    ←cycleWord_rotate N u (N x) s.card k (hs.pow_card_apply hnx),hka]
  rw [hmka]

include hs ht hx hy hdis in
lemma preSplice_word_allBases_card (u : α → G) (hu : ∀ z∈t,u z=1)
    (a : α) (ha : a∈s) :
    cycleWord (N*Equiv.swap x y) u a (s∪t).card=cycleWord N u a s.card := by
  rw [Finset.card_union_of_disjoint hdis]
  exact preSplice_cycleWord_allBases N s t x y hs ht hx hy hdis u hu a ha
end IntegralCharacterVarieties.BoundarySurgery

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
open Equiv Equiv.Perm
variable {α ι : Type} {G : Type*} [Group G]

/-- Insert a finite family of separate doubled strips AFTER their old child
occurrences. Several old contacts may lie on the same old boundary circle. -/
noncomputable def preSpliceFamily (N : Equiv.Perm α) (x y : ι → α) : List ι → Equiv.Perm α
  | [] => N
  | i::is => preSpliceFamily (N*Equiv.swap (x i) (y i)) x y is

noncomputable def attachedCircleOn (s : Finset α) (x : ι → α) (t : ι → Finset α) :
    List ι → Finset α
  | [] => s
  | i::is => attachedCircleOn (if x i∈s then s∪t i else s) x t is

/-- This is the version for the whole actual seam. Contacts on other old
circles are retained in the surgery, rather than being assumed absent. -/
lemma preSpliceFamily_cycleOn (N : Equiv.Perm α) (s : Finset α) (x y : ι → α)
    (t : ι → Finset α) (is : List ι)
    (hs : N.IsCycleOn (s : Set α))
    (ht : ∀ i∈is,N.IsCycleOn (t i : Set α))
    (hy : ∀ i∈is,y i∈t i)
    (hst : ∀ i∈is,Disjoint s (t i))
    (hxt : ∀ i∈is,∀ j∈is,x i∉t j)
    (htt : is.Pairwise (fun i j => Disjoint (t i) (t j)))
    (u : α → G) (hu : ∀ i∈is,∀ z∈t i,u z=1) :
    (preSpliceFamily N x y is).IsCycleOn (attachedCircleOn s x t is : Set α) ∧
    ∀ a∈s,cycleWord (preSpliceFamily N x y is) u a (attachedCircleOn s x t is).card=
      cycleWord N u a s.card := by
  induction is generalizing N s with
  | nil => exact ⟨hs,fun _ _ => rfl⟩
  | cons i is ih =>
    have hpair := List.pairwise_cons.mp htt
    have hi : i∈i::is := List.mem_cons_self
    have ht' : ∀ j∈is,(N*Equiv.swap (x i) (y i)).IsCycleOn (t j : Set α) := by
      intro j hj
      apply preSplice_away (ht j (List.mem_cons_of_mem i hj))
      · exact hxt i hi j (List.mem_cons_of_mem i hj)
      · exact fun h => Finset.disjoint_left.mp (hpair.1 j hj) (hy i hi) h
    have hxt' : ∀ j∈is,∀ k∈is,x j∉t k :=
      fun j hj k hk => hxt j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk)
    have hu' : ∀ j∈is,∀ a∈t j,u a=1 := fun j hj => hu j (List.mem_cons_of_mem i hj)
    by_cases hxi : x i∈s
    · have z := ih (N*Equiv.swap (x i) (y i)) (s∪t i)
        (preSplice_isCycle N s (t i) (x i) (y i) hs (ht i hi) hxi (hy i hi) (hst i hi)) ht'
        (fun j hj => hy j (List.mem_cons_of_mem i hj))
        (fun j hj => Finset.disjoint_union_left.mpr ⟨hst j (List.mem_cons_of_mem i hj),hpair.1 j hj⟩)
        hxt' hpair.2 hu'
      simp only [preSpliceFamily,attachedCircleOn,if_pos hxi]
      refine ⟨z.1,?_⟩
      intro a ha
      rw [z.2 a (Finset.mem_union_left _ ha)]
      exact preSplice_word_allBases_card N s (t i) (x i) (y i) hs (ht i hi)
        hxi (hy i hi) (hst i hi) u (hu i hi) a ha
    · have hyi : y i∉s := fun h => Finset.disjoint_left.mp (hst i hi) h (hy i hi)
      have z := ih (N*Equiv.swap (x i) (y i)) s (preSplice_away hs _ _ hxi hyi) ht'
        (fun j hj => hy j (List.mem_cons_of_mem i hj))
        (fun j hj => hst j (List.mem_cons_of_mem i hj)) hxt' hpair.2 hu'
      simp only [preSpliceFamily,attachedCircleOn,if_neg hxi]
      refine ⟨z.1,?_⟩
      intro a ha
      rw [z.2 a ha]
      refine cycleWord_eqOn hs.1.mapsTo ?_ u ha _
      intro b hb
      rw [mul_apply,Equiv.swap_apply_of_ne_of_ne]
      · exact fun he => hxi (he ▸ hb)
      · exact fun he => hyi (he ▸ hb)
end IntegralCharacterVarieties.BoundarySurgery

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
open Equiv Equiv.Perm
variable {α ι : Type}
lemma swap_irrel (d₁ d₂ : DecidableEq α) (a b : α) :
    @Equiv.swap α d₁ a b = @Equiv.swap α d₂ a b := by
  have h : d₁=d₂ := Subsingleton.elim _ _
  cases h
  rfl
lemma preSpliceFamily_product (N : Equiv.Perm α) (x y : ι → α) (is : List ι) :
    preSpliceFamily N x y is=N*(is.map (fun i=>Equiv.swap (x i) (y i))).prod := by
  induction is generalizing N with
  | nil => simp [preSpliceFamily]
  | cons i is ih =>
    rw [preSpliceFamily,ih,List.map_cons,List.prod_cons,mul_assoc]

end IntegralCharacterVarieties.BoundarySurgery
namespace IntegralCharacterVarieties.OccurrenceIncidence.PortWiring
open scoped Classical
open VertexTable IntegralCharacterVarieties.BoundarySurgery
variable {V : Type} {k : V → Kind} (W : PortWiring k)
    (s t u : W.Seam) (hst : s≠t) (hsu : s≠u)
    (ht : W.seamArity t=W.seamArity s) (hu : W.seamArity u=W.seamArity s)

def tripleContacts : List (Fin (W.seamArity s) × Bool) :=
  (List.finRange (W.seamArity s)).map (fun i=>(i,false)) ++
  (List.finRange (W.seamArity s)).map (fun i=>(i,true))

def tripleOld (z : Fin (W.seamArity s) × Bool) : Side W.Seam W.seamArity := ⟨s,some z.1⟩
def tripleNew (z : Fin (W.seamArity s) × Bool) : Side W.Seam W.seamArity :=
  match z.2 with
  | false => ⟨t,some (finCongr ht.symm z.1)⟩
  | true => ⟨u,some (finCongr hu.symm z.1)⟩

lemma tripleContacts_nodup : (W.tripleContacts s).Nodup := by
  rw [tripleContacts,List.nodup_append]
  refine ⟨(List.nodup_finRange _).map ?_,(List.nodup_finRange _).map ?_,?_⟩
  · intro i j h; exact congrArg Prod.fst h
  · intro i j h; exact congrArg Prod.fst h
  · intro z hz w hw heq
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hz
    obtain ⟨j,hj,hf⟩ := List.mem_map.mp hw
    have hh := congrArg Prod.snd (he.trans (heq.trans hf.symm))
    cases hh

include hst hsu in
lemma childSurgery_triple (h : ∀ r,W.seamArity ((Equiv.swap s t*Equiv.swap s u) r)=W.seamArity r) :
    W.childSurgery (Equiv.swap s t*Equiv.swap s u) h=
      ((W.tripleContacts s).map (fun z=>Equiv.swap (W.tripleOld s z) (W.tripleNew s t u ht hu z))).prod := by
  have hm := W.childSurgery_mul (Equiv.swap s t) (Equiv.swap s u)
    (W.swap_arity s t ht) (W.swap_arity s u hu)
  rw [W.childSurgery_swap s t hst ht,W.childSurgery_swap s u hsu hu] at hm
  apply hm.trans
  simp only [tripleContacts,List.map_append,List.prod_append,List.map_map]
  congr 2 <;> apply List.map_congr_left <;> intro i hi
  · exact swap_irrel _ _ _ _
  · exact swap_irrel _ _ _ _

include hst hsu in
lemma triple_preSplice (N : Equiv.Perm (Side W.Seam W.seamArity))
    (h : ∀ r,W.seamArity ((Equiv.swap s t*Equiv.swap s u) r)=W.seamArity r) :
    N*W.childSurgery (Equiv.swap s t*Equiv.swap s u) h=
      preSpliceFamily N (W.tripleOld s) (W.tripleNew s t u ht hu) (W.tripleContacts s) := by
  rw [W.childSurgery_triple s t u hst hsu ht hu h,preSpliceFamily_product]
  congr 2
  apply List.map_congr_left
  intro z hz
  exact swap_irrel _ _ _ _
end IntegralCharacterVarieties.OccurrenceIncidence.PortWiring
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
variable {F S V U I : Type} {arity : S → ℕ}
    (A : PortAssembly F S V arity) {kind : U → Kind}
    (P : PortPatch kind I Bool Bool) (q : S)
lemma graftPerm_swaps : graftPerm A P q=
    Equiv.swap (graftPlus A P (.inl q)) (graftPlus A P (.inr (.inr false))) *
    Equiv.swap (graftPlus A P (.inl q)) (graftPlus A P (.inr (.inr true))) := by
  apply Equiv.ext
  intro p
  obtain ⟨z,rfl⟩ := (graftPlus A P).surjective p
  rw [graftPerm_apply]
  unfold graftCycle
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  rw [←(graftPlus A P).injective.map_swap,←(graftPlus A P).injective.map_swap]
end IntegralCharacterVarieties.OccurrenceIncidence

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
open Equiv Equiv.Perm
variable {α β : Type} {G : Type*} [Group G]
lemma embedding_pow (N : Equiv.Perm α) (M : Equiv.Perm β) (e : α → β)
    (h : ∀ a,M (e a)=e (N a)) (a : α) (n : ℕ) :
    (M^n) (e a)=e ((N^n) a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,ih,h]

lemma embedding_isCycle (N : Equiv.Perm α) (M : Equiv.Perm β) (e : α ↪ β)
    (h : ∀ a,M (e a)=e (N a)) (s : Finset α) (hs : N.IsCycleOn (s : Set α)) :
    M.IsCycleOn ((s.map e : Finset β) : Set β) := by
  refine ⟨⟨?_,M.injective.injOn,?_⟩,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    rw [h]
    exact Finset.mem_map.mpr ⟨N a,hs.1.mapsTo ha,rfl⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c,hc,he⟩ := hs.1.surjOn ha
    exact ⟨e c,Finset.mem_map.mpr ⟨c,hc,rfl⟩,(h c).trans (congrArg e he)⟩
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨n,hn,he⟩ := hs.exists_pow_eq hx hy
    exact ⟨(n : ℤ),by simp only [zpow_natCast,embedding_pow N M e h,he]⟩

lemma embedding_cycleWord (N : Equiv.Perm α) (M : Equiv.Perm β) (e : α → β)
    (h : ∀ a,M (e a)=e (N a)) (u : β → G) (a : α) (n : ℕ) :
    cycleWord M u (e a) n=cycleWord N (u ∘ e) a n := by
  unfold cycleWord
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [embedding_pow N M e h]
  rfl
end IntegralCharacterVarieties.BoundarySurgery

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_GraftCircuits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The principal and secondary boundary circuits of an inverse-band graft.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))

noncomputable abbrev base := A.toWiring.sum B.doubleWiring
noncomputable def oldEmbedding : Side S arity ↪ Side (base A q B).Seam (base A q B).seamArity where
  toFun a := A.toWiring.sumSides B.doubleWiring (.inl (A.wiringSides a))
  inj' := by
    intro a b h
    exact A.wiringSides.injective (Sum.inl.inj ((A.toWiring.sumSides B.doubleWiring).injective h))
noncomputable def bandEmbedding : Side B.doubleWiring.Seam B.doubleWiring.seamArity ↪
    Side (base A q B).Seam (base A q B).seamArity where
  toFun a := A.toWiring.sumSides B.doubleWiring (.inr a)
  inj' := by
    intro a b h
    exact Sum.inr.inj ((A.toWiring.sumSides B.doubleWiring).injective h)

lemma base_old_next (a : Side S arity) :
    (base A q B).boundaryPerm (oldEmbedding A q B a)=
      oldEmbedding A q B (A.vertexAssembly.corners.boundaryNext a) := by
  exact (A.toWiring.sum_boundary_left B.doubleWiring (A.wiringSides a)).trans
    (congrArg (fun z => A.toWiring.sumSides B.doubleWiring (.inl z)) (A.toWiring_boundary a))
lemma base_band_next (a : Side B.doubleWiring.Seam B.doubleWiring.seamArity) :
    (base A q B).boundaryPerm (bandEmbedding A q B a)=
      bandEmbedding A q B (B.doubleWiring.boundaryPerm a) :=
  A.toWiring.sum_boundary_right B.doubleWiring a

lemma base_old_cycle (s : Finset (Side S arity))
    (hs : A.vertexAssembly.corners.boundaryNext.IsCycleOn (s : Set (Side S arity))) :
    (base A q B).boundaryPerm.IsCycleOn (s.map (oldEmbedding A q B) : Set _) :=
  embedding_isCycle _ _ _ (base_old_next A q B) s hs
lemma base_band_cycle (s : Finset (Side B.doubleWiring.Seam B.doubleWiring.seamArity))
    (hs : B.doubleWiring.boundaryPerm.IsCycleOn (s : Set _)) :
    (base A q B).boundaryPerm.IsCycleOn (s.map (bandEmbedding A q B) : Set _) :=
  embedding_isCycle _ _ _ (base_band_next A q B) s hs

lemma old_band_ne (a : Side S arity) (b : Side B.doubleWiring.Seam B.doubleWiring.seamArity) :
    oldEmbedding A q B a≠bandEmbedding A q B b := by
  intro h
  have hh := (A.toWiring.sumSides B.doubleWiring).injective h
  cases hh
lemma old_band_disjoint (s : Finset (Side S arity))
    (t : Finset (Side B.doubleWiring.Seam B.doubleWiring.seamArity)) :
    Disjoint (s.map (oldEmbedding A q B)) (t.map (bandEmbedding A q B)) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hb
  exact old_band_ne A q B x y he.symm

lemma graft_arity (s : (base A q B).Seam) :
    (base A q B).seamArity (graftPerm A B.doublePatch q s)=(base A q B).seamArity s :=
  graftPerm_arity A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl) s

lemma wiring_eq_base_rewire : wiring A q B=
    (base A q B).rewire (graftPerm A B.doublePatch q) (graft_arity A q B) :=
  graftWiring_eq_rewire A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl)

lemma next_base (a : Side (base A q B).Seam (base A q B).seamArity) :
    next A q B a=(base A q B).parentSurgery (graftPerm A B.doublePatch q)
      ((base A q B).boundaryPerm ((base A q B).childSurgery (graftPerm A B.doublePatch q)
        (graft_arity A q B) a)) := by
  have he := wiring_eq_base_rewire A q B
  have hn : (wiring A q B).boundaryPerm=
      ((base A q B).rewire (graftPerm A B.doublePatch q) (graft_arity A q B)).boundaryPerm := by
    rw [he]
  change (wiring A q B).boundaryPerm a=_
  rw [hn]
  exact (base A q B).rewire_boundary_unchanged _ _ a
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
noncomputable def stripFinset (r : B.StripNode) :
    Finset (Side B.doubleWiring.Seam B.doubleWiring.seamArity) :=
  (B.stripCycle r).toFinite.toFinset
@[simp] lemma mem_stripFinset (s) (r : B.StripNode) : s∈B.stripFinset r ↔ s∈B.stripCycle r :=
  Set.Finite.mem_toFinset _
@[simp] lemma coe_stripFinset (r : B.StripNode) : (B.stripFinset r : Set _)=B.stripCycle r := by
  ext s
  exact B.mem_stripFinset s r
lemma stripFinset_cycle (r : B.StripNode) :
    B.doubleWiring.boundaryPerm.IsCycleOn (B.stripFinset r : Set _) := by
  rw [B.coe_stripFinset]
  exact B.stripCycle_isCycle r
lemma stripFinset_disjoint {r t : B.StripNode} (h : r≠t) :
    Disjoint (B.stripFinset r) (B.stripFinset t) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  exact Set.disjoint_left.mp (B.stripCycle_disjoint h)
    ((B.mem_stripFinset _ _).mp hs) ((B.mem_stripFinset _ _).mp ht)
lemma shortFinsets_disjoint (hinj : Function.Injective B.shortRoot) {x y : B.ShortChild} (h : x≠y) :
    Disjoint (B.stripFinset (B.shortRoot x).val) (B.stripFinset (B.shortRoot y).val) :=
  B.stripFinset_disjoint (fun he => h (hinj (Subtype.ext he)))
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand
open scoped Classical
variable {F : Type} {p : F} {a b : List F} (B : RealizedBand p a b)
lemma inputContact_number (c) :
    sideNumber (B.mirrorStripSide (B.inputStrip c))=
      (B.doublePatch.plus (.inr false),some (((B.kind 0).childEnumeration (B.kind 0).input c).val)) := by
  rw [mirrorStripSide,B.doubleWiring.sideOf_number]
  change ((B.doubleWiring.endOf (B.doublePatch.minus (.inr false)).val).1,
    some (((B.kind 0).mirror.childEnumeration ((B.kind 0).mirrorPort ((B.kind 0).input))
      ((B.kind 0).mirrorChild (B.kind 0).input c)).val))=_
  rw [B.doubleWiring.endOf_negative]
  have hw : B.doubleWiring.wire (B.doublePatch.plus (.inr false))=B.doublePatch.minus (.inr false) :=
    by
      exact B.patch.double_wire_exposed_plus B.shortFirst B.shortLast B.shortFirst
  rw [←hw,Equiv.symm_apply_apply,Kind.mirror_childEnumeration]
  rfl
lemma outputContact_number (c) :
    sideNumber (B.origStripSide (B.outputStrip c))=
      (B.doublePatch.plus (.inr true),
        some (((B.kind (Fin.last B.length)).childEnumeration (B.kind (Fin.last B.length)).output c).val)) := by
  rw [origStripSide]
  change sideNumber (B.doubleWiring.sideOf (B.origEnd ⟨Fin.last B.length,
    (B.kind (Fin.last B.length)).table.mate ((B.kind (Fin.last B.length)).table.mate ⟨_,some c⟩)⟩))=_
  rw [(B.kind (Fin.last B.length)).table.involutive,B.doubleWiring.sideOf_number]
  change ((B.doubleWiring.endOf (B.doublePatch.minus (.inr true)).val).1,
    some (((B.kind (Fin.last B.length)).childEnumeration (B.kind (Fin.last B.length)).output c).val))=_
  rw [B.doubleWiring.endOf_negative]
  have hw : B.doubleWiring.wire (B.doublePatch.plus (.inr true))=B.doublePatch.minus (.inr true) :=
    by
      exact B.patch.double_wire_exposed_minus B.shortFirst B.shortLast B.shortLast
  rw [←hw,Equiv.symm_apply_apply]
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand

namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
noncomputable abbrev cutPort := graftPlus A B.doublePatch (.inl q)
noncomputable abbrev shortPort (b : Bool) := graftPlus A B.doublePatch (.inr (.inr b))
lemma cutPort_arity : (base A q B).seamArity (cutPort A q B)=arity q := A.portAt_arity q true
lemma input_arity : (B.kind 0).arity (B.kind 0).input=arity q := by
  have h := congrArg List.length B.input_children
  simpa only [Decoration.children_length,PortAssembly.seamChildren,List.length_ofFn] using h
lemma output_arity : (B.kind (Fin.last B.length)).arity (B.kind (Fin.last B.length)).output=arity q := by
  have h := congrArg List.length B.output_children
  simpa only [Decoration.children_length,PortAssembly.seamChildren,List.length_ofFn] using h
lemma shortPort_arity (b : Bool) :
    (base A q B).seamArity (shortPort A q B b)=(base A q B).seamArity (cutPort A q B) := by
  rw [cutPort_arity]
  cases b
  · exact input_arity A q B
  · exact ((B.kind (Fin.last B.length)).mirror_arity _).trans (output_arity A q B)
lemma cutPort_ne_short (b : Bool) : cutPort A q B≠shortPort A q B b := by
  intro he
  have h := (graftPlus A B.doublePatch).injective he
  cases h
noncomputable def shortChildAt (z : Fin ((base A q B).seamArity (cutPort A q B)) × Bool) : B.ShortChild :=
  match z.2 with
  | false => .inl (((B.kind 0).childEnumeration (B.kind 0).input).symm
      (finCongr ((cutPort_arity A q B).trans (input_arity A q B).symm) z.1))
  | true => .inr (((B.kind (Fin.last B.length)).childEnumeration (B.kind (Fin.last B.length)).output).symm
      (finCongr ((cutPort_arity A q B).trans (output_arity A q B).symm) z.1))
lemma shortChildAt_injective : Function.Injective (shortChildAt A q B) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c
  · exact Prod.ext ((finCongr _).injective (((B.kind 0).childEnumeration _).symm.injective (Sum.inl.inj h))) rfl
  · cases h
  · cases h
  · exact Prod.ext ((finCongr _).injective (((B.kind (Fin.last B.length)).childEnumeration _).symm.injective (Sum.inr.inj h))) rfl
noncomputable def shortCycle (z : Fin ((base A q B).seamArity (cutPort A q B)) × Bool) :=
  (B.stripFinset (B.shortRoot (shortChildAt A q B z)).val).map (bandEmbedding A q B)
lemma shortCycle_cycle (z) : (base A q B).boundaryPerm.IsCycleOn (shortCycle A q B z : Set _) :=
  base_band_cycle A q B _ (B.stripFinset_cycle _)
lemma shortCycles_disjoint (hinj : Function.Injective B.shortRoot) {z w} (hne : z≠w) :
    Disjoint (shortCycle A q B z) (shortCycle A q B w) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hb
  have hxy := (bandEmbedding A q B).injective he
  subst y
  exact Finset.disjoint_left.mp (B.shortFinsets_disjoint hinj
    (fun h=>hne (shortChildAt_injective A q B h))) hx hy
lemma tripleNew_mem_shortCycle (z) :
    (base A q B).tripleNew (cutPort A q B) (shortPort A q B false) (shortPort A q B true)
      (shortPort_arity A q B false) (shortPort_arity A q B true) z∈shortCycle A q B z := by
  rcases z with ⟨i,b⟩
  cases b
  · let c := ((B.kind 0).childEnumeration (B.kind 0).input).symm
      (finCongr ((cutPort_arity A q B).trans (input_arity A q B).symm) i)
    apply Finset.mem_map.mpr
    refine ⟨B.mirrorStripSide (B.inputStrip c),(B.mem_stripFinset _ _).mpr (B.inputContact_cycle c),?_⟩
    apply sideNumber_injective
    change sideNumber (A.toWiring.sumSides B.doubleWiring (.inr (B.mirrorStripSide (B.inputStrip c))))=_
    rw [A.toWiring.sumSides_number_right]
    have h := B.inputContact_number c
    have hh := congrArg (fun x => (sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) true (.inr x.1),x.2)) h
    refine hh.trans ?_
    change (_,some (((B.kind 0).childEnumeration _ c).val))=(_,some i.val)
    rw [Equiv.apply_symm_apply]
    rfl
  · let c := ((B.kind (Fin.last B.length)).childEnumeration (B.kind (Fin.last B.length)).output).symm
      (finCongr ((cutPort_arity A q B).trans (output_arity A q B).symm) i)
    apply Finset.mem_map.mpr
    refine ⟨B.origStripSide (B.outputStrip c),(B.mem_stripFinset _ _).mpr (B.outputContact_cycle c),?_⟩
    apply sideNumber_injective
    change sideNumber (A.toWiring.sumSides B.doubleWiring (.inr (B.origStripSide (B.outputStrip c))))=_
    rw [A.toWiring.sumSides_number_right]
    have h := B.outputContact_number c
    have hh := congrArg (fun x => (sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) true (.inr x.1),x.2)) h
    refine hh.trans ?_
    change (_,some (((B.kind (Fin.last B.length)).childEnumeration _ c).val))=(_,some i.val)
    rw [Equiv.apply_symm_apply]
    rfl
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft

namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
noncomputable abbrev contacts := (base A q B).tripleContacts (cutPort A q B)
noncomputable abbrev oldContact := (base A q B).tripleOld (cutPort A q B)
noncomputable abbrev newContact := (base A q B).tripleNew (cutPort A q B) (shortPort A q B false)
  (shortPort A q B true) (shortPort_arity A q B false) (shortPort_arity A q B true)
noncomputable abbrev childNext := (base A q B).boundaryPerm *
  (base A q B).childSurgery (graftPerm A B.doublePatch q) (graft_arity A q B)
noncomputable def secondaryCircle (s : Finset (Side S arity)) :=
  attachedCircleOn (s.map (oldEmbedding A q B)) (oldContact A q B) (shortCycle A q B) (contacts A q B)
lemma oldContact_eq (z) : oldContact A q B z=
    oldEmbedding A q B ⟨q,some (finCongr (cutPort_arity A q B) z.1)⟩ := by
  apply sideNumber_injective
  change (_,some z.1.val)=sideNumber (A.toWiring.sumSides B.doubleWiring (.inl _))
  rw [A.toWiring.sumSides_number_left]
  exact (congrArg (fun w => (sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) true (.inl w.1),w.2))
    (A.wiringSides_number ⟨q,some (finCongr (cutPort_arity A q B) z.1)⟩)).symm
lemma childNext_eq_family : childNext A q B=
    preSpliceFamily (base A q B).boundaryPerm (oldContact A q B) (newContact A q B) (contacts A q B) := by
  have he := (base A q B).triple_preSplice (cutPort A q B) (shortPort A q B false)
    (shortPort A q B true) (cutPort_ne_short A q B false) (cutPort_ne_short A q B true)
    (shortPort_arity A q B false) (shortPort_arity A q B true) (base A q B).boundaryPerm
    (fun s => by
      calc
        _ = (base A q B).seamArity ((graftPerm A B.doublePatch q) s) := by
          congr 1
          exact congrArg (fun C : Equiv.Perm _ => C s)
            ((congrArg₂ (fun x y : Equiv.Perm _ => x*y) (swap_irrel _ _ _ _) (swap_irrel _ _ _ _)).trans
              (graftPerm_swaps A B.doublePatch q).symm)
        _ = _ := graft_arity A q B s)
  refine Eq.trans ?_ he
  unfold childNext
  congr 2
  exact (graftPerm_swaps A B.doublePatch q).trans
    (congrArg₂ (fun x y : Equiv.Perm _ => x*y) (swap_irrel _ _ _ _) (swap_irrel _ _ _ _))
lemma oldContact_not_shortCycle (i j) : oldContact A q B i∉shortCycle A q B j := by
  rw [oldContact_eq]
  intro h
  obtain ⟨a,ha,he⟩ := Finset.mem_map.mp h
  exact old_band_ne A q B _ a he.symm
lemma oldCircle_short_disjoint (s : Finset (Side S arity)) (j) :
    Disjoint (s.map (oldEmbedding A q B)) (shortCycle A q B j) :=
  old_band_disjoint A q B _ _
lemma actual_child_circle {G : Type*} [Group G]
    (s : Finset (Side S arity))
    (hs : A.vertexAssembly.corners.boundaryNext.IsCycleOn (s : Set (Side S arity)))
    (hinj : Function.Injective B.shortRoot)
    (u : Side (base A q B).Seam (base A q B).seamArity → G)
    (hu : ∀ j,∀ a∈shortCycle A q B j,u a=1) :
    (childNext A q B).IsCycleOn (secondaryCircle A q B s : Set _) ∧
    ∀ a∈s,cycleWord (childNext A q B) u (oldEmbedding A q B a) (secondaryCircle A q B s).card=
      cycleWord A.vertexAssembly.corners.boundaryNext (u ∘ oldEmbedding A q B) a s.card := by
  rw [childNext_eq_family]
  have hc := preSpliceFamily_cycleOn (base A q B).boundaryPerm (s.map (oldEmbedding A q B))
    (oldContact A q B) (newContact A q B) (shortCycle A q B) (contacts A q B)
    (base_old_cycle A q B s hs) (fun j _=>shortCycle_cycle A q B j)
    (fun j _=>tripleNew_mem_shortCycle A q B j) (fun j _=>oldCircle_short_disjoint A q B s j)
    (fun i _ j _=>oldContact_not_shortCycle A q B i j)
    ((List.pairwise_iff_getElem).mpr (by
      intro i j hi hj hij
      apply shortCycles_disjoint A q B hinj
      exact List.Nodup.getElem_inj_iff ((base A q B).tripleContacts_nodup (cutPort A q B)) |>.not.mpr (Nat.ne_of_lt hij)))
    u (fun j _=>hu j)
  refine ⟨hc.1,?_⟩
  intro a ha
  change cycleWord _ _ _ (attachedCircleOn _ _ _ _).card=_
  rw [hc.2 _ (Finset.mem_map.mpr ⟨a,ha,rfl⟩),Finset.card_map]
  exact embedding_cycleWord _ _ _ (base_old_next A q B) u a s.card
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
variable {α ι : Type}
lemma attachedCircleOn_all (s : Finset α) (x : ι → α) (t : ι → Finset α) (is : List ι)
    (P : α → Prop) (hs : ∀ a∈s,P a) (ht : ∀ i∈is,∀ a∈t i,P a) :
    ∀ a∈attachedCircleOn s x t is,P a := by
  induction is generalizing s with
  | nil => exact hs
  | cons i is ih =>
    apply ih
    · intro a ha
      split_ifs at ha with h
      · rcases Finset.mem_union.mp ha with ha|ha
        · exact hs a ha
        · exact ht i List.mem_cons_self a ha
      · exact hs a ha
    · exact fun j hj => ht j (List.mem_cons_of_mem i hj)
end IntegralCharacterVarieties.BoundarySurgery
namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
lemma oldEmbedding_parent : oldEmbedding A q B ⟨q,none⟩=⟨cutPort A q B,none⟩ := by
  apply sideNumber_injective
  change sideNumber (A.toWiring.sumSides B.doubleWiring (.inl (A.wiringSides ⟨q,none⟩)))=_
  rw [A.toWiring.sumSides_number_left]
  exact congrArg (fun x => (sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) true (.inl x.1),x.2))
    (A.wiringSides_number ⟨q,none⟩)
lemma bandEmbedding_input_parent : bandEmbedding A q B (B.origPrincipal 0)=⟨shortPort A q B false,none⟩ := by
  apply sideNumber_injective
  change sideNumber (A.toWiring.sumSides B.doubleWiring (.inr (B.origPrincipal 0)))=_
  rw [A.toWiring.sumSides_number_right]
  have h : sideNumber (B.origPrincipal 0)=(B.doublePatch.plus (.inr false),none) := by
    rw [RealizedBand.origPrincipal,B.doubleWiring.sideOf_number]
    change ((B.doubleWiring.endOf (B.doublePatch.plus (.inr false)).val).1,none)=_
    rw [B.doubleWiring.endOf_positive]
  exact congrArg (fun x => (sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) true (.inr x.1),x.2)) h
lemma bandEmbedding_output_parent : bandEmbedding A q B (B.mirrorPrincipal (Fin.last B.length))=
    ⟨shortPort A q B true,none⟩ := by
  apply sideNumber_injective
  change sideNumber (A.toWiring.sumSides B.doubleWiring (.inr (B.mirrorPrincipal (Fin.last B.length))))=_
  rw [A.toWiring.sumSides_number_right]
  have h : sideNumber (B.mirrorPrincipal (Fin.last B.length))=(B.doublePatch.plus (.inr true),none) := by
    rw [RealizedBand.mirrorPrincipal,B.doubleWiring.sideOf_number]
    change ((B.doubleWiring.endOf (B.doublePatch.plus (.inr true)).val).1,none)=_
    rw [B.doubleWiring.endOf_positive]
  exact congrArg (fun x => (sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) true (.inr x.1),x.2)) h
lemma graftPerm_away (s : (base A q B).Seam) (hq : s≠cutPort A q B)
    (hf : s≠shortPort A q B false) (ht : s≠shortPort A q B true) :
    graftPerm A B.doublePatch q s=s := by
  rw [graftPerm_swaps,Equiv.Perm.mul_apply]
  simp only [cutPort,shortPort] at hq hf ht
  simp only [Equiv.swap_apply_def,if_neg hq,if_neg ht,if_neg hf]
lemma parentSurgery_away (a : Side (base A q B).Seam (base A q B).seamArity)
    (hq : a≠⟨cutPort A q B,none⟩) (hf : a≠⟨shortPort A q B false,none⟩)
    (ht : a≠⟨shortPort A q B true,none⟩) :
    (base A q B).parentSurgery (graftPerm A B.doublePatch q) a=a := by
  apply PortWiring.parentSurgery_fixed
  intro ha
  have hea : a=⟨a.1,none⟩ := Sigma.ext rfl (heq_of_eq ha)
  apply graftPerm_away A q B
  · intro he
    exact hq (hea.trans
      (congrArg (fun s => (⟨s,none⟩ : Side (base A q B).Seam (base A q B).seamArity)) he))
  · intro he
    exact hf (hea.trans
      (congrArg (fun s => (⟨s,none⟩ : Side (base A q B).Seam (base A q B).seamArity)) he))
  · intro he
    exact ht (hea.trans
      (congrArg (fun s => (⟨s,none⟩ : Side (base A q B).Seam (base A q B).seamArity)) he))
lemma old_parentSurgery_away (a : Side S arity) (ha : a≠⟨q,none⟩) :
    (base A q B).parentSurgery (graftPerm A B.doublePatch q) (oldEmbedding A q B a)=oldEmbedding A q B a := by
  apply parentSurgery_away A q B
  · rw [←oldEmbedding_parent]
    exact fun h => ha ((oldEmbedding A q B).injective h)
  · rw [←bandEmbedding_input_parent]
    exact old_band_ne A q B _ _
  · rw [←bandEmbedding_output_parent]
    exact old_band_ne A q B _ _
lemma strip_parentSurgery_away (j) (a) (ha : a∈shortCycle A q B j) :
    (base A q B).parentSurgery (graftPerm A B.doublePatch q) a=a := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
  have hr := (B.mem_stripFinset _ _).mp hb
  apply parentSurgery_away A q B
  · rw [←oldEmbedding_parent]
    exact fun h => old_band_ne A q B _ _ h.symm
  · rw [←bandEmbedding_input_parent]
    intro he
    have hh := (bandEmbedding A q B).injective he
    subst b
    have hn := (B.sideStripRoot_eq_some_iff _ _).mpr hr
    rw [B.sideStripRoot_origPrincipal] at hn
    cases hn
  · rw [←bandEmbedding_output_parent]
    intro he
    have hh := (bandEmbedding A q B).injective he
    subst b
    have hn := (B.sideStripRoot_eq_some_iff _ _).mpr hr
    rw [B.sideStripRoot_mirrorPrincipal] at hn
    cases hn
lemma secondary_parentSurgery_away (s : Finset (Side S arity)) (hq : (⟨q,none⟩ : Side S arity)∉s)
    (a) (ha : a∈secondaryCircle A q B s) :
    (base A q B).parentSurgery (graftPerm A B.doublePatch q) a=a := by
  apply attachedCircleOn_all _ _ _ _
    (fun a => (base A q B).parentSurgery (graftPerm A B.doublePatch q) a=a) ?_ ?_ a ha
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hb
    exact old_parentSurgery_away A q B c (fun he => hq (he ▸ hc))
  · exact fun j _ => strip_parentSurgery_away A q B j
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
variable {α ι : Type}
lemma attachedCircleOn_subset (s : Finset α) (x : ι → α) (t : ι → Finset α) (is : List ι) :
    s⊆attachedCircleOn s x t is := by
  induction is generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons i is ih =>
    change s⊆attachedCircleOn (if x i∈s then s∪t i else s) x t is
    refine Finset.Subset.trans ?_ (ih _)
    split_ifs
    · exact Finset.subset_union_left
    · exact Finset.Subset.refl _
end IntegralCharacterVarieties.BoundarySurgery
namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
/-- Full ACTUAL three-port rewiring, not merely its child-side cyclic template:
every old circle away from the cut parent remains one cycle, and its based
noncommutative word is unchanged after inserting both strips at every contact. -/
theorem actual_secondary_circle {G : Type*} [Group G]
    (s : Finset (Side S arity))
    (hs : A.vertexAssembly.corners.boundaryNext.IsCycleOn (s : Set (Side S arity)))
    (hq : (⟨q,none⟩ : Side S arity)∉s)
    (hinj : Function.Injective B.shortRoot)
    (u : Side (base A q B).Seam (base A q B).seamArity → G)
    (hu : ∀ j,∀ a∈shortCycle A q B j,u a=1) :
    (next A q B).IsCycleOn (secondaryCircle A q B s : Set (Side (base A q B).Seam (base A q B).seamArity)) ∧
    ∀ a∈s,cycleWord (next A q B) u (oldEmbedding A q B a) (secondaryCircle A q B s).card=
      cycleWord A.vertexAssembly.corners.boundaryNext (u ∘ oldEmbedding A q B) a s.card := by
  have hc := actual_child_circle A q B s hs hinj u hu
  have he : Set.EqOn (next A q B) (childNext A q B) (secondaryCircle A q B s : Set (Side (base A q B).Seam (base A q B).seamArity)) := by
    intro a ha
    exact (next_base A q B a).trans
      (secondary_parentSurgery_away A q B s hq _ (hc.1.1.mapsTo ha))
  refine ⟨isCycleOn_eqOn hc.1 he,?_⟩
  intro a ha
  have ham : oldEmbedding A q B a∈secondaryCircle A q B s :=
    attachedCircleOn_subset _ _ _ _ (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
  exact (cycleWord_eqOn hc.1.1.mapsTo he u ham _).trans (hc.2 a ha)
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
variable {α ι : Type}
lemma preSpliceFamily_at_away (N : Equiv.Perm α) (x y : ι → α) (is : List ι) (a : α)
    (hx : ∀ i∈is,a≠x i) (hy : ∀ i∈is,a≠y i) :
    preSpliceFamily N x y is a=N a := by
  induction is generalizing N with
  | nil => rfl
  | cons i is ih =>
    rw [preSpliceFamily,ih (N*Equiv.swap (x i) (y i))
      (fun j hj => hx j (List.mem_cons_of_mem i hj))
      (fun j hj => hy j (List.mem_cons_of_mem i hj))]
    exact congrArg N (Equiv.swap_apply_of_ne_of_ne (hx i List.mem_cons_self) (hy i List.mem_cons_self))
end IntegralCharacterVarieties.BoundarySurgery
namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))

lemma anyStrip_parentSurgery_away (r : B.StripRoot)
    (b : Side B.doubleWiring.Seam B.doubleWiring.seamArity) (hb : b∈B.stripCycle r.val) :
    (base A q B).parentSurgery (graftPerm A B.doublePatch q) (bandEmbedding A q B b)=bandEmbedding A q B b := by
  apply parentSurgery_away A q B
  · rw [←oldEmbedding_parent]
    exact fun h => old_band_ne A q B _ _ h.symm
  · rw [←bandEmbedding_input_parent]
    intro he
    have hh := (bandEmbedding A q B).injective he
    subst b
    have hn := (B.sideStripRoot_eq_some_iff _ _).mpr hb
    rw [B.sideStripRoot_origPrincipal] at hn
    cases hn
  · rw [←bandEmbedding_output_parent]
    intro he
    have hh := (bandEmbedding A q B).injective he
    subst b
    have hn := (B.sideStripRoot_eq_some_iff _ _).mpr hb
    rw [B.sideStripRoot_mirrorPrincipal] at hn
    cases hn

lemma freshStrip_newContact_ne (r : B.FreshStrip)
    (b : Side B.doubleWiring.Seam B.doubleWiring.seamArity) (hb : b∈B.stripCycle r.val.val) (j) :
    bandEmbedding A q B b≠newContact A q B j := by
  intro he
  have hh := tripleNew_mem_shortCycle A q B j
  change newContact A q B j ∈ shortCycle A q B j at hh
  rw [←he] at hh
  obtain ⟨c,hc,hcb⟩ := Finset.mem_map.mp hh
  have hcb' := (bandEmbedding A q B).injective hcb
  subst c
  have hx := (B.mem_stripFinset _ _).mp hc
  have hy := (B.sideStripRoot_eq_some_iff _ _).mpr hx
  have hz := (B.sideStripRoot_eq_some_iff _ _).mpr hb
  exact r.property ⟨shortChildAt A q B j,Option.some.inj (hy.symm.trans hz)⟩

lemma next_freshStrip (r : B.FreshStrip)
    (b : Side B.doubleWiring.Seam B.doubleWiring.seamArity) (hb : b∈B.stripCycle r.val.val) :
    next A q B (bandEmbedding A q B b)=bandEmbedding A q B (B.doubleWiring.boundaryPerm b) := by
  have hc : childNext A q B (bandEmbedding A q B b)=(base A q B).boundaryPerm (bandEmbedding A q B b) := by
    rw [childNext_eq_family]
    apply preSpliceFamily_at_away
    · intro j hj
      rw [oldContact_eq]
      exact fun h => old_band_ne A q B _ _ h.symm
    · intro j hj
      exact freshStrip_newContact_ne A q B r b hb j
  have hn := next_base A q B (bandEmbedding A q B b)
  change next A q B (bandEmbedding A q B b)=
    (base A q B).parentSurgery (graftPerm A B.doublePatch q)
      (childNext A q B (bandEmbedding A q B b)) at hn
  rw [hc,base_band_next] at hn
  refine hn.trans (anyStrip_parentSurgery_away A q B r.val _ ?_)
  exact B.stripCycle_next r.val.val hb

/-- Each untouched connected strip is STILL its literal single boundary
circle after all three-port sewings. No phantom fresh facet or additional
boundary component is inferred merely from ranks. -/
theorem freshStrip_actual_circle (r : B.FreshStrip) :
    (next A q B).IsCycleOn
      ((B.stripFinset r.val.val).map (bandEmbedding A q B) : Set (Side (base A q B).Seam (base A q B).seamArity)) := by
  have hs := base_band_cycle A q B (B.stripFinset r.val.val) (B.stripFinset_cycle r.val.val)
  apply isCycleOn_eqOn hs
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
  exact (next_freshStrip A q B r b ((B.mem_stripFinset _ _).mp hb)).trans
    (base_band_next A q B b).symm
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
variable {α ι : Type}
lemma attachedCircleOn_contact_subset (s : Finset α) (x : ι → α) (t : ι → Finset α)
    (is : List ι) {j : ι} (hj : j∈is) (hx : x j∈s) :
    t j⊆attachedCircleOn s x t is := by
  induction is generalizing s with
  | nil => cases hj
  | cons i is ih =>
    rcases List.mem_cons.mp hj with rfl|hj
    · simp only [attachedCircleOn,if_pos hx]
      exact Finset.Subset.trans Finset.subset_union_right (attachedCircleOn_subset _ _ _ _)
    · apply ih _ hj
      split_ifs
      · exact Finset.mem_union_left _ hx
      · exact hx
end IntegralCharacterVarieties.BoundarySurgery
namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
lemma shortChildAt_surjective : Function.Surjective (shortChildAt A q B) := by
  intro c
  cases c with
  | inl c =>
    refine ⟨⟨(finCongr ((cutPort_arity A q B).trans (input_arity A q B).symm)).symm
      ((B.kind 0).childEnumeration (B.kind 0).input c),false⟩,?_⟩
    simp only [shortChildAt,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  | inr c =>
    refine ⟨⟨(finCongr ((cutPort_arity A q B).trans (output_arity A q B).symm)).symm
      ((B.kind (Fin.last B.length)).childEnumeration (B.kind (Fin.last B.length)).output c),true⟩,?_⟩
    simp only [shortChildAt,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
lemma mem_contacts (j) : j∈contacts A q B := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [contacts,PortWiring.tripleContacts]

/-- Exhaustion is on literal sides of the actual graft wiring. In particular,
an untouched strip is assigned its connected root, not a colour-label guess. -/
theorem literal_germ_exhaustion (a : Side (base A q B).Seam (base A q B).seamArity) :
    (∃ x : Side S arity,a=oldEmbedding A q B x) ∨
    (∃ v,a=bandEmbedding A q B (B.origPrincipal v)) ∨
    (∃ v,a=bandEmbedding A q B (B.mirrorPrincipal v)) ∨
    (∃ j,a∈shortCycle A q B j) ∨
    (∃ r : B.FreshStrip,a∈(B.stripFinset r.val.val).map (bandEmbedding A q B)) := by
  obtain ⟨c,rfl⟩ := (A.toWiring.sumSides B.doubleWiring).surjective a
  cases c with
  | inl c =>
    obtain ⟨x,rfl⟩ := A.wiringSides.surjective c
    exact Or.inl ⟨x,rfl⟩
  | inr c =>
    rcases B.double_side_exhaustive c with ⟨v,rfl⟩|⟨v,rfl⟩|⟨x,hx⟩
    · exact Or.inr (Or.inl ⟨v,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v,rfl⟩))
    · let r : B.StripRoot := ⟨B.stripForest.root x,B.stripForest.root_external x⟩
      have hc : c∈B.stripCycle r.val := by
        rcases hx with rfl|rfl
        · exact B.stripCycle_mem_orig x
        · exact B.stripCycle_mem_mirror x
      by_cases hr : ∃ z,B.shortRoot z=r
      · obtain ⟨z,hz⟩ := hr
        obtain ⟨j,rfl⟩ := shortChildAt_surjective A q B z
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
        refine ⟨j,Finset.mem_map.mpr ⟨c,?_,rfl⟩⟩
        rw [hz]
        exact (B.mem_stripFinset _ _).mpr hc
      · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
        exact ⟨⟨r,hr⟩,Finset.mem_map.mpr ⟨c,(B.mem_stripFinset _ _).mpr hc,rfl⟩⟩

lemma shortCycle_in_secondary (s : Finset (Side S arity)) (j)
    (hj : (⟨q,some (finCongr (cutPort_arity A q B) j.1)⟩ : Side S arity)∈s) :
    shortCycle A q B j⊆secondaryCircle A q B s := by
  apply attachedCircleOn_contact_subset _ _ _ _ (mem_contacts A q B j)
  rw [oldContact_eq]
  exact Finset.mem_map.mpr ⟨_,hj,rfl⟩
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
open Equiv Equiv.Perm
variable {α : Type} (N : Equiv.Perm α) {n : ℕ} (e : Fin (n+1) → α)
    (he : ∀ i,N (e i)=e (finRotate (n+1) i))
include he in
lemma pow_cycleEntry (k : ℕ) (hk : k<n+1) :
    (N^k) (e 0)=e ⟨k,hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply,ih (by omega),he,finRotate_of_lt (by omega)]

include he in
lemma isCycleOn_range : N.IsCycleOn (Set.range e) := by
  refine ⟨⟨?_,N.injective.injOn,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,(he i).symm⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨e ((finRotate (n+1)).symm i),⟨_,rfl⟩,by rw [he,Equiv.apply_symm_apply]⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    have hi : N.SameCycle (e 0) (e i) := ⟨(i.val : ℤ),by simpa using pow_cycleEntry N e he i.val i.isLt⟩
    have hj : N.SameCycle (e 0) (e j) := ⟨(j.val : ℤ),by simpa using pow_cycleEntry N e he j.val j.isLt⟩
    exact hi.symm.trans hj
end IntegralCharacterVarieties.BoundarySurgery
namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))

/-- Actual positive traversal of the new principal circle of the graft. -/
noncomputable def mirrorEntry (i : Fin (B.length+1)) := mirrorSide A q B i.rev

lemma mirrorEntry_next (i : Fin (B.length+1)) :
    next A q B (mirrorEntry A q B i)=mirrorEntry A q B (finRotate (B.length+1) i) := by
  unfold mirrorEntry
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.rev_last,finRotate_last,Fin.rev_zero,next_mirror_zero]
  · rw [Fin.rev_castSucc,next_mirror]
    have hr : finRotate (B.length+1) j.castSucc=j.succ := finRotate_of_lt j.isLt
    rw [hr,Fin.rev_succ]

/-- The literal mirror sides form exactly one boundary orbit. No independent
cyclic template, no parent germ exhaustion assumption. -/
lemma mirror_isCycle : (next A q B).IsCycleOn (Set.range (mirrorEntry A q B)) :=
  BoundarySurgery.isCycleOn_range (next A q B) (mirrorEntry A q B) (mirrorEntry_next A q B)
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
open Equiv Equiv.Perm
variable {α β : Type} {G : Type*} [Group G]
    (N : Equiv.Perm α) (Z : Equiv.Perm β) (s : Finset α) (q : α)
    (hs : N.IsCycleOn (s : Set α)) (hq : q∈s)
    (f : α → β) {k : ℕ} (c : Fin (k+1) → β)
    (hold : ∀ a∈s,Z (f a)=if N a=q then c 0 else f (N a))
    (hstep : ∀ j : Fin k,Z (c j.castSucc)=c j.succ)
    (hlast : Z (c (Fin.last k))=f q)
include hs hq hold in
lemma chain_pow_old (j : ℕ) (hj : j < s.card) : (Z^j) (f q)=f ((N^j) q) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',mul_apply,ih (by omega),hold ((N^j) q) (hs.1.mapsTo.iterate j hq)]
    have hne : N ((N^j) q)≠q := by
      rw [←mul_apply,←pow_succ']
      intro he
      have hd := (hs.pow_apply_eq hq).mp he
      exact (Nat.le_of_dvd (by omega) hd).not_gt hj
    rw [if_neg hne,pow_succ',mul_apply]

include hs hq hold in
lemma chain_pow_old_card : (Z^s.card) (f q)=c 0 := by
  have hp : 0 < s.card := Finset.card_pos.mpr ⟨q,hq⟩
  have hn : s.card=s.card-1+1 := by omega
  rw [hn,pow_succ',mul_apply,chain_pow_old N Z s q hs hq f c hold _ (by omega),
    hold ((N^(s.card-1)) q) (hs.1.mapsTo.iterate (s.card-1) hq)]
  have hret : N ((N^(s.card-1)) q)=q := by
    rw [←mul_apply,←pow_succ',←hn]
    exact hs.pow_card_apply hq
  rw [if_pos hret]

include hstep in
lemma chain_pow_new (j : ℕ) (hj : j<k+1) : (Z^j) (c 0)=c ⟨j,hj⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',mul_apply,ih (by omega)]
    exact hstep ⟨j,by omega⟩

include hs hq hold hstep hlast in
/-- Full circuit exhaustion for the inserted chain, not just a rank or Euler
characteristic count. -/
lemma chain_isCycle : Z.IsCycleOn (f '' (s : Set α) ∪ Set.range c) := by
  have holdcycle : ∀ a∈s,Z.SameCycle (f q) (f a) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := hs.exists_pow_eq hq ha
    exact ⟨(j : ℤ),by simpa using chain_pow_old N Z s q hs hq f c hold j hj⟩
  have hnewcycle : ∀ i,Z.SameCycle (f q) (c i) := by
    intro i
    refine ⟨((i.val+s.card : ℕ) : ℤ),?_⟩
    rw [zpow_natCast,pow_add,mul_apply,chain_pow_old_card N Z s q hs hq f c hold]
    exact chain_pow_new Z c hstep i.val i.isLt
  refine ⟨⟨?_,Z.injective.injOn,?_⟩,?_⟩
  · rintro b (⟨a,ha,rfl⟩|⟨i,rfl⟩)
    · rw [hold a ha]
      split_ifs
      · exact Or.inr ⟨_,rfl⟩
      · exact Or.inl ⟨_,hs.1.mapsTo ha,rfl⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hlast]
        exact Or.inl ⟨_,hq,rfl⟩
      · rw [hstep]
        exact Or.inr ⟨_,rfl⟩
  · rintro b (⟨a,ha,rfl⟩|⟨i,rfl⟩)
    · by_cases he : a=q
      · subst a
        exact ⟨c (Fin.last k),Or.inr ⟨_,rfl⟩,hlast⟩
      · have hm : N.symm a∈s := (hs.apply_mem_iff).mp (by simpa using ha)
        refine ⟨f (N.symm a),Or.inl ⟨_,hm,rfl⟩,?_⟩
        rw [hold _ hm,Equiv.apply_symm_apply,if_neg he]
    · refine Fin.cases ?_ (fun j => ?_) i
      · have hm : N.symm q∈s := (hs.apply_mem_iff).mp (by simpa using hq)
        refine ⟨f (N.symm q),Or.inl ⟨_,hm,rfl⟩,?_⟩
        rw [hold _ hm,Equiv.apply_symm_apply,if_pos rfl]
      · exact ⟨c j.castSucc,Or.inr ⟨_,rfl⟩,hstep j⟩
  · intro a ha b hb
    have hca : Z.SameCycle (f q) a := by
      rcases ha with ⟨a,ha,rfl⟩|⟨i,rfl⟩
      · exact holdcycle a ha
      · exact hnewcycle i
    have hcb : Z.SameCycle (f q) b := by
      rcases hb with ⟨b,hb,rfl⟩|⟨i,rfl⟩
      · exact holdcycle b hb
      · exact hnewcycle i
    exact hca.symm.trans hcb

end IntegralCharacterVarieties.BoundarySurgery

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable Equiv Equiv.Perm
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
    (s : Finset (Side S arity))
    (hs : A.vertexAssembly.corners.boundaryNext.IsCycleOn (s : Set (Side S arity)))
    (hq : (⟨q,none⟩ : Side S arity)∈s)
    (hno : ∀ z i,A.facet ⟨z,some i⟩≠A.facet ⟨q,none⟩)

include hs hq hno in
lemma oldPrincipal_parent (a : Side S arity) (ha : a∈s) : a.2=none := by
  have hf (j : ℕ) : A.facet ((A.vertexAssembly.corners.boundaryNext^j) ⟨q,none⟩)=A.facet ⟨q,none⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',mul_apply]
      change A.vertexAssembly.corners.facet _=A.facet ⟨q,none⟩
      rw [A.vertexAssembly.corners.boundaryNext_facet]
      exact ih
  obtain ⟨j,hj,he⟩ := hs.exists_pow_eq hq ha
  have hc : A.facet a=A.facet ⟨q,none⟩ := he ▸ hf j
  rcases a with ⟨z,c⟩
  cases c with
  | none => rfl
  | some i => exact False.elim (hno z i hc)

include hs hq hno in
lemma next_oldPrincipal (a : Side S arity) (ha : a∈s) :
    next A q B (oldSide A q B a.1)=
      if A.vertexAssembly.corners.boundaryNext a=⟨q,none⟩ then originalSide A q B 0
      else oldSide A q B (A.vertexAssembly.corners.boundaryNext a).1 := by
  have ha0 := oldPrincipal_parent A q s hs hq hno a ha
  have hb0 := oldPrincipal_parent A q s hs hq hno (A.vertexAssembly.corners.boundaryNext a) (hs.1.mapsTo ha)
  rcases a with ⟨z,c⟩
  dsimp only at ha0
  subst c
  generalize hb : A.vertexAssembly.corners.boundaryNext (⟨z,none⟩ : Side S arity)=b at hb0 ⊢
  rcases b with ⟨w,c⟩
  dsimp only at hb0
  subst c
  by_cases he : w=q
  · subst w
    simpa only [if_pos rfl,ite_true, if_true] using next_old_cut A q B z hb
  · have hn : (⟨w,none⟩ : Side S arity)≠⟨q,none⟩ := fun h => he (congrArg Sigma.fst h)
    simpa only [if_neg hn] using next_old_not_cut A q B z w he hb

include hs hq hno in
/-- The selected actual old circuit acquires precisely the original band side;
all its old occurrences remain separate. The mirror circle is a different
literal orbit, proved separately by mirror_isCycle. -/
lemma principalChain_isCycle : (next A q B).IsCycleOn
    ((fun a : Side S arity => oldSide A q B a.1) '' (s : Set (Side S arity)) ∪
      Set.range (originalSide A q B)) := by
  classical
  apply BoundarySurgery.chain_isCycle A.vertexAssembly.corners.boundaryNext (next A q B) s
    ⟨q,none⟩ hs hq (fun a => oldSide A q B a.1)
    (c:=originalSide A q B)
  · intro a ha
    by_cases h : A.vertexAssembly.corners.boundaryNext a=⟨q,none⟩
    · simpa only [if_pos h] using next_oldPrincipal A q B s hs hq hno a ha
    · simpa only [if_neg h] using next_oldPrincipal A q B s hs hq hno a ha
  · exact next_original A q B
  · exact next_original_last A q B

end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_SplitFlags
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[simp] lemma linearEquiv_congr_apply (e : α ≃ β) (x : α → R) (j : β) :
    (congr (R:=R) e).linearEquiv x j = x (e.symm j) := by
  change ∑ i, ((1 : Matrix β β R) j (e i)) * x i = _
  have he (i : α) : (j=e i) ↔ (i=e.symm j) := by
    constructor
    · intro h; rw [h,e.symm_apply_apply]
    · intro h; rw [h,e.apply_symm_apply]
  simp [Matrix.one_apply,he]

@[simp] lemma linearEquiv_congr_symm_apply (e : α ≃ β) (x : β → R) (j : α) :
    (congr (R:=R) e).linearEquiv.symm x j = x (e j) := by
  change ∑ i, ((1 : Matrix β β R) (e j) i) * x i = _
  simp [Matrix.one_apply]

@[simp] lemma linearEquiv_trans_apply (f : MatrixIso R α β) (g : MatrixIso R β γ)
    (x : α → R) : (f.trans g).linearEquiv x=g.linearEquiv (f.linearEquiv x) := by
  change (g.val*f.val)*ᵥ x=g.val*ᵥ (f.val*ᵥ x)
  exact (Matrix.mulVec_mulVec _ _ _).symm

@[simp] lemma linearEquiv_trans_symm_apply (f : MatrixIso R α β) (g : MatrixIso R β γ)
    (x : γ → R) :
    (f.trans g).linearEquiv.symm x=f.linearEquiv.symm (g.linearEquiv.symm x) := by
  change (f.inv*g.inv)*ᵥ x=f.inv*ᵥ (g.inv*ᵥ x)
  exact (Matrix.mulVec_mulVec _ _ _).symm

end IntegralCharacterVarieties.MatrixIso

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
variable {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']

@[simp] theorem linearEquiv_reindex (f : MatrixIso R α β) (a : α' ≃ α) (b : β' ≃ β)
    (x : α' → R) (j : β') :
    (f.reindex a b).linearEquiv x j=f.linearEquiv (fun i => x (a.symm i)) (b j) := by
  change (∑ i, f.val (b j) (a i)*x i)=∑ i,f.val (b j) i*x (a.symm i)
  rw [←a.sum_comp]
  simp only [Equiv.symm_apply_apply]

@[simp] theorem linearEquiv_sum_inl (f : MatrixIso R α β) (g : MatrixIso R α' β')
    (x : α ⊕ α' → R) (j : β) :
    (f.sum g).linearEquiv x (.inl j)=f.linearEquiv (fun i => x (.inl i)) j := by
  change ∑ i, (Matrix.fromBlocks f.val 0 0 g.val) (.inl j) i*x i=_
  rw [Fintype.sum_sum_type]
  simp [Matrix.fromBlocks,MatrixIso.linearEquiv,Matrix.toLin'_apply,Matrix.mulVec,dotProduct]

@[simp] theorem linearEquiv_sum_inr (f : MatrixIso R α β) (g : MatrixIso R α' β')
    (x : α ⊕ α' → R) (j : β') :
    (f.sum g).linearEquiv x (.inr j)=g.linearEquiv (fun i => x (.inr i)) j := by
  change ∑ i, (Matrix.fromBlocks f.val 0 0 g.val) (.inr j) i*x i=_
  rw [Fintype.sum_sum_type]
  simp [Matrix.fromBlocks,MatrixIso.linearEquiv,Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_BoundaryFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[simp] theorem trans_symm_self (x : MatrixIso R α β) : x.trans x.symm=refl := by
  apply ext <;> simp only [trans,symm,refl,x.inv_val]
@[simp] theorem symm_trans_self (x : MatrixIso R α β) : x.symm.trans x=refl := by
  apply ext <;> simp only [trans,symm,refl,x.val_inv]
@[simp] theorem refl_trans (x : MatrixIso R α β) : (refl (R:=R)).trans x=x := by
  apply ext <;> simp only [trans,refl,Matrix.mul_one,Matrix.one_mul]
@[simp] theorem trans_refl (x : MatrixIso R α β) : x.trans refl=x := by
  apply ext <;> simp only [trans,refl,Matrix.mul_one,Matrix.one_mul]
@[simp] theorem reindex_symm_eq {α' β' : Type*} [Fintype α'] [Fintype β']
    (x : MatrixIso R α β) (a : α' ≃ α) (b : β' ≃ β) :
    (x.reindex a b).symm=x.symm.reindex b a := rfl

@[simp] theorem sum_trans {α' β' γ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    (x : MatrixIso R α β) (y : MatrixIso R β γ)
    (x' : MatrixIso R α' β') (y' : MatrixIso R β' γ') :
    (x.sum x').trans (y.sum y')=(x.trans y).sum (x'.trans y') := by
  apply ext <;> simp [trans,sum,Matrix.fromBlocks_multiply]

@[simp] theorem sum_symm {α' β' : Type*} [Fintype α'] [Fintype β']
    (x : MatrixIso R α β) (x' : MatrixIso R α' β') :
    (x.sum x').symm=x.symm.sum x'.symm := rfl

@[simp] theorem congr_gauge (e : α ≃ β) (w : MatrixIso R α α) :
    (congr (R:=R) e).trans (w.reindex e.symm e.symm)=w.trans (congr e) := by
  have he : ∀ (b : β) (a : α), b=e a ↔ a=e.symm b := by
    intro b a
    constructor
    · intro h; rw [h]; simp
    · intro h; rw [h]; simp
  apply ext <;> ext i j <;>
    simp only [trans,congr,reindex,refl,Matrix.mul_apply,Matrix.submatrix_apply,
      Equiv.coe_refl,Matrix.one_apply,ite_mul,mul_ite,
      one_mul,mul_one,zero_mul,mul_zero]
  all_goals
    simp only [id_eq,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true, if_true]
  · simp [he]
  · simp_rw [eq_comm,he]
    simp


end IntegralCharacterVarieties.MatrixIso

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

@[simp] theorem reindex_reindex_eq (x : MatrixIso R α β)
    (e : γ ≃ α) (f : δ ≃ β) {ε ζ : Type*} [Fintype ε] [Fintype ζ]
    (g : ε ≃ γ) (h : ζ ≃ δ) :
    (x.reindex e f).reindex g h=x.reindex (g.trans e) (h.trans f) := rfl

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_SurfaceSurgery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open MatrixExpression
variable {F S V R A : Type} {arity : S → ℕ}
  [CommRing R] [CommRing A] [Algebra R A]
variable (D : Diagram F S V arity) (P : D.Punctures R) (g : D.Solution P A)

/-- Equal-rank fibers may be based on different original facets. -/
def rebaseUnit {m n : ℕ} (h : m=n) :
    (Matrix (Fin m) (Fin m) A)ˣ ≃* (Matrix (Fin n) (Fin n) A)ˣ := by
  subst n
  exact MulEquiv.refl _

end IntegralCharacterVarieties.SurfacePresentation.Diagram

/- Exact oriented boundary surgery, retaining side occurrence labels. -/

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_BoundaryBands
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)

abbrev BoundaryCircle := (f : F) × Fin (D.boundaryCount f)

end IntegralCharacterVarieties.SurfacePresentation.Diagram

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_BandCycles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence
variable {F S V : Type} [Fintype S] {arity : S → ℕ} (D : Diagram F S V arity)

/-- The old boundary circle of an occurrence, read from the exhaustive boundarySide equivalence, not
inferred from its rank or its facet color. -/
def sideCircle (a : Side S arity) : D.BoundaryCircle :=
  ⟨(D.boundarySide.symm a).1,(D.boundarySide.symm a).2.1⟩

end IntegralCharacterVarieties.SurfacePresentation.Diagram

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_VertexGauge
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.coe_stripFinset _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.mem_stripFinset
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)

@[simp] theorem sideCircle_boundary (f : F) (b : Fin (D.boundaryCount f))
    (i : Fin (D.boundaryLength f b)) : D.sideCircle (D.boundarySide ⟨f,b,i⟩)=⟨f,b⟩ := by
  unfold sideCircle
  rw [D.boundarySide.symm_apply_apply]

lemma sideCircle_facet (a : Side S arity) : (D.sideCircle a).1=D.ports.facet a := by
  obtain ⟨⟨f,b,i⟩,rfl⟩ := D.boundarySide.surjective a
  rw [D.sideCircle_boundary]
  exact (D.boundaryFacet f b i).symm

@[simp] lemma sideCircle_next (a : Side S arity) :
    D.sideCircle (D.ports.vertexAssembly.corners.boundaryNext a)=D.sideCircle a := by
  obtain ⟨⟨f,b,i⟩,rfl⟩ := D.boundarySide.surjective a
  rw [D.boundaryNext,D.sideCircle_boundary,D.sideCircle_boundary]

@[simp] lemma sideCircle_prev (a : Side S arity) :
    D.sideCircle (D.ports.vertexAssembly.corners.boundaryNext.symm a)=D.sideCircle a := by
  have h := D.sideCircle_next (D.ports.vertexAssembly.corners.boundaryNext.symm a)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

variable {R : Type*} [CommRing R]

/-- A basis at each old boundary circle; repeated facet labels do not identify these independent
basing paths. -/
abbrev CircleBases := (B : D.BoundaryCircle) →
  MatrixIso R (Fin (D.rank B.1)) (Fin (D.rank B.1))

def sideBasis (G : D.CircleBases (R:=R)) (a : Side S arity) :
    MatrixIso R (Fin (D.rank (D.ports.facet a))) (Fin (D.rank (D.ports.facet a))) :=
  (G (D.sideCircle a)).reindex
    (finCongr (congrArg D.rank (D.sideCircle_facet a).symm))
    (finCongr (congrArg D.rank (D.sideCircle_facet a).symm))

end IntegralCharacterVarieties.SurfacePresentation.Diagram

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
open scoped Classical Matrix
variable {R : Type*} [CommRing R] {k : Kind} (d : LocalRanks k)

/-- Fiber bases compatible across every vertex corner. For a Diagram this property is derived from
bases on its boundary circles. -/
structure CoherentBases where
  basis : ∀ p c,MatrixIso R (Fin (d.rank p c)) (Fin (d.rank p c))
  corner : ∀ x : (p : k.table.Port) × Option (k.table.Child p),
    (basis (k.table.mate x).1 (k.table.mate x).2).reindex
      (d.cornerEquiv x) (d.cornerEquiv x)=basis x.1 x.2

namespace CoherentBases
variable {d} (G : d.CoherentBases (R:=R))

def columns (p : k.table.Port) : MatrixIso R (d.Columns p) (d.Columns p) :=
  MatrixIso.block (fun i => G.basis p (some i))

def reframe (f : ∀ p,MatrixIso R (d.Columns p) (d.Parent p)) :
    ∀ p,MatrixIso R (d.Columns p) (d.Parent p) :=
  fun p => ((G.columns p).symm.trans (f p)).trans (G.basis p none)
end CoherentBases
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_GeneratorGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R] {α : Type*} [Fintype α]

def toUnit [DecidableEq α] (x : MatrixIso R α α) : (Matrix α α R)ˣ where
  val := x.val
  inv := x.inv
  val_inv := by
    ext i j
    by_cases h : i=j <;> simpa [Matrix.one_apply,h] using congrFun (congrFun x.val_inv i) j
  inv_val := by
    ext i j
    by_cases h : i=j <;> simpa [Matrix.one_apply,h] using congrFun (congrFun x.inv_val i) j

variable [DecidableEq α]

@[simp] lemma unit_toUnit (x : MatrixIso R α α) : unit x.toUnit=x := by
  apply ext <;> rfl
@[simp] lemma toUnit_unit (x : (Matrix α α R)ˣ) : (unit x).toUnit=x := by
  apply Units.ext; rfl
@[simp] lemma unit_mul (x y : (Matrix α α R)ˣ) : unit (x*y)=(unit y).trans (unit x) := by
  apply ext <;> rfl
@[simp] lemma unit_inv (x : (Matrix α α R)ˣ) : unit x⁻¹=(unit x).symm := by
  apply ext <;> rfl
end IntegralCharacterVarieties.MatrixIso

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence MatrixExpression
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)
variable {R : Type*} [CommRing R]

/-- The whole ordered child fiber, retaining every old occurrence. -/
def seamColumnsBasis (G : D.CircleBases (R:=R)) (s : S) :
    MatrixIso R (Fin (D.seamDim s)) (Fin (D.seamDim s)) :=
  (MatrixIso.block (fun j => D.sideBasis G ⟨s,some j⟩)).reindex
    (blockIndex (D.childDim s)) (blockIndex (D.childDim s))

def seamParentBasis (G : D.CircleBases (R:=R)) (s : S) :
    MatrixIso R (Fin (D.seamDim s)) (Fin (D.seamDim s)) :=
  (D.sideBasis G ⟨s,none⟩).reindex (finCongr (D.seamRank s).symm)
    (finCongr (D.seamRank s).symm)

/-- These are the old generator coordinates in new boundary base frames: all side occurrences and
BOTH seam ends change together. -/
def gaugeGenerators (G : D.CircleBases (R:=R))
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) R)ˣ) :
    (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) R)ˣ
  | .side a => (((D.sideBasis G a).symm.trans (MatrixIso.unit (g (.side a)))).trans
      (D.sideBasis G a)).toUnit
  | .frame s b => (((D.seamColumnsBasis G s).symm.trans (MatrixIso.unit (g (.frame s b)))).trans
      (D.seamParentBasis G s)).toUnit
  | .handle f k b => g (.handle f k b)

end IntegralCharacterVarieties.SurfacePresentation.Diagram

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
open HomTransport
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[simp] theorem symm_symm_eq (x : MatrixIso R α β) : x.symm.symm=x := rfl
@[simp] theorem trans_symm_eq (x : MatrixIso R α β) (y : MatrixIso R β γ) :
    (x.trans y).symm=y.symm.trans x.symm := rfl

@[simp] lemma block_symm {I : Type*} [Fintype I] {a b : I → Type*}
    [∀ i,Fintype (a i)] [∀ i,Fintype (b i)]
    (x : ∀ i,MatrixIso R (a i) (b i)) : block (fun i => (x i).symm)=(block x).symm := rfl

@[simp] lemma unit_block {m : ℕ} (d : Fin m → ℕ)
    (x : (j : Fin m) → (Matrix (Fin (d j)) (Fin (d j)) R)ˣ) :
    unit (MatrixExpression.blockUnit d x)=
      (block (fun j => unit (x j))).reindex (MatrixExpression.blockIndex d)
        (MatrixExpression.blockIndex d) := by
  apply ext <;> ext i j <;> simp [unit,block,reindex,MatrixExpression.blockUnit,Matrix.blockDiagonal']

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_RefinedDiagram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Boundary orbits of the refined inverse-band diagram.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence VertexTable TwoFlagBand
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)
variable {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))

include hp hc hc' in
lemma refinedAtomicGraft_seamRank (s) :
    D.ports.refinedRank q d D.rank ((D.ports.refinedAtomicGraft q d).facet ⟨s,none⟩)=
      ∑ i,D.ports.refinedRank q d D.rank ((D.ports.refinedAtomicGraft q d).facet ⟨s,some i⟩) := by
  apply (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q d)).graftBand_seamRank q
    (D.ports.refinedBandForSeam q d) (D.ports.refinedRank q d D.rank)
  · exact D.seamRank
  · exact d.refinedAtomicBand_conservative D.rank (D.ports.facet ⟨q,none⟩)
      (fun i => D.ports.facet ⟨q,some i⟩) (fun i => D.ports.facet ⟨q,some i⟩) hp hc hc'

noncomputable def refinedGenus : D.ports.RefinedBandFacet q d → ℕ
  | .inl f => if f=D.ports.facet ⟨q,none⟩ then D.genus f-1 else D.genus f
  | .inr _ => 0

/-- Literal inverse-band occurrence diagram with a distinct lower-rank disk for
each uncontacted strip. ALL circles are taken from the actual boundary successor;
none is supplied as a cyclic-template coverage assumption. The full solution
lift is a separate obligation and is not asserted by this constructor. -/
noncomputable def refinedCutDiagram [Finite V] :=
  SurfacePresentation.fromPorts (D.ports.refinedAtomicGraft q d)
    (D.ports.refinedRank q d D.rank) (D.refinedGenus q d)
    (D.refinedAtomicGraft_seamRank q d hp hc hc')

end IntegralCharacterVarieties.SurfacePresentation.Diagram

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)

abbrev PortFrames := (p : LocalPort V D.ports.kind) →
  MatrixIso R ((D.vertexRanks p.1).Columns p.2) ((D.vertexRanks p.1).Parent p.2)

def localFrameUnit (f : D.PortFrames (R:=R)) (p : LocalPort V D.ports.kind) :
    (Matrix (Fin (D.seamDim (D.ports.attach p).1)) (Fin (D.seamDim (D.ports.attach p).1)) R)ˣ :=
  ((f p).reindex (D.portColumnIndex p).symm (D.portRowIndex p).symm).toUnit

def frameValues (f : D.PortFrames (R:=R)) (s : S) (b : Bool) :
    (Matrix (Fin (D.seamDim s)) (Fin (D.seamDim s)) R)ˣ :=
  cast (congrArg (fun s => (Matrix (Fin (D.seamDim s)) (Fin (D.seamDim s)) R)ˣ)
    (congrArg Prod.fst (D.ports.attach.apply_symm_apply (s,b))))
    (D.localFrameUnit f (D.ports.attach.symm (s,b)))

abbrev SideValues := (a : Side S arity) →
  (Matrix (Fin (D.rank (D.ports.facet a))) (Fin (D.rank (D.ports.facet a))) R)ˣ
abbrev HandleValues := (f : F) → Fin (D.genus f) → Bool →
  (Matrix (Fin (D.rank f)) (Fin (D.rank f)) R)ˣ

def valuesFromPorts (f : D.PortFrames (R:=R)) (side : D.SideValues (R:=R))
    (handle : D.HandleValues (R:=R)) :
    (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) R)ˣ
  | .side a => side a
  | .frame s b => D.frameValues f s b
  | .handle z i b => handle z i b

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence MatrixExpression BoundarySurgery
variable {F S V R A : Type} {arity : S → ℕ} [CommRing R] [CommRing A]
    (D : Diagram F S V arity)

def boundaryEntry (f : F) (b : Fin (D.boundaryCount f))
    (i : Fin (D.boundaryLength f b)) : Side S arity := D.boundarySide ⟨f,b,i⟩

lemma boundaryEntry_next (f : F) (b : Fin (D.boundaryCount f))
    (i : Fin (D.boundaryLength f b)) :
    D.ports.vertexAssembly.corners.boundaryNext (D.boundaryEntry f b i)=
      D.boundaryEntry f b (finRotate (D.boundaryLength f b) i) := by
  rw [boundaryEntry,D.boundaryNext]
  congr 1
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  apply Fin.ext
  simp [finRotate_apply, Fin.add_def, Nat.add_mod]

lemma boundaryEntry_pow_lt (f : F) (b : Fin (D.boundaryCount f)) (k : ℕ)
    (hk : k<D.boundaryLength f b) :
    (D.ports.vertexAssembly.corners.boundaryNext^k)
      (D.boundaryEntry f b ⟨0,D.boundaryPositive f b⟩)=D.boundaryEntry f b ⟨k,hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih (by omega),D.boundaryEntry_next]
    congr 1
    apply Fin.ext
    simpa [finRotate_apply, Fin.add_def, Nat.add_mod] using (Nat.mod_eq_of_lt hk)

def boundarySet (f : F) (b : Fin (D.boundaryCount f)) : Finset (Side S arity) :=
  Finset.univ.image (D.boundaryEntry f b)

lemma boundarySet_coe (f : F) (b : Fin (D.boundaryCount f)) :
    (D.boundarySet f b : Set (Side S arity))=Set.range (D.boundaryEntry f b) := by
  ext x
  simp [boundarySet]

lemma boundarySet_isCycle (f : F) (b : Fin (D.boundaryCount f)) :
    D.ports.vertexAssembly.corners.boundaryNext.IsCycleOn (D.boundarySet f b : Set (Side S arity)) := by
  rw [D.boundarySet_coe]
  refine ⟨⟨?_,D.ports.vertexAssembly.corners.boundaryNext.injective.injOn,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,(D.boundaryEntry_next f b i).symm⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨D.boundaryEntry f b ((finRotate _).symm i),⟨_,rfl⟩,
      by rw [D.boundaryEntry_next,Equiv.apply_symm_apply]⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    have hi : D.ports.vertexAssembly.corners.boundaryNext.SameCycle
        (D.boundaryEntry f b ⟨0,D.boundaryPositive f b⟩) (D.boundaryEntry f b i) :=
      ⟨(i.val : ℤ),by simpa using D.boundaryEntry_pow_lt f b i.val i.isLt⟩
    have hj : D.ports.vertexAssembly.corners.boundaryNext.SameCycle
        (D.boundaryEntry f b ⟨0,D.boundaryPositive f b⟩) (D.boundaryEntry f b j) :=
      ⟨(j.val : ℤ),by simpa using D.boundaryEntry_pow_lt f b j.val j.isLt⟩
    exact hi.symm.trans hj

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
lemma oldEmbedding_any_parent (s : S) : oldEmbedding A q B ⟨s,none⟩=oldSide A q B s := by
  apply sideNumber_injective
  change sideNumber (A.toWiring.sumSides B.doubleWiring (.inl (A.wiringSides ⟨s,none⟩)))=_
  rw [A.toWiring.sumSides_number_left]
  exact congrArg (fun x => (sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) true (.inl x.1),x.2))
    (A.wiringSides_number ⟨s,none⟩)
lemma bandEmbedding_origPrincipal (v : Fin (B.length+1)) :
    bandEmbedding A q B (B.origPrincipal v)=originalSide A q B v := by
  apply sideNumber_injective
  change sideNumber (A.toWiring.sumSides B.doubleWiring (.inr (B.origPrincipal v)))=_
  rw [A.toWiring.sumSides_number_right]
  have h : sideNumber (B.origPrincipal v)=
      (sumPortAt B.kind (mirrorKind B.kind) true (.inl (VariableGallery.input B.kind v)),none) := by
    rw [RealizedBand.origPrincipal,B.doubleWiring.sideOf_number]
    change ((B.doubleWiring.endOf (sumPortAt B.kind (mirrorKind B.kind) true
      (.inl (VariableGallery.input B.kind v))).val).1,none)=_
    rw [B.doubleWiring.endOf_positive]
  exact congrArg (fun x => (sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) true (.inr x.1),x.2)) h
lemma bandEmbedding_mirrorPrincipal (v : Fin (B.length+1)) :
    bandEmbedding A q B (B.mirrorPrincipal v)=mirrorSide A q B v := by
  apply sideNumber_injective
  change sideNumber (A.toWiring.sumSides B.doubleWiring (.inr (B.mirrorPrincipal v)))=_
  rw [A.toWiring.sumSides_number_right]
  have h : sideNumber (B.mirrorPrincipal v)=
      (sumPortAt B.kind (mirrorKind B.kind) true (.inr
        (mirrorPortAt B.kind false (VariableGallery.output B.kind v))),none) := by
    rw [RealizedBand.mirrorPrincipal,B.doubleWiring.sideOf_number]
    change ((B.doubleWiring.endOf (sumPortAt B.kind (mirrorKind B.kind) true
      (.inr (mirrorPortAt B.kind false (VariableGallery.output B.kind v)))).val).1,none)=_
    rw [B.doubleWiring.endOf_positive]
  exact congrArg (fun x => (sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) true (.inr x.1),x.2)) h

noncomputable def principalCircle (s : Finset (Side S arity)) :
    Finset (Side (base A q B).Seam (base A q B).seamArity) :=
  s.map (oldEmbedding A q B) ∪ Finset.univ.image (originalSide A q B)

lemma principalCircle_coe (s : Finset (Side S arity))
    (hs : A.vertexAssembly.corners.boundaryNext.IsCycleOn (s : Set (Side S arity)))
    (hq : (⟨q,none⟩ : Side S arity)∈s)
    (hno : ∀ z i,A.facet ⟨z,some i⟩≠A.facet ⟨q,none⟩) :
    (principalCircle A q B s : Set (Side (base A q B).Seam (base A q B).seamArity))=
      ((fun a : Side S arity => oldSide A q B a.1) '' (s : Set (Side S arity)) ∪
      Set.range (originalSide A q B)) := by
  have he : Set.EqOn (oldEmbedding A q B) (fun a : Side S arity => oldSide A q B a.1) (s : Set (Side S arity)) := by
    intro a ha
    have h := oldPrincipal_parent A q s hs hq hno a ha
    rcases a with ⟨z,c⟩; dsimp only at h; subst c
    exact oldEmbedding_any_parent A q B z
  have hc : (Finset.univ.image (originalSide A q B) : Set
      (Side (wiring A q B).Seam (wiring A q B).seamArity))=Set.range (originalSide A q B) := by
    ext a
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact ⟨i,hi⟩
    · rintro ⟨i,rfl⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  simp only [principalCircle,Finset.coe_union,Finset.coe_map]
  erw [hc]
  exact congrArg (fun t => t ∪ Set.range (originalSide A q B)) (Set.image_congr he)

lemma principalCircle_isCycle (s : Finset (Side S arity))
    (hs : A.vertexAssembly.corners.boundaryNext.IsCycleOn (s : Set (Side S arity)))
    (hq : (⟨q,none⟩ : Side S arity)∈s)
    (hno : ∀ z i,A.facet ⟨z,some i⟩≠A.facet ⟨q,none⟩) :
    (next A q B).IsCycleOn (principalCircle A q B s : Set (Side (base A q B).Seam (base A q B).seamArity)) := by
  rw [principalCircle_coe A q B s hs hq hno]
  exact principalChain_isCycle A q B s hs hq hno
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence VertexTable BandGraft BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)
    (B : RealizedBand (D.ports.facet ⟨q,none⟩) (D.ports.seamChildren q) (D.ports.seamChildren q))
noncomputable def oldGraftCircle (f : F) (b : Fin (D.boundaryCount f)) :
    Finset (Side (base D.ports q B).Seam (base D.ports q B).seamArity) :=
  if (⟨q,none⟩ : Side S arity)∈D.boundarySet f b then principalCircle D.ports q B (D.boundarySet f b)
  else secondaryCircle D.ports q B (D.boundarySet f b)

lemma boundarySet_exhaustive (a : Side S arity) :
    ∃ f b,a∈D.boundarySet f b := by
  obtain ⟨⟨f,b,i⟩,rfl⟩ := D.boundarySide.surjective a
  exact ⟨f,b,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

lemma old_mem_graftCircle (f : F) (b : Fin (D.boundaryCount f))
    (a : Side S arity) (ha : a∈D.boundarySet f b) :
    oldEmbedding D.ports q B a∈D.oldGraftCircle q B f b := by
  by_cases h : (⟨q,none⟩ : Side S arity)∈D.boundarySet f b
  · rw [oldGraftCircle,if_pos h]
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
  · rw [oldGraftCircle,if_neg h]
    exact attachedCircleOn_subset _ _ _ _ (Finset.mem_map.mpr ⟨a,ha,rfl⟩)

lemma oldGraftCircle_isCycle (f : F) (b : Fin (D.boundaryCount f))
    (hinj : Function.Injective B.shortRoot)
    (hno : ∀ z i,D.ports.facet ⟨z,some i⟩≠D.ports.facet ⟨q,none⟩) :
    (next D.ports q B).IsCycleOn
      (D.oldGraftCircle q B f b : Set (Side (base D.ports q B).Seam (base D.ports q B).seamArity)) := by
  by_cases h : (⟨q,none⟩ : Side S arity)∈D.boundarySet f b
  · rw [oldGraftCircle,if_pos h]
    exact principalCircle_isCycle D.ports q B _ (D.boundarySet_isCycle f b) h hno
  · rw [oldGraftCircle,if_neg h]
    exact (actual_secondary_circle D.ports q B _ (D.boundarySet_isCycle f b) h hinj
      (fun _ => (1 : Equiv.Perm Unit)) (by intros; rfl)).1

/-- Every side of the actual reconstructed diagram belongs to an explicitly
identified actual circle: one from an old boundary, the extra principal circle,
or a single untouched connected strip. This is an exhaustive geometric sewing
statement, not rank conservation or a template enumeration. -/
theorem actual_circle_exhaustion
    (hno : ∀ z i,D.ports.facet ⟨z,some i⟩≠D.ports.facet ⟨q,none⟩)
    (a : Side (base D.ports q B).Seam (base D.ports q B).seamArity) :
    (∃ f b,a∈D.oldGraftCircle q B f b) ∨
    (∃ i,a=mirrorEntry D.ports q B i) ∨
    (∃ r : B.FreshStrip,a∈(B.stripFinset r.val.val).map (bandEmbedding D.ports q B)) := by
  rcases literal_germ_exhaustion D.ports q B a with
    ⟨x,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩|⟨j,hj⟩|hf
  · obtain ⟨f,b,hb⟩ := D.boundarySet_exhaustive x
    exact Or.inl ⟨f,b,D.old_mem_graftCircle q B f b x hb⟩
  · obtain ⟨f,b,hb⟩ := D.boundarySet_exhaustive ⟨q,none⟩
    apply Or.inl
    refine ⟨f,b,?_⟩
    rw [oldGraftCircle,if_pos hb,bandEmbedding_origPrincipal]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  · apply Or.inr; apply Or.inl
    refine ⟨v.rev,?_⟩
    rw [bandEmbedding_mirrorPrincipal,mirrorEntry,Fin.rev_rev]
  · obtain ⟨f,b,hb⟩ := D.boundarySet_exhaustive ⟨q,some (finCongr (cutPort_arity D.ports q B) j.1)⟩
    have hn : (⟨q,none⟩ : Side S arity)∉D.boundarySet f b := by
      intro hp
      have hh := oldPrincipal_parent D.ports q _ (D.boundarySet_isCycle f b) hp hno _ hb
      cases hh
    apply Or.inl
    refine ⟨f,b,?_⟩
    rw [oldGraftCircle,if_neg hn]
    exact shortCycle_in_secondary D.ports q B _ j hb hj
  · exact Or.inr (Or.inr hf)
end IntegralCharacterVarieties.SurfacePresentation.Diagram

namespace IntegralCharacterVarieties.BoundarySurgery
open scoped Classical
variable {α ι : Type}
lemma mem_attachedCircleOn_iff (s : Finset α) (x : ι → α) (t : ι → Finset α)
    (is : List ι) (a : α) (ha : ∀ i,a∉t i) :
    a∈attachedCircleOn s x t is ↔ a∈s := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    change a∈attachedCircleOn (if x i∈s then s∪t i else s) x t is ↔ a∈s
    rw [ih]
    by_cases h : x i∈s
    · rw [if_pos h,Finset.mem_union]
      exact or_iff_left (ha i)
    · rw [if_neg h]
lemma disjoint_cycles_of_mem_not_mem (N : Equiv.Perm α) (s t : Finset α)
    (hs : N.IsCycleOn (s : Set α)) (ht : N.IsCycleOn (t : Set α))
    (a : α) (ha : a∈s) (hat : a∉t) : Disjoint s t := by
  apply Finset.disjoint_left.mpr
  intro b hb hbt
  obtain ⟨k,_,hk⟩ := hs.exists_pow_eq hb ha
  have hh : ∀ k : ℕ,(N^k) b∈t := by
    intro k
    induction k with
    | zero => exact hbt
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact ht.1.mapsTo ih
  exact hat (hk ▸ hh k)
end IntegralCharacterVarieties.BoundarySurgery
namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
lemma old_not_shortCycle (a : Side S arity) (j) : oldEmbedding A q B a∉shortCycle A q B j := by
  intro h
  obtain ⟨z,_,hz⟩ := Finset.mem_map.mp h
  exact old_band_ne A q B a z hz.symm
lemma old_secondaryCircle_iff (a : Side S arity) (s : Finset (Side S arity)) :
    oldEmbedding A q B a∈secondaryCircle A q B s ↔ a∈s := by
  rw [secondaryCircle,mem_attachedCircleOn_iff _ _ _ _ _ (old_not_shortCycle A q B a)]
  exact Finset.mem_map' (oldEmbedding A q B)
lemma old_principalCircle_iff (a : Side S arity) (s : Finset (Side S arity)) :
    oldEmbedding A q B a∈principalCircle A q B s ↔ a∈s := by
  rw [principalCircle,Finset.mem_union]
  have hn : oldEmbedding A q B a∉Finset.univ.image (originalSide A q B) := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    rw [←bandEmbedding_origPrincipal] at hi
    exact old_band_ne A q B a _ hi.symm
  exact (or_iff_left hn).trans (Finset.mem_map' (oldEmbedding A q B))

noncomputable def mirrorCircle : Finset (Side (base A q B).Seam (base A q B).seamArity) :=
  Finset.univ.image (mirrorEntry A q B)
lemma mirrorCircle_isCycle : (next A q B).IsCycleOn
    (mirrorCircle A q B : Set (Side (base A q B).Seam (base A q B).seamArity)) := by
  have he : (mirrorCircle A q B : Set (Side (base A q B).Seam (base A q B).seamArity))=
      Set.range (mirrorEntry A q B) := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
      exact ⟨i,hi⟩
    · rintro ⟨i,rfl⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [he]
  exact mirror_isCycle A q B

lemma old_not_mirrorCircle (a : Side S arity) : oldEmbedding A q B a∉mirrorCircle A q B := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  change mirrorSide A q B i.rev=oldEmbedding A q B a at hi
  rw [←bandEmbedding_mirrorPrincipal] at hi
  exact old_band_ne A q B a _ hi.symm
lemma old_not_stripCircle (a : Side S arity) (r : B.StripRoot) :
    oldEmbedding A q B a∉(B.stripFinset r.val).map (bandEmbedding A q B) := by
  intro h
  obtain ⟨z,_,hz⟩ := Finset.mem_map.mp h
  exact old_band_ne A q B a z hz.symm
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence VertexTable BandGraft BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)
    (B : RealizedBand (D.ports.facet ⟨q,none⟩) (D.ports.seamChildren q) (D.ports.seamChildren q))
lemma old_mem_graftCircle_iff (f : F) (b : Fin (D.boundaryCount f)) (a : Side S arity) :
    oldEmbedding D.ports q B a∈D.oldGraftCircle q B f b ↔ a∈D.boundarySet f b := by
  by_cases h : (⟨q,none⟩ : Side S arity)∈D.boundarySet f b
  · rw [oldGraftCircle,if_pos h]
    exact old_principalCircle_iff D.ports q B a _
  · rw [oldGraftCircle,if_neg h]
    exact old_secondaryCircle_iff D.ports q B a _
lemma boundarySet_unique (z w : (f : F) × Fin (D.boundaryCount f)) (a : Side S arity)
    (hz : a∈D.boundarySet z.1 z.2) (hw : a∈D.boundarySet w.1 w.2) : z=w := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hw
  have he := D.boundarySide.injective (hi.trans hj.symm)
  exact congrArg (fun c : (f : F) × (b : Fin (D.boundaryCount f)) × Fin (D.boundaryLength f b) =>
    (⟨c.1,c.2.1⟩ : (f : F) × Fin (D.boundaryCount f))) he
lemma oldGraftCircle_nonempty (f : F) (b : Fin (D.boundaryCount f)) :
    (D.oldGraftCircle q B f b).Nonempty := by
  refine ⟨oldEmbedding D.ports q B (D.boundaryEntry f b ⟨0,D.boundaryPositive f b⟩),?_⟩
  apply D.old_mem_graftCircle q B
  exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
lemma oldGraftCircle_disjoint
    (hinj : Function.Injective B.shortRoot)
    (hno : ∀ z i,D.ports.facet ⟨z,some i⟩≠D.ports.facet ⟨q,none⟩)
    (z w : (f : F) × Fin (D.boundaryCount f)) (hne : z≠w) :
    Disjoint (D.oldGraftCircle q B z.1 z.2) (D.oldGraftCircle q B w.1 w.2) := by
  let a := D.boundaryEntry z.1 z.2 ⟨0,D.boundaryPositive z.1 z.2⟩
  have ha : a∈D.boundarySet z.1 z.2 := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  apply disjoint_cycles_of_mem_not_mem (next D.ports q B) _ _
    (D.oldGraftCircle_isCycle q B _ _ hinj hno) (D.oldGraftCircle_isCycle q B _ _ hinj hno)
    (oldEmbedding D.ports q B a) (D.old_mem_graftCircle q B _ _ _ ha)
  intro hw
  exact hne (D.boundarySet_unique z w a ha ((D.old_mem_graftCircle_iff q B _ _ a).mp hw))
end IntegralCharacterVarieties.SurfacePresentation.Diagram

namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
noncomputable def freshCircle (r : B.FreshStrip) :=
  (B.stripFinset r.val.val).map (bandEmbedding A q B)
lemma freshCircle_nonempty (r : B.FreshStrip) : (freshCircle A q B r).Nonempty := by
  refine ⟨bandEmbedding A q B (B.origStripSide r.val.val),Finset.mem_map.mpr ⟨_,?_,rfl⟩⟩
  apply (B.mem_stripFinset _ _).mpr
  have h := B.stripCycle_mem_orig r.val.val
  rwa [B.stripForest.root_of_source r.val.val r.val.property] at h
lemma mirrorCircle_nonempty : (mirrorCircle A q B).Nonempty := by
  exact ⟨mirrorEntry A q B ⟨0,Nat.zero_lt_succ _⟩,
    Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
lemma mirror_not_freshCircle (r : B.FreshStrip) (i) :
    mirrorEntry A q B i∉freshCircle A q B r := by
  intro h
  obtain ⟨b,hb,he⟩ := Finset.mem_map.mp h
  change bandEmbedding A q B b=mirrorSide A q B i.rev at he
  rw [←bandEmbedding_mirrorPrincipal] at he
  have hh := (bandEmbedding A q B).injective he
  subst b
  have hr := (B.sideStripRoot_eq_some_iff _ _).mpr ((B.mem_stripFinset _ _).mp hb)
  rw [B.sideStripRoot_mirrorPrincipal] at hr
  cases hr
lemma mirror_fresh_disjoint (r : B.FreshStrip) :
    Disjoint (mirrorCircle A q B) (freshCircle A q B r) := by
  apply Finset.disjoint_left.mpr
  intro a ha hf
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact mirror_not_freshCircle A q B r i hf
lemma freshCircle_disjoint {r t : B.FreshStrip} (h : r≠t) :
    Disjoint (freshCircle A q B r) (freshCircle A q B t) := by
  apply Finset.disjoint_left.mpr
  intro a ha ht
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨c,hc,hcb⟩ := Finset.mem_map.mp ht
  have he := (bandEmbedding A q B).injective hcb
  subst c
  exact Finset.disjoint_left.mp (B.stripFinset_disjoint
    (fun he => h (Subtype.ext (Subtype.ext he)))) hb hc
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence VertexTable BandGraft BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)
    (B : RealizedBand (D.ports.facet ⟨q,none⟩) (D.ports.seamChildren q) (D.ports.seamChildren q))
lemma oldGraftCircle_mirror_disjoint
    (hinj : Function.Injective B.shortRoot)
    (hno : ∀ z i,D.ports.facet ⟨z,some i⟩≠D.ports.facet ⟨q,none⟩)
    (f : F) (b : Fin (D.boundaryCount f)) :
    Disjoint (D.oldGraftCircle q B f b) (mirrorCircle D.ports q B) := by
  let a := D.boundaryEntry f b ⟨0,D.boundaryPositive f b⟩
  have ha : a∈D.boundarySet f b := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  exact disjoint_cycles_of_mem_not_mem _ _ _ (D.oldGraftCircle_isCycle q B f b hinj hno)
    (mirrorCircle_isCycle D.ports q B) (oldEmbedding D.ports q B a)
    (D.old_mem_graftCircle q B f b a ha) (old_not_mirrorCircle D.ports q B a)
lemma oldGraftCircle_fresh_disjoint
    (hinj : Function.Injective B.shortRoot)
    (hno : ∀ z i,D.ports.facet ⟨z,some i⟩≠D.ports.facet ⟨q,none⟩)
    (f : F) (b : Fin (D.boundaryCount f)) (r : B.FreshStrip) :
    Disjoint (D.oldGraftCircle q B f b) (freshCircle D.ports q B r) := by
  let a := D.boundaryEntry f b ⟨0,D.boundaryPositive f b⟩
  have ha : a∈D.boundarySet f b := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  exact disjoint_cycles_of_mem_not_mem _ _ _ (D.oldGraftCircle_isCycle q B f b hinj hno)
    (freshStrip_actual_circle D.ports q B r) (oldEmbedding D.ports q B a)
    (D.old_mem_graftCircle q B f b a ha) (old_not_stripCircle D.ports q B a r.val)
abbrev GraftCircleLabel := ((f : F) × Fin (D.boundaryCount f)) ⊕ (Unit ⊕ B.FreshStrip)
noncomputable def graftCircle : D.GraftCircleLabel q B →
    Finset (Side (base D.ports q B).Seam (base D.ports q B).seamArity)
  | .inl ⟨f,b⟩ => D.oldGraftCircle q B f b
  | .inr (.inl _) => mirrorCircle D.ports q B
  | .inr (.inr r) => freshCircle D.ports q B r
lemma graftCircle_nonempty (c : D.GraftCircleLabel q B) : (D.graftCircle q B c).Nonempty := by
  rcases c with ⟨f,b⟩|(_|r)
  · exact D.oldGraftCircle_nonempty q B f b
  · exact mirrorCircle_nonempty D.ports q B
  · exact freshCircle_nonempty D.ports q B r
lemma graftCircle_isCycle
    (hinj : Function.Injective B.shortRoot)
    (hno : ∀ z i,D.ports.facet ⟨z,some i⟩≠D.ports.facet ⟨q,none⟩)
    (c : D.GraftCircleLabel q B) : (next D.ports q B).IsCycleOn
      (D.graftCircle q B c : Set (Side (base D.ports q B).Seam (base D.ports q B).seamArity)) := by
  rcases c with ⟨f,b⟩|(_|r)
  · exact D.oldGraftCircle_isCycle q B f b hinj hno
  · exact mirrorCircle_isCycle D.ports q B
  · exact freshStrip_actual_circle D.ports q B r
lemma graftCircle_disjoint
    (hinj : Function.Injective B.shortRoot)
    (hno : ∀ z i,D.ports.facet ⟨z,some i⟩≠D.ports.facet ⟨q,none⟩)
    {c d : D.GraftCircleLabel q B} (hne : c≠d) :
    Disjoint (D.graftCircle q B c) (D.graftCircle q B d) := by
  rcases c with c|(_|c) <;> rcases d with d|(_|d)
  · exact D.oldGraftCircle_disjoint q B hinj hno c d (fun he => hne (congrArg Sum.inl he))
  · exact D.oldGraftCircle_mirror_disjoint q B hinj hno c.1 c.2
  · exact D.oldGraftCircle_fresh_disjoint q B hinj hno c.1 c.2 d
  · exact (D.oldGraftCircle_mirror_disjoint q B hinj hno d.1 d.2).symm
  · exact (hne rfl).elim
  · exact mirror_fresh_disjoint D.ports q B d
  · exact (D.oldGraftCircle_fresh_disjoint q B hinj hno d.1 d.2 c).symm
  · exact (mirror_fresh_disjoint D.ports q B c).symm
  · exact freshCircle_disjoint D.ports q B (fun he => hne (congrArg (Sum.inr ∘ Sum.inr) he))
lemma graftCircle_cover
    (hno : ∀ z i,D.ports.facet ⟨z,some i⟩≠D.ports.facet ⟨q,none⟩)
    (a : Side (base D.ports q B).Seam (base D.ports q B).seamArity) :
    ∃ c : D.GraftCircleLabel q B,a∈D.graftCircle q B c := by
  rcases D.actual_circle_exhaustion q B hno a with ⟨f,b,hb⟩|⟨i,rfl⟩|⟨r,hr⟩
  · exact ⟨.inl ⟨f,b⟩,hb⟩
  · exact ⟨.inr (.inl ()),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  · exact ⟨.inr (.inr r),hr⟩
end IntegralCharacterVarieties.SurfacePresentation.Diagram

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_BoundaryEnumeration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Based boundary enumeration and fresh-facet labels of the refined diagram.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.BasedCycleEnumeration
open scoped Classical
variable {α C : Type} (N : Equiv.Perm α) (s : C → Finset α) (a : C → α)
    (ha : ∀ c,a c∈s c) (hcycle : ∀ c,N.IsCycleOn (s c : Set α))
include ha hcycle in
lemma pow_mem (c : C) (k : ℕ) : (N^k) (a c)∈s c := by
  induction k with
  | zero => exact ha c
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact (hcycle c).1.mapsTo ih
noncomputable def entry (c : C) (i : Fin (s c).card) : α := (N^i.val) (a c)
include ha hcycle in
lemma entry_mem (c : C) (i : Fin (s c).card) : entry N s a c i∈s c :=
  pow_mem N s a ha hcycle c i.val
include ha hcycle in
lemma entry_injective (c : C) : Function.Injective (entry N s a c) := by
  intro i j he
  apply Fin.ext
  have h := ((hcycle c).pow_apply_eq_pow_apply (ha c)).mp he
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using h
include ha hcycle in
lemma entry_surjective (c : C) (b : α) (hb : b∈s c) : ∃ i,entry N s a c i=b := by
  obtain ⟨k,hk,h⟩ := (hcycle c).exists_pow_eq (ha c) hb
  exact ⟨⟨k,hk⟩,h⟩
include ha hcycle in
lemma entry_next (c : C) (i : Fin (s c).card) : N (entry N s a c i)=
    entry N s a c ⟨(i.val+1) % (s c).card,Nat.mod_lt _ (Finset.card_pos.mpr ⟨a c,ha c⟩)⟩ := by
  change N ((N^i.val) (a c))=(N^((i.val+1) % (s c).card)) (a c)
  rw [←Equiv.Perm.mul_apply,←pow_succ']
  apply ((hcycle c).pow_apply_eq_pow_apply (ha c)).mpr
  exact Nat.mod_modEq _ _ |>.symm
variable (hdisj : ∀ c d,c≠d → Disjoint (s c) (s d))
    (hcover : ∀ b : α,∃ c,b∈s c)
include ha hcycle hdisj hcover in
lemma enumeration_bijective : Function.Bijective
    (fun z : (c : C) × Fin (s c).card => entry N s a z.1 z.2) := by
  constructor
  · rintro ⟨c,i⟩ ⟨d,j⟩ he
    change entry N s a c i=entry N s a d j at he
    have hcd : c=d := by
      by_contra hn
      exact Finset.disjoint_left.mp (hdisj c d hn)
        (entry_mem N s a ha hcycle c i) (he.symm ▸ entry_mem N s a ha hcycle d j)
    subst d
    exact congrArg (Sigma.mk c) (entry_injective N s a ha hcycle c he)
  · intro b
    obtain ⟨c,hc⟩ := hcover b
    obtain ⟨i,hi⟩ := entry_surjective N s a ha hcycle c b hc
    exact ⟨⟨c,i⟩,hi⟩
noncomputable def enumeration : ((c : C) × Fin (s c).card) ≃ α :=
  Equiv.ofBijective (fun z => entry N s a z.1 z.2)
    (enumeration_bijective N s a ha hcycle hdisj hcover)
end IntegralCharacterVarieties.BasedCycleEnumeration

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence VertexTable BandGraft BoundarySurgery
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)
    (B : RealizedBand (D.ports.facet ⟨q,none⟩) (D.ports.seamChildren q) (D.ports.seamChildren q))
noncomputable def graftCircleBase : D.GraftCircleLabel q B →
    Side (base D.ports q B).Seam (base D.ports q B).seamArity
  | .inl ⟨f,b⟩ => oldEmbedding D.ports q B (D.boundaryEntry f b ⟨0,D.boundaryPositive f b⟩)
  | .inr (.inl _) => mirrorEntry D.ports q B ⟨0,Nat.zero_lt_succ _⟩
  | .inr (.inr r) => bandEmbedding D.ports q B (B.origStripSide r.val.val)
lemma graftCircleBase_mem (c : D.GraftCircleLabel q B) :
    D.graftCircleBase q B c∈D.graftCircle q B c := by
  rcases c with ⟨f,b⟩|(_|r)
  · exact D.old_mem_graftCircle q B f b _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
  · exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  · refine Finset.mem_map.mpr ⟨_,?_,rfl⟩
    apply (B.mem_stripFinset _ _).mpr
    have h := B.stripCycle_mem_orig r.val.val
    rwa [B.stripForest.root_of_source r.val.val r.val.property] at h
noncomputable def graftCircleEntry (c : D.GraftCircleLabel q B) (i : Fin (D.graftCircle q B c).card) :=
  ((next D.ports q B)^i.val) (D.graftCircleBase q B c)
variable (hinj : Function.Injective B.shortRoot)
    (hno : ∀ z i,D.ports.facet ⟨z,some i⟩≠D.ports.facet ⟨q,none⟩)
/-- The entire actual graft boundary, based at the original old occurrence on
EVERY old circle, and at literal mirror/strip occurrences on new circles.
Unlike fromPorts, this equivalence retains the old marking and circle labels. -/
noncomputable def graftBoundaryEnumeration :
    ((c : D.GraftCircleLabel q B) × Fin (D.graftCircle q B c).card) ≃
      Side (base D.ports q B).Seam (base D.ports q B).seamArity :=
  BasedCycleEnumeration.enumeration (next D.ports q B) (D.graftCircle q B) (D.graftCircleBase q B)
    (D.graftCircleBase_mem q B) (D.graftCircle_isCycle q B hinj hno)
    (fun _ _ h => D.graftCircle_disjoint q B hinj hno h) (D.graftCircle_cover q B hno)
lemma graftBoundaryEnumeration_next (c : D.GraftCircleLabel q B)
    (i : Fin (D.graftCircle q B c).card) :
    next D.ports q B (D.graftBoundaryEnumeration q B hinj hno ⟨c,i⟩)=
    D.graftBoundaryEnumeration q B hinj hno ⟨c,⟨(i.val+1)%(D.graftCircle q B c).card,
      Nat.mod_lt _ (Finset.card_pos.mpr (D.graftCircle_nonempty q B c))⟩⟩ :=
  BasedCycleEnumeration.entry_next (next D.ports q B) (D.graftCircle q B) (D.graftCircleBase q B)
    (D.graftCircleBase_mem q B) (D.graftCircle_isCycle q B hinj hno) c i
end IntegralCharacterVarieties.SurfacePresentation.Diagram

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence
variable {F S V G : Type} {arity : S → ℕ} (D : Diagram F S V arity)

def extendedBoundaryCount : F ⊕ G → ℕ := Sum.elim D.boundaryCount (fun _ => 0)
def extendedBoundaryLength : (f : F ⊕ G) → Fin (D.extendedBoundaryCount f) → ℕ
  | .inl f,b => D.boundaryLength f b
  | .inr _,b => Fin.elim0 b

def extendedBoundarySide : ((f : F ⊕ G) × (b : Fin (D.extendedBoundaryCount f)) ×
    Fin (D.extendedBoundaryLength f b)) ≃ Side S arity where
  toFun a := match a with
    | ⟨.inl f,b,i⟩ => D.boundarySide ⟨f,b,i⟩
    | ⟨.inr _,b,_⟩ => Fin.elim0 b
  invFun a := let z := D.boundarySide.symm a; ⟨.inl z.1,z.2.1,z.2.2⟩
  left_inv := by
    rintro ⟨f,b,i⟩
    cases f with
    | inl f =>
      exact congrArg (fun z : (f : F) × (b : Fin (D.boundaryCount f)) × Fin (D.boundaryLength f b) =>
        (⟨Sum.inl z.1,z.2.1,z.2.2⟩ : (f : F ⊕ G) × (b : Fin (D.extendedBoundaryCount f)) ×
          Fin (D.extendedBoundaryLength f b))) (D.boundarySide.symm_apply_apply ⟨f,b,i⟩)
    | inr g => exact Fin.elim0 b
  right_inv a := D.boundarySide.apply_symm_apply a

/-- Add the named fresh facet fibres before their boundary grafting. No old
surface, orientation, side, rank or boundary ordering is modified. -/
def extendFacets (newRank : G → ℕ) : Diagram (F ⊕ G) S V arity where
  ports := D.ports.mapFacet Sum.inl
  rank := Sum.elim D.rank newRank
  seamRank := D.seamRank
  genus := Sum.elim D.genus (fun _ => 0)
  boundaryCount := D.extendedBoundaryCount
  boundaryLength := D.extendedBoundaryLength
  boundaryPositive f b := by
    cases f with
    | inl f => exact D.boundaryPositive f b
    | inr g => exact Fin.elim0 b
  boundarySide := D.extendedBoundarySide
  boundaryFacet f b i := by
    cases f with
    | inl f => exact congrArg Sum.inl (D.boundaryFacet f b i)
    | inr g => exact Fin.elim0 b
  boundaryNext f b i := by
    cases f with
    | inl f => exact D.boundaryNext f b i
    | inr g => exact Fin.elim0 b

lemma extendFacets_maximal_no_child_parent (newRank : G → ℕ) (q : S) (hp : D.Proper)
    (hn : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩)) :
    ∀ s i,(D.extendFacets newRank).ports.facet ⟨s,some i⟩≠
      (D.extendFacets newRank).ports.facet ⟨q,none⟩ := by
  intro s i he
  exact D.maximal_no_child_parent q hp hn s i (Sum.inl.inj he)
end IntegralCharacterVarieties.SurfacePresentation.Diagram

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence VertexTable BandGraft TwoFlagBand
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
noncomputable def refinedPreDiagram : Diagram (D.ports.RefinedBandFacet q d) S V arity :=
  D.extendFacets (fun x => D.ports.refinedRank q d D.rank (.inr x))
abbrev RefinedCircleLabel := (D.refinedPreDiagram q d).GraftCircleLabel q (D.ports.refinedBandForSeam q d)
noncomputable def refinedCircle (c : D.RefinedCircleLabel q d) :=
  (D.refinedPreDiagram q d).graftCircle q (D.ports.refinedBandForSeam q d) c
lemma refinedPreDiagram_no_child (hproper : D.Proper)
    (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩)) :
    ∀ s i,(D.refinedPreDiagram q d).ports.facet ⟨s,some i⟩≠
      (D.refinedPreDiagram q d).ports.facet ⟨q,none⟩ :=
  D.extendFacets_maximal_no_child_parent _ q hproper hmax
/-- Actual marked inverse-band boundary enumeration. Short-root injection is
proved from the atomic row/column topology; exclusion of principal children is
derived from the author's proper-seam and maximal-rank hypotheses. No cyclic
coverage, unique-strip, or fresh-parent-germ hypothesis is imposed. -/
noncomputable def refinedBoundaryEnumeration (hproper : D.Proper)
    (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩)) :
    ((c : D.RefinedCircleLabel q d) × Fin (D.refinedCircle q d c).card) ≃
      Side (base (D.refinedPreDiagram q d).ports q (D.ports.refinedBandForSeam q d)).Seam
        (base (D.refinedPreDiagram q d).ports q (D.ports.refinedBandForSeam q d)).seamArity := by
  exact (D.refinedPreDiagram q d).graftBoundaryEnumeration q (D.ports.refinedBandForSeam q d)
    (D.ports.refinedBandForSeam_shortRoot_injective q d) (D.refinedPreDiagram_no_child q d hproper hmax)
end IntegralCharacterVarieties.SurfacePresentation.Diagram

namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
lemma bandEmbedding_color (a : Side B.doubleWiring.Seam B.doubleWiring.seamArity) :
    (A.graftBand q B).facet (bandEmbedding A q B a)=B.doubleAssembly.facet a := by
  rcases a with ⟨⟨⟨v,p⟩,hv⟩,c⟩
  rfl
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
open VertexTable TwoFlagBand
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
noncomputable def refinedFreshEquiv : (A.refinedBandForSeam q d).FreshStrip ≃ d.atomicBand.FreshStrip where
  toFun x := ⟨x.val,by
    rcases x with ⟨z,hz⟩
    erw [A.refinedBandForSeam_shortRoot_eq q d] at hz
    convert! hz using 1⟩
  invFun x := ⟨x.val,by
    erw [A.refinedBandForSeam_shortRoot_eq q d]
    convert! x.property using 1⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma refinedFresh_original_color (x : (A.refinedBandForSeam q d).FreshStrip) :
    (A.refinedBandForSeam q d).doubleAssembly.facet
      ((A.refinedBandForSeam q d).origStripSide x.val.val)=.inr (A.refinedFreshEquiv q d x) := by
  rw [RealizedBand.doubleAssembly_origStrip]
  let h := RankShape.atomic_short_disjoint (n:=arity q) (m:=arity q)
  let c := d.stripContact (fun i => A.facet ⟨q,some i⟩) (fun i => A.facet ⟨q,some i⟩)
  let p := A.facet ⟨q,none⟩
  change (d.atomicBand.refinedDecoration h p c x.val.val.1).color x.val.val.2.val=_
  rw [←(d.atomicBand.refinedDecoration h p c x.val.val.1).corner x.val.val.2.val]
  change d.atomicBand.doubleFacet h p c (d.atomicBand.origStripSide x.val.val)=_
  unfold RealizedBand.doubleFacet
  erw [RealizedBand.sideStripRoot_of_orig]
  have hr : (⟨d.atomicBand.stripForest.root x.val.val,d.atomicBand.stripForest.root_external _⟩ : d.atomicBand.StripRoot)=
      (A.refinedFreshEquiv q d x).val := by
    apply Subtype.ext
    exact d.atomicBand.stripForest.root_of_source x.val.val x.val.property
  rw [hr]
  exact d.atomicBand.rootFacet_fresh h c (A.refinedFreshEquiv q d x)
end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence VertexTable BandGraft TwoFlagBand
variable {F S V G : Type} {arity : S → ℕ} (D : Diagram F S V arity)
def extendedBoundaryIndex : ((f : F ⊕ G) × Fin (D.extendedBoundaryCount f)) ≃
    ((f : F) × Fin (D.boundaryCount f)) where
  toFun z := match z with
    | ⟨.inl f,b⟩ => ⟨f,b⟩
    | ⟨.inr _,b⟩ => Fin.elim0 b
  invFun z := ⟨.inl z.1,z.2⟩
  left_inv := by
    rintro ⟨f,b⟩
    cases f with
    | inl f => rfl
    | inr g => exact Fin.elim0 b
  right_inv _ := rfl
variable (q : S) {r : ℕ} (d : RankShape (arity q) (arity q) r)
noncomputable def refinedCircleLabelEquiv :
    CutCircleIndex.Label (G:=d.atomicBand.FreshStrip) D.boundaryCount ≃ D.RefinedCircleLabel q d :=
  Equiv.sumCongr (D.extendedBoundaryIndex.symm)
    (Equiv.sumCongr (Equiv.refl Unit) (D.ports.refinedFreshEquiv q d).symm)
noncomputable def refinedMarkedCount : D.ports.RefinedBandFacet q d → ℕ :=
  CutCircleIndex.count D.boundaryCount (D.ports.facet ⟨q,none⟩)
noncomputable def refinedMarkedLabel :
    ((f : D.ports.RefinedBandFacet q d) × Fin (D.refinedMarkedCount q d f)) ≃
      D.RefinedCircleLabel q d :=
  (CutCircleIndex.enumeration D.boundaryCount (D.ports.facet ⟨q,none⟩)).trans
    (D.refinedCircleLabelEquiv q d)
noncomputable def refinedMarkedLength (f : D.ports.RefinedBandFacet q d)
    (b : Fin (D.refinedMarkedCount q d f)) :=
  (D.refinedCircle q d (D.refinedMarkedLabel q d ⟨f,b⟩)).card
lemma refinedMarkedPositive (f) (b : Fin (D.refinedMarkedCount q d f)) :
    0<D.refinedMarkedLength q d f b :=
  Finset.card_pos.mpr ((D.refinedPreDiagram q d).graftCircle_nonempty q
    (D.ports.refinedBandForSeam q d) _)
noncomputable def refinedMarkedSide (hproper : D.Proper)
    (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩)) :
    ((f : D.ports.RefinedBandFacet q d) × (b : Fin (D.refinedMarkedCount q d f)) ×
      Fin (D.refinedMarkedLength q d f b)) ≃
        Side (D.ports.refinedAtomicGraft q d).toWiring.Seam
          (D.ports.refinedAtomicGraft q d).toWiring.seamArity :=
  ((Equiv.sigmaAssoc (fun f b => Fin (D.refinedMarkedLength q d f b))).symm.trans
      (Equiv.sigmaCongrLeft (β:=fun c => Fin (D.refinedCircle q d c).card)
        (D.refinedMarkedLabel q d))).trans (D.refinedBoundaryEnumeration q d hproper hmax)
end IntegralCharacterVarieties.SurfacePresentation.Diagram

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Cutting_GraftValues
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Transport values on the old and inserted sides of an inverse-band graft.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical
open VertexTable
variable {F S V W I : Type} {arity : S → ℕ}
    (A : PortAssembly F S V arity) {kind : W → Kind}
    (P : PortPatch kind I Bool Bool) (d : (w : W) → Decoration (kind w) F)
    (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q)
local notation "C" => graftAssembly A P d q hi hp hm
local notation "W" => graftWiring A P d q hi hp hm

def graftLabelArity (z : S ⊕ (I ⊕ Bool)) : ℕ := (W).seamArity (graftPlus A P z)
lemma graftLabelArity_old (s : S) : graftLabelArity A P d q hi hp hm (.inl s)=arity s :=
  A.portAt_arity s true
lemma graftLabelArity_short (b : Bool) : graftLabelArity A P d q hi hp hm (.inr (.inr b))=arity q := by
  have h := congrArg (fun z : F × List F => z.2.length) (hp b)
  simp only [portSignature,Decoration.signature,Decoration.children,
    PortAssembly.seamSignature,List.length_ofFn] at h
  exact h

lemma graft_old_color (s : S) (i : Option (Fin (arity s))) :
    (C).facet ⟨graftPlus A P (.inl s),
      i.map (finCongr (graftLabelArity_old A P d q hi hp hm s).symm)⟩=A.facet ⟨s,i⟩ := by
  change (A.decoration (A.portAt true s).val.1).portColor (A.portAt true s).val.2 _=_
  erw [A.decoration_portColor]
  have he := A.attach_portAt s true
  cases i with
  | none => exact congrArg (fun s => A.facet ⟨s,none⟩) (congrArg Prod.fst he)
  | some i =>
    have haux {s t : S} (h : s=t) (i : Fin (arity s)) (j : Fin (arity t))
        (hij : i.val=j.val) : A.facet ⟨s,some i⟩=A.facet ⟨t,some j⟩ := by
      subst t
      congr 2
      exact congrArg some (Fin.ext hij)
    exact haux (congrArg Prod.fst he) _ i rfl

lemma graft_short_color (b : Bool) (i : Option (Fin (arity q))) :
    (C).facet ⟨graftPlus A P (.inr (.inr b)),
      i.map (finCongr (graftLabelArity_short A P d q hi hp hm b).symm)⟩=A.facet ⟨q,i⟩ := by
  cases i with
  | none => exact congrArg Prod.fst (hp b)
  | some i =>
    have h := congrArg Prod.snd (hp b)
    change (d (P.plus (.inr b)).val.1).children (P.plus (.inr b)).val.2=
      List.ofFn (fun i => A.facet ⟨q,some i⟩) at h
    have he := congrArg (fun l : List F => l[i.val]?) h
    have ht : i.val<(kind (P.plus (.inr b)).val.1).arity (P.plus (.inr b)).val.2 :=
      (finCongr (graftLabelArity_short A P d q hi hp hm b).symm i).isLt
    simp only [Decoration.children,List.getElem?_ofFn,dif_pos ht,dif_pos i.isLt] at he
    exact Option.some.inj he

/-- Sides have complete positive-port coordinates. The arity is the ACTUAL
arity of that port, not merely a count inferred from endpoint names. -/
def graftSideEquiv :
    ((z : S ⊕ (I ⊕ Bool)) × Option (Fin (graftLabelArity A P d q hi hp hm z))) ≃
      Side (W).Seam (W).seamArity :=
  Equiv.sigmaCongr (graftPlus A P) (fun _ => Equiv.refl _)
end IntegralCharacterVarieties.OccurrenceIncidence
end

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical Matrix
open VertexTable
variable {F S V W I R : Type} {arity : S → ℕ} [CommRing R]
    (A : PortAssembly F S V arity) {kind : W → Kind}
    (P : PortPatch kind I Bool Bool) (d : (w : W) → Decoration (kind w) F)
    (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q)
local notation "C" => graftAssembly A P d q hi hp hm
local notation "E" => graftSideEquiv A P d q hi hp hm
local notation "a" => graftLabelArity A P d q hi hp hm
variable (rank : F → ℕ)
abbrev FacetUnit (f : F) := (Matrix (Fin (rank f)) (Fin (rank f)) R)ˣ

def graftLabelValues (old : (s : Side S arity) → FacetUnit (R:=R) rank (A.facet s))
    (short : Bool → (i : Option (Fin (arity q))) → FacetUnit (R:=R) rank (A.facet ⟨q,i⟩))
    (z : S ⊕ (I ⊕ Bool)) (i : Option (Fin (a z))) :
    FacetUnit (R:=R) rank ((C).facet (E ⟨z,i⟩)) := by
  rcases z with s|(j|b)
  · let h := graftLabelArity_old A P d q hi hp hm s
    let j := i.map (finCongr h)
    have hj : j.map (finCongr h.symm)=i := by
      cases i with
      | none => rfl
      | some i => simp only [j,Option.map_some]; congr 1
    have hc := graft_old_color A P d q hi hp hm s j
    erw [hj] at hc
    exact cast (congrArg (FacetUnit (R:=R) rank) hc.symm) (old ⟨s,j⟩)
  · exact 1
  · let h := graftLabelArity_short A P d q hi hp hm b
    let j := i.map (finCongr h)
    have hj : j.map (finCongr h.symm)=i := by
      cases i with
      | none => rfl
      | some i => simp only [j,Option.map_some]; congr 1
    have hc := graft_short_color A P d q hi hp hm b j
    erw [hj] at hc
    exact cast (congrArg (FacetUnit (R:=R) rank) hc.symm) (short b j)

def graftSideValues (old : (s : Side S arity) → FacetUnit (R:=R) rank (A.facet s))
    (short : Bool → (i : Option (Fin (arity q))) → FacetUnit (R:=R) rank (A.facet ⟨q,i⟩))
    (s : Side (graftWiring A P d q hi hp hm).Seam (graftWiring A P d q hi hp hm).seamArity) :
    FacetUnit (R:=R) rank ((C).facet s) :=
  Equiv.piCongrLeft (fun s => FacetUnit (R:=R) rank ((C).facet s)) (E)
    (fun v => graftLabelValues A P d q hi hp hm rank old short v.1 v.2) s

end IntegralCharacterVarieties.OccurrenceIncidence
end

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical Matrix
open VertexTable SurfacePresentation.Diagram
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
abbrev doubledSideEquiv :=
  graftSideEquiv A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl)

local notation "E" => doubledSideEquiv A q B

lemma oldEmbedding_coord (s : S) (i : Option (Fin (arity s))) :
    oldEmbedding A q B ⟨s,i⟩=E ⟨.inl s,i.map (finCongr (A.portAt_arity s true).symm)⟩ := by
  apply sideNumber_injective
  change sideNumber (A.toWiring.sumSides B.doubleWiring (.inl (A.wiringSides ⟨s,i⟩)))=_
  rw [A.toWiring.sumSides_number_left]
  have h := A.wiringSides_number ⟨s,i⟩
  have hh := congrArg (fun x => (sumPortAt A.kind (sumKind B.kind (mirrorKind B.kind)) true
    (.inl x.1),x.2)) h
  refine hh.trans ?_
  cases i <;> rfl

end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
end

namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
lemma oldEmbedding_color (a : Side S arity) :
    (A.graftBand q B).facet (oldEmbedding A q B a)=A.facet a := by
  rcases a with ⟨s,i⟩
  rw [oldEmbedding_coord]
  exact graft_old_color A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl) s i
lemma next_pow_color (a : Side (base A q B).Seam (base A q B).seamArity) (n : ℕ) :
    (A.graftBand q B).facet (((next A q B)^n) a)=(A.graftBand q B).facet a := by
  exact (A.graftBand q B).vertexAssembly.corners.boundaryNext_iterate_facet a n
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft

noncomputable section
namespace IntegralCharacterVarieties.CutCircleIndex
open scoped Classical
variable {F G : Type} (n : F → ℕ) (p : F)
def facet : Label (G:=G) n → F ⊕ G
  | .inl ⟨f,_⟩ => .inl f
  | .inr (.inl _) => .inl p
  | .inr (.inr g) => .inr g
lemma enumeration_facet (f : F ⊕ G) (i : Fin (count n p f)) :
    facet n p (enumeration n p ⟨f,i⟩)=f := by
  cases f with
  | inl f =>
    refine Fin.addCases (motive:=fun i : Fin (n f+extra p f) =>
      facet n p (enumeration n p ⟨Sum.inl f,i⟩)=Sum.inl f) ?_ ?_ i
    · intro j
      rw [enumeration_old]
      rfl
    · intro j
      by_cases h : f=p
      · subst f
        have hj : j.val=0 := by
          have he : extra p p=1 := by simp [extra]
          have hi : j.val<1 := lt_of_lt_of_le j.isLt he.le
          omega
        have hh : j=⟨0,by simp [extra]⟩ := Fin.ext hj
        subst j
        exact congrArg (facet n p) (enumeration_mirror n p)
      · have hh : extra p f=0 := by simp [extra,h]
        exact (Fin.elim0 (j.cast hh))
  | inr g =>
    have hi : i=⟨0,Nat.zero_lt_one⟩ := @Subsingleton.elim (Fin 1) inferInstance _ _
    subst i
    rw [enumeration_fresh]
    rfl
end IntegralCharacterVarieties.CutCircleIndex
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_BandIncidence
attribute [-instance] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.finiteSeam
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.attach_portAt _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_signature _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.children_length _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_children _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_portColor _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_signature _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.input_endpoint _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_endpoint _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.output_endpoint _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.coe_stripFinset _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.doubleAssembly_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.mem_stripFinset _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.splitting_after_children_false _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.splitting_after_children_true _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.splitting_before_children_false _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.splitting_before_children_true _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.splitting_branch_children_false _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.splitting_branch_children_true _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.familyEnd_mate _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.graftPerm_apply _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.mirrorPortAt_arity _root_.OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.sideCircle_boundary _root_.OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.sideCircle_next _root_.OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.sideCircle_prev
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
open VertexTable

/-- Three old subintervals and one transverse identity connection. This is the intermediate inverse handle cut, before the two-flag gallery replaces the identity connection by proper lower strips. No fresh facet is introduced. -/
abbrev BandCutSeam (S : Type) := (S × Fin 3) ⊕ Unit
abbrev BandCutVertex (V S : Type) (q : S) := V ⊕ (({s : S // s ≠ q} × Bool) ⊕ Bool)
abbrev bandCutArity {S : Type} (arity : S → ℕ) : BandCutSeam S → ℕ
  | .inl (s,_) => arity s
  | .inr _ => 1

variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)

abbrev bandCutKind : BandCutVertex V S q → Kind
  | .inl v => A.kind v
  | .inr (.inl (s,_)) => .passage (arity s) .continuation
  | .inr (.inr b) => .splitting 0 (arity q) 0 b

def bandCutSplitPort : Bool → SplitPort → LocalPort (BandCutVertex V S q) (A.bandCutKind q)
  | false,p => ⟨.inr (.inr false),p⟩
  | true,p => ⟨.inr (.inr true),p⟩

def bandCutInteriorPort (s : S) (b p : Bool) : LocalPort (BandCutVertex V S q) (A.bandCutKind q) :=
  if h : s=q then A.bandCutSplitPort q b (if p=b then .branch else .after)
  else ⟨.inr (.inl (⟨s,h⟩,b)),p⟩

def bandCutAttachTo : LocalPort (BandCutVertex V S q) (A.bandCutKind q) → BandCutSeam S × Bool
  | ⟨.inl v,p⟩ => (.inl ((A.attach ⟨v,p⟩).1,if (A.attach ⟨v,p⟩).2 then 2 else 0),(A.attach ⟨v,p⟩).2)
  | ⟨.inr (.inl (s,false)),false⟩ => (.inl (s,0),true)
  | ⟨.inr (.inl (s,false)),true⟩ => (.inl (s,1),false)
  | ⟨.inr (.inl (s,true)),false⟩ => (.inl (s,1),true)
  | ⟨.inr (.inl (s,true)),true⟩ => (.inl (s,2),false)
  | ⟨.inr (.inr false),.before⟩ => (.inr (),true)
  | ⟨.inr (.inr false),.after⟩ => (.inl (q,1),false)
  | ⟨.inr (.inr false),.branch⟩ => (.inl (q,0),true)
  | ⟨.inr (.inr true),.before⟩ => (.inr (),false)
  | ⟨.inr (.inr true),.after⟩ => (.inl (q,1),true)
  | ⟨.inr (.inr true),.branch⟩ => (.inl (q,2),false)

def bandCutAttachFrom : BandCutSeam S × Bool → LocalPort (BandCutVertex V S q) (A.bandCutKind q)
  | (.inr (),e) => A.bandCutSplitPort q (!e) .before
  | (.inl (s,k),e) =>
    if k=0 then
      if e then A.bandCutInteriorPort q s false false
      else ⟨.inl (A.attach.symm (s,false)).1,(A.attach.symm (s,false)).2⟩
    else if k=1 then
      if e then A.bandCutInteriorPort q s true false
      else A.bandCutInteriorPort q s false true
    else
      if e then ⟨.inl (A.attach.symm (s,true)).1,(A.attach.symm (s,true)).2⟩
      else A.bandCutInteriorPort q s true true

/-- The two sides of the inverse band belong to the SAME original parent surface. All child occurrences, including repeated old facets, remain literal. -/
def bandCutFacet : Side (BandCutSeam S) (bandCutArity arity) → F
  | ⟨.inl (s,_),c⟩ => A.facet ⟨s,c⟩
  | ⟨.inr (),_⟩ => A.facet ⟨q,none⟩
end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
open VertexTable
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)

lemma bandCutAttach_interior (s : S) (b p : Bool) :
    A.bandCutAttachTo q (A.bandCutInteriorPort q s b p)=
      (.inl (s,if b then (if p then 2 else 1) else (if p then 1 else 0)),!p) := by
  by_cases h : s=q
  · subst s
    rw [bandCutInteriorPort,dif_pos rfl]
    cases b <;> cases p <;> simp! [bandCutAttachTo,bandCutSplitPort]
  · rw [bandCutInteriorPort,dif_neg h]
    cases b <;> cases p <;> simp! [bandCutAttachTo,bandCutSplitPort]

lemma bandCutAttach_outer (v : V) (p : (A.kind v).table.Port) :
    A.bandCutAttachTo q ⟨.inl v,p⟩=(.inl ((A.attach ⟨v,p⟩).1,
      if (A.attach ⟨v,p⟩).2 then 2 else 0),(A.attach ⟨v,p⟩).2) := rfl

lemma bandCutAttach_left : Function.LeftInverse (A.bandCutAttachFrom q) (A.bandCutAttachTo q) := by
  rintro ⟨v,p⟩
  rcases v with v|⟨⟨s,b⟩|b⟩
  · change A.bandCutAttachFrom q (.inl ((A.attach ⟨v,p⟩).1,
      if (A.attach ⟨v,p⟩).2 then 2 else 0),(A.attach ⟨v,p⟩).2)=_
    let f : LocalPort V A.kind → LocalPort (BandCutVertex V S q) (A.bandCutKind q) :=
      fun u => ⟨.inl u.1,u.2⟩
    have h := congrArg f (A.attach.symm_apply_apply ⟨v,p⟩)
    cases he : (A.attach ⟨v,p⟩).2
    · change f (A.attach.symm ((A.attach ⟨v,p⟩).1,false))=f ⟨v,p⟩
      rw [show ((A.attach ⟨v,p⟩).1,false)=A.attach ⟨v,p⟩ from Prod.ext rfl he.symm]
      exact h
    · change f (A.attach.symm ((A.attach ⟨v,p⟩).1,true))=f ⟨v,p⟩
      rw [show ((A.attach ⟨v,p⟩).1,true)=A.attach ⟨v,p⟩ from Prod.ext rfl he.symm]
      exact h

  · obtain ⟨s,hs⟩ := s
    cases b <;> cases p <;>
      simp! [bandCutAttachTo,bandCutAttachFrom,bandCutInteriorPort,hs]
  · cases b <;> cases p <;>
      simp [bandCutAttachTo,bandCutAttachFrom,bandCutInteriorPort,bandCutSplitPort]

lemma bandCutAttach_right : Function.RightInverse (A.bandCutAttachFrom q) (A.bandCutAttachTo q) := by
  rintro ⟨s,e⟩
  rcases s with ⟨s,k⟩|u
  · rcases (show k=0 ∨ k=1 ∨ k=2 by fin_cases k <;> decide) with rfl|rfl|rfl <;>
      cases e <;> simp [bandCutAttachFrom,bandCutAttach_interior,bandCutAttach_outer]

  · cases u
    cases e <;> rfl

def bandCutAttach : LocalPort (BandCutVertex V S q) (A.bandCutKind q) ≃ BandCutSeam S × Bool where
  toFun := A.bandCutAttachTo q
  invFun := A.bandCutAttachFrom q
  left_inv := A.bandCutAttach_left q
  right_inv := A.bandCutAttach_right q

end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
open VertexTable
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)

lemma bandCutEndpoint (p : LocalPort (BandCutVertex V S q) (A.bandCutKind q)) :
    (A.bandCutAttach q p).2=(A.bandCutKind q p.1).table.endpoint p.2 := by
  obtain ⟨v,p⟩ := p
  rcases v with v|⟨⟨s,b⟩|b⟩
  · exact A.endpoint ⟨v,p⟩
  · cases b <;> cases p <;> rfl
  · cases b <;> cases p <;> rfl

lemma bandCutCount (p : LocalPort (BandCutVertex V S q) (A.bandCutKind q)) :
    bandCutArity arity (A.bandCutAttach q p).1=(A.bandCutKind q p.1).arity p.2 := by
  obtain ⟨v,p⟩ := p
  rcases v with v|⟨⟨s,b⟩|b⟩
  · exact A.count ⟨v,p⟩
  · cases b <;> cases p <;> rfl
  · cases b <;> cases p <;>
      simp [bandCutAttach,bandCutAttachTo,bandCutArity,bandCutKind,Kind.arity]

@[simp] lemma bandCut_fin_transport {n m : ℕ} (h : n=m) (i : Fin n) :
    ((h ▸ i : Fin m)).val=i.val := by subst m; rfl

abbrev bandCutPorts : PortAssembly F (BandCutSeam S) (BandCutVertex V S q) (bandCutArity arity) where
  kind := A.bandCutKind q
  attach := A.bandCutAttach q
  endpoint := A.bandCutEndpoint q
  count := A.bandCutCount q
  facet := A.bandCutFacet q
  facetContinuation := by
    rintro ⟨v,p,c⟩
    rcases v with v|⟨⟨s,b⟩|b⟩
    · exact A.facetContinuation ⟨v,p,c⟩
    · cases b <;> cases p <;> cases c <;> rfl
    · cases b <;> cases p with
      | before =>
        cases c with
        | none => rfl
        | some c =>
          rcases c with a|j|a
          · exact a.elim0
          · rfl
          · exact a.elim0
      | after =>
        cases c with
        | none => rfl
        | some c =>
          rcases c with a|j|a
          · exact a.elim0
          · apply congrArg (fun j : Fin (arity q) => A.facet ⟨q,some j⟩)
            apply Fin.ext
            simp only [bandCut_fin_transport]
            change j.val = 0+j.val
            omega
          · exact a.elim0
      | branch =>
        cases c with
        | none => rfl
        | some j =>
          apply congrArg (fun j : Fin (arity q) => A.facet ⟨q,some j⟩)
          apply Fin.ext
          simp only [bandCut_fin_transport]
          change 0+j.val = j.val
          omega


end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)

/-- The oriented old boundary traverses three pieces. Only the middle parent piece at q is replaced by the child side of the inverse band. -/
def bandCutLong : Side S arity × Fin 3 → Side (BandCutSeam S) (bandCutArity arity)
  | (⟨s,none⟩,k) => if s=q ∧ k=1 then ⟨.inr (),some (0 : Fin 1)⟩ else ⟨.inl (s,k),none⟩
  | (⟨s,some c⟩,k) => ⟨.inl (s,k.rev),some c⟩

def bandCutShort (k : Fin 2) : Side (BandCutSeam S) (bandCutArity arity) :=
  if k=0 then ⟨.inl (q,1),none⟩ else ⟨.inr (),none⟩

def bandCutSideFrom : Side (BandCutSeam S) (bandCutArity arity) → (Side S arity × Fin 3) ⊕ Fin 2
  | ⟨.inl (s,k),none⟩ => if s=q ∧ k=1 then .inr 0 else .inl (⟨s,none⟩,k)
  | ⟨.inl (s,k),some c⟩ => .inl (⟨s,some c⟩,k.rev)
  | ⟨.inr (),none⟩ => .inr 1
  | ⟨.inr (),some _⟩ => .inl (⟨q,none⟩,1)

/-- Exhaustive side occurrence bijection. The new short boundary is additional, rather than a chosen list that might omit fresh-parent germs. -/
def bandCutSideEquiv : ((Side S arity × Fin 3) ⊕ Fin 2) ≃ Side (BandCutSeam S) (bandCutArity arity) where
  toFun := Sum.elim (bandCutLong q) (bandCutShort q)
  invFun := bandCutSideFrom q
  left_inv := by
    intro x
    rcases x with ⟨⟨s,c⟩,k⟩|k
    · cases c with
      | none =>
        by_cases h : s=q ∧ k=1
        · rcases h with ⟨rfl,rfl⟩
          simp [bandCutLong,bandCutSideFrom]
        · simp [bandCutLong,bandCutSideFrom,h]
      | some c => simp [bandCutLong,bandCutSideFrom]
    · rcases (show k=0 ∨ k=1 by fin_cases k <;> decide) with rfl|rfl <;>
        simp [bandCutShort,bandCutSideFrom]
  right_inv := by
    rintro ⟨s,c⟩
    rcases s with ⟨s,k⟩|u
    · cases c with
      | none =>
        by_cases h : s=q ∧ k=1
        · rcases h with ⟨rfl,rfl⟩
          simp [bandCutSideFrom,bandCutShort]
        · simp [bandCutSideFrom,bandCutLong,h]
      | some c => simp [bandCutSideFrom,bandCutLong]
    · cases u
      cases c with
      | none => simp [bandCutSideFrom,bandCutShort]
      | some c =>
        have h : c=(0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst c
        simp [bandCutSideFrom,bandCutLong]

lemma bandCutLong_facet (a : Side S arity) (k : Fin 3) :
    A.bandCutFacet q (bandCutLong q (a,k))=A.facet a := by
  rcases a with ⟨s,c⟩
  cases c with
  | none =>
    by_cases h : s=q ∧ k=1
    · rcases h with ⟨rfl,rfl⟩
      simp [bandCutLong,bandCutFacet]
    · simp [bandCutLong,h,bandCutFacet]
  | some c => rfl

lemma bandCutShort_facet (k : Fin 2) :
    A.bandCutFacet q (bandCutShort q k)=A.facet ⟨q,none⟩ := by
  unfold bandCutShort
  split <;> rfl
end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
open VertexTable
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)

def bandCutBeforeEnd : Bool → Option Unit → LocalEnd (BandCutVertex V S q) (A.bandCutKind q)
  | false,c => ⟨.inr (.inr false),.before,c.map (fun _ => .inr (.inl ()))⟩
  | true,c => ⟨.inr (.inr true),.before,c.map (fun _ => .inr (.inl ()))⟩
def bandCutAfterEnd : Bool → Option (Fin (arity q)) → LocalEnd (BandCutVertex V S q) (A.bandCutKind q)
  | false,c => ⟨.inr (.inr false),.after,c.map (fun j => .inr (.inl j))⟩
  | true,c => ⟨.inr (.inr true),.after,c.map (fun j => .inr (.inl j))⟩
def bandCutBranchEnd : Bool → Option (Fin (arity q)) → LocalEnd (BandCutVertex V S q) (A.bandCutKind q)
  | false,c => ⟨.inr (.inr false),.branch,c⟩
  | true,c => ⟨.inr (.inr true),.branch,c⟩

lemma bandCut_realize_continuation (s : {s : S // s ≠ q}) (b p : Bool) (c : Option (Fin (arity s))) :
    (A.bandCutPorts q).realize ⟨.inr (.inl (s,b)),p,c⟩=
      (⟨.inl (s,if b then (if p then 2 else 1) else (if p then 1 else 0)),c⟩,!p) := by
  cases b <;> cases p <;> cases c <;> rfl

lemma bandCut_realize_before (b : Bool) (c : Option Unit) :
    (A.bandCutPorts q).realize (A.bandCutBeforeEnd q b c)=
      (⟨.inr (),c.map (fun _ => (0 : Fin 1))⟩,!b) := by
  cases b <;> cases c with
  | none => rfl
  | some c =>
    rw [realize_apply]
    dsimp only [bandCutBeforeEnd,bandCutAfterEnd,Option.map_some]
    apply Prod.ext
    rotate_left
    · rfl
    · refine Sigma.ext (by rfl) ?_
      apply heq_of_eq
      apply congrArg some
      exact Subsingleton.elim (α:=Fin 1) _ _

lemma bandCut_realize_after (b : Bool) (c : Option (Fin (arity q))) :
    (A.bandCutPorts q).realize (A.bandCutAfterEnd q b c)=
      (⟨.inl (q,1),c⟩,b) := by
  cases b <;> cases c with
  | none => rfl
  | some c =>
    rw [realize_apply]
    dsimp only [bandCutBeforeEnd,bandCutAfterEnd,Option.map_some]
    apply Prod.ext
    rotate_left
    · rfl
    · refine Sigma.ext (by rfl) ?_
      apply heq_of_eq
      apply congrArg some
      apply Fin.ext
      simp only [childEquiv]
      change 0+c.val=c.val
      omega

lemma bandCut_realize_branch (b : Bool) (c : Option (Fin (arity q))) :
    (A.bandCutPorts q).realize (A.bandCutBranchEnd q b c)=
      (⟨.inl (q,if b then 2 else 0),c⟩,!b) := by
  cases b <;> cases c <;> rfl

lemma bandCut_mate_realize (x : LocalEnd (BandCutVertex V S q) (A.bandCutKind q)) :
    (A.bandCutPorts q).vertexAssembly.corners.mate ((A.bandCutPorts q).realize x)=
      (A.bandCutPorts q).realize (localMate x) := by
  change (A.bandCutPorts q).realize
    (localMate ((A.bandCutPorts q).realize.symm ((A.bandCutPorts q).realize x)))=_
  rw [Equiv.symm_apply_apply]

lemma bandCut_mate_middle (b : Bool) (c : Option (Fin (arity q))) :
    (A.bandCutPorts q).vertexAssembly.corners.mate (⟨.inl (q,1),c⟩,b)=
      match c with
      | none => (⟨.inr (),none⟩,!b)
      | some j => (⟨.inl (q,if b then 2 else 0),some j⟩,!b) := by
  rw [← A.bandCut_realize_after q b c,A.bandCut_mate_realize]
  cases c with
  | none =>
    have h : localMate (A.bandCutAfterEnd q b none)=A.bandCutBeforeEnd q b none := by cases b <;> rfl
    rw [h,A.bandCut_realize_before]
    rfl
  | some j =>
    have h : localMate (A.bandCutAfterEnd q b (some j))=A.bandCutBranchEnd q b (some j) := by cases b <;> rfl
    rw [h,A.bandCut_realize_branch]

lemma bandCut_mate_outer_piece (b : Bool) (c : Option (Fin (arity q))) :
    (A.bandCutPorts q).vertexAssembly.corners.mate (⟨.inl (q,if b then 2 else 0),c⟩,!b)=
      match c with
      | none => (⟨.inr (),some (0 : Fin 1)⟩,!b)
      | some j => (⟨.inl (q,1),some j⟩,b) := by
  rw [← A.bandCut_realize_branch q b c,A.bandCut_mate_realize]
  cases c with
  | none =>
    have h : localMate (A.bandCutBranchEnd q b none)=A.bandCutBeforeEnd q b (some ()) := by cases b <;> rfl
    rw [h,A.bandCut_realize_before]
    rfl
  | some j =>
    have h : localMate (A.bandCutBranchEnd q b (some j))=A.bandCutAfterEnd q b (some j) := by cases b <;> rfl
    rw [h,A.bandCut_realize_after]

lemma bandCut_mate_band (b : Bool) (c : Option (Fin 1)) :
    (A.bandCutPorts q).vertexAssembly.corners.mate (⟨.inr (),c⟩,!b)=
      match c with
      | none => (⟨.inl (q,1),none⟩,b)
      | some _ => (⟨.inl (q,if b then 2 else 0),none⟩,!b) := by
  cases c with
  | none =>
    have he := A.bandCut_realize_before q b none
    simp only [Option.map_none] at he
    rw [← he,A.bandCut_mate_realize]
    have h : localMate (A.bandCutBeforeEnd q b none)=A.bandCutAfterEnd q b none := by cases b <;> rfl
    rw [h,A.bandCut_realize_after]
  | some j =>
    have hj : j=(0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst j
    have he := A.bandCut_realize_before q b (some ())
    simp only [Option.map_some] at he
    rw [← he,A.bandCut_mate_realize]
    have h : localMate (A.bandCutBeforeEnd q b (some ()))=A.bandCutBranchEnd q b none := by cases b <;> rfl
    rw [h,A.bandCut_realize_branch]
end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly

namespace IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly
open scoped Classical
open VertexTable
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)

def bandCutOuter (g : Germ S arity) : Germ (BandCutSeam S) (bandCutArity arity) :=
  (⟨.inl (g.1.1,if g.2 then 2 else 0),g.1.2⟩,g.2)

lemma bandCut_mate_outer (g : Germ S arity) :
    (A.bandCutPorts q).vertexAssembly.corners.mate (bandCutOuter g)=
      bandCutOuter (A.vertexAssembly.corners.mate g) := by
  have hh := A.bandCut_mate_realize q ⟨.inl (A.realize.symm g).1,(A.realize.symm g).2⟩
  change (A.bandCutPorts q).vertexAssembly.corners.mate
    (bandCutOuter (A.realize (A.realize.symm g)))=
      bandCutOuter (A.realize (localMate (A.realize.symm g))) at hh
  rw [A.realize.apply_symm_apply] at hh
  exact hh

lemma bandCut_mate_continuation (s : {s : S // s ≠ q}) (b : Bool) (c : Option (Fin (arity s))) :
    (A.bandCutPorts q).vertexAssembly.corners.mate
      (⟨.inl (s,if b then 1 else 0),c⟩,true)=
        (⟨.inl (s,if b then 2 else 1),c⟩,false) := by
  have hh := A.bandCut_mate_realize q ⟨.inr (.inl (s,b)),false,c⟩
  have hm : localMate (⟨.inr (.inl (s,b)),false,c⟩ : LocalEnd _ (A.bandCutKind q))=
      ⟨.inr (.inl (s,b)),true,c⟩ := by cases b <;> cases c <;> rfl
  rw [hm,A.bandCut_realize_continuation,A.bandCut_realize_continuation] at hh
  simpa using hh

lemma bandCut_mate_continuation_back (s : {s : S // s ≠ q}) (b : Bool) (c : Option (Fin (arity s))) :
    (A.bandCutPorts q).vertexAssembly.corners.mate
      (⟨.inl (s,if b then 2 else 1),c⟩,false)=
        (⟨.inl (s,if b then 1 else 0),c⟩,true) := by
  have hh := congrArg (A.bandCutPorts q).vertexAssembly.corners.mate
    (A.bandCut_mate_continuation q s b c)
  rw [(A.bandCutPorts q).vertexAssembly.corners.involutive] at hh
  exact hh.symm

lemma bandCutLong_start (a : Side S arity) :
    start (bandCutLong q (a,0))=bandCutOuter (start a) := by
  rcases a with ⟨s,c⟩
  cases c <;> simp [bandCutLong,start,positive,bandCutOuter]
  rw [if_neg (by intro h; exact (by decide : (0:Fin 3) ≠ 1) h.2)]

lemma bandCutLong_finish (a : Side S arity) :
    finish (bandCutLong q (a,2))=bandCutOuter (finish a) := by
  rcases a with ⟨s,c⟩
  cases c <;> simp [bandCutLong,finish,positive,bandCutOuter]
  rw [if_neg (by intro h; exact (by decide : (2:Fin 3) ≠ 1) h.2)]

lemma bandCut_next_last (a : Side S arity) :
    (A.bandCutPorts q).vertexAssembly.corners.boundaryNext (bandCutLong q (a,2))=
      bandCutLong q (A.vertexAssembly.corners.boundaryNext a,0) := by
  change ((A.bandCutPorts q).vertexAssembly.corners.mate (finish _)).1=_
  rw [bandCutLong_finish,bandCut_mate_outer,A.vertexAssembly.corners.mate_finish,
    ← bandCutLong_start]
  rfl

lemma bandCut_next_first (a : Side S arity) :
    (A.bandCutPorts q).vertexAssembly.corners.boundaryNext (bandCutLong q (a,0))=
      bandCutLong q (a,1) := by
  rcases a with ⟨s,c⟩
  by_cases hs : s=q
  · subst s
    cases c with
    | none =>
      simpa [Corners.boundaryNext,bandCutLong,finish,positive] using
        congrArg Prod.fst (A.bandCut_mate_outer_piece q false none)
    | some j =>
      simpa [Corners.boundaryNext,bandCutLong,finish,positive] using
        congrArg Prod.fst (A.bandCut_mate_outer_piece q true (some j))
  · cases c with
    | none =>
      simpa [Corners.boundaryNext,bandCutLong,finish,positive,hs] using
        congrArg Prod.fst (A.bandCut_mate_continuation q ⟨s,hs⟩ false none)
    | some j =>
      simpa [Corners.boundaryNext,bandCutLong,finish,positive,hs] using
        congrArg Prod.fst (A.bandCut_mate_continuation_back q ⟨s,hs⟩ true (some j))

lemma bandCut_next_second (a : Side S arity) :
    (A.bandCutPorts q).vertexAssembly.corners.boundaryNext (bandCutLong q (a,1))=
      bandCutLong q (a,2) := by
  rcases a with ⟨s,c⟩
  by_cases hs : s=q
  · subst s
    cases c with
    | none =>
      simpa [Corners.boundaryNext,bandCutLong,finish,positive] using
        congrArg Prod.fst (A.bandCut_mate_band q true (some 0))
    | some j =>
      simpa [Corners.boundaryNext,bandCutLong,finish,positive] using
        congrArg Prod.fst (A.bandCut_mate_middle q false (some j))
  · cases c with
    | none =>
      simpa [Corners.boundaryNext,bandCutLong,finish,positive,hs] using
        congrArg Prod.fst (A.bandCut_mate_continuation q ⟨s,hs⟩ true none)
    | some j =>
      simpa [Corners.boundaryNext,bandCutLong,finish,positive,hs] using
        congrArg Prod.fst (A.bandCut_mate_continuation_back q ⟨s,hs⟩ false (some j))

lemma bandCut_next_short (k : Fin 2) :
    (A.bandCutPorts q).vertexAssembly.corners.boundaryNext (bandCutShort q k)=
      bandCutShort q ⟨(k.val+1)%2, Nat.mod_lt _ (by decide)⟩ := by
  rcases (show k=0 ∨ k=1 by fin_cases k <;> decide) with rfl|rfl
  · simpa [Corners.boundaryNext,bandCutShort,finish,positive] using
      congrArg Prod.fst (A.bandCut_mate_middle q true none)
  · simpa [Corners.boundaryNext,bandCutShort,finish,positive] using
      congrArg Prod.fst (A.bandCut_mate_band q false none)
end IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_BandCutTopology
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.attach_portAt _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_signature _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.doubleAssembly_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.graftPerm_apply _root_.OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.sideCircle_boundary _root_.OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.sideCircle_next _root_.OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.sideCircle_prev
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence PortAssembly
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)

abbrev bandCutParent : F := D.ports.facet ⟨q,none⟩

def bandCutExtra (f : F) : ℕ := if f=D.bandCutParent q then 1 else 0

def bandCutBoundaryCount (f : F) : ℕ := D.boundaryCount f + D.bandCutExtra q f

def bandCutBoundaryLength (f : F) (b : Fin (D.bandCutBoundaryCount q f)) : ℕ :=
  Sum.elim (fun b => D.boundaryLength f b * 3) (fun _ => 2)
    ((finSumFinEquiv (m:=D.boundaryCount f) (n:=D.bandCutExtra q f)).symm b)

lemma bandCutExtra_eq (f : F) (j : Fin (D.bandCutExtra q f)) : f=D.bandCutParent q := by
  by_contra h
  have := j.isLt
  simp [bandCutExtra,h] at this

/-- There is exactly one additional boundary, at the selected parent facet. -/
def bandCutExtraPositions :
    ((f : F) × (_ : Fin (D.bandCutExtra q f)) × Fin 2) ≃ Fin 2 where
  toFun x := x.2.2
  invFun k := ⟨D.bandCutParent q,⟨0,by simp [bandCutExtra]⟩,k⟩
  left_inv := by
    rintro ⟨f,j,k⟩
    have h := D.bandCutExtra_eq q f j
    subst f
    have hj : j=⟨0,by simp [bandCutExtra]⟩ := by
      apply Fin.ext
      change j.val = 0
      have hjlt : j.val < 1 := by simpa [bandCutExtra] using j.isLt
      omega
    subst j
    rfl
  right_inv _ := rfl

/-- Divide each old boundary index into its old side and its phase. -/
def bandCutTriplePositions :
    ((f : F) × (b : Fin (D.boundaryCount f)) × Fin (D.boundaryLength f b*3)) ≃
      ((f : F) × (b : Fin (D.boundaryCount f)) × Fin (D.boundaryLength f b)) × Fin 3 where
  toFun x := (⟨x.1,x.2.1,x.2.2.divNat⟩,x.2.2.modNat)
  invFun x := ⟨x.1.1,x.1.2.1,finProdFinEquiv (x.1.2.2,x.2)⟩
  left_inv := by
    rintro ⟨f,b,i⟩
    exact congrArg (fun j => (⟨f,b,j⟩ :
      ((f : F) × (b : Fin (D.boundaryCount f)) × Fin (D.boundaryLength f b*3))))
      (finProdFinEquiv.apply_symm_apply i)
  right_inv := by
    rintro ⟨⟨f,b,i⟩,j⟩
    exact congrArg (fun p : Fin (D.boundaryLength f b) × Fin 3 =>
      ((⟨f,b,p.1⟩ : ((f : F) × (b : Fin (D.boundaryCount f)) × Fin (D.boundaryLength f b))),p.2))
      (finProdFinEquiv.symm_apply_apply (i,j))

def bandCutBoundaryPositions :
    ((f : F) × (b : Fin (D.bandCutBoundaryCount q f)) × Fin (D.bandCutBoundaryLength q f b)) ≃
      (Side S arity × Fin 3) ⊕ Fin 2 :=
  (Equiv.sigmaCongrRight (fun f => (Equiv.sigmaCongrLeft
    (finSumFinEquiv (m:=D.boundaryCount f) (n:=D.bandCutExtra q f)).symm).trans
      (Equiv.sumSigmaDistrib (fun x => Fin (Sum.elim
        (fun b => D.boundaryLength f b*3) (fun _ => 2) x))))).trans
    ((Equiv.sigmaSumDistrib _ _).trans
      (Equiv.sumCongr (D.bandCutTriplePositions.trans (Equiv.prodCongr D.boundarySide (Equiv.refl _)))
        (D.bandCutExtraPositions q)))

def bandCutBoundarySide :
    ((f : F) × (b : Fin (D.bandCutBoundaryCount q f)) × Fin (D.bandCutBoundaryLength q f b)) ≃
      Side (BandCutSeam S) (bandCutArity arity) :=
  (D.bandCutBoundaryPositions q).trans (bandCutSideEquiv q)
end IntegralCharacterVarieties.SurfacePresentation.Diagram

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence PortAssembly
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)

@[simp] lemma bandCutBoundaryLength_old (f : F) (b : Fin (D.boundaryCount f)) :
    D.bandCutBoundaryLength q f (finSumFinEquiv (.inl b)) = D.boundaryLength f b*3 := by
  simp [bandCutBoundaryLength]

@[simp] lemma bandCutBoundaryLength_new (f : F) (j : Fin (D.bandCutExtra q f)) :
    D.bandCutBoundaryLength q f (finSumFinEquiv (.inr j)) = 2 := by
  simp [bandCutBoundaryLength]

lemma bandCutBoundarySide_old (f : F) (b : Fin (D.boundaryCount f))
    (i : Fin (D.boundaryLength f b*3)) :
    D.bandCutBoundarySide q ⟨f,finSumFinEquiv (.inl b),
      Fin.cast (D.bandCutBoundaryLength_old q f b).symm i⟩ =
      bandCutLong q (D.boundarySide ⟨f,b,i.divNat⟩,i.modNat) := by
  have he : (⟨(finSumFinEquiv (m:=D.boundaryCount f) (n:=D.bandCutExtra q f)).symm
      (finSumFinEquiv (.inl b)), Fin.cast (D.bandCutBoundaryLength_old q f b).symm i⟩ :
      (x : Fin (D.boundaryCount f) ⊕ Fin (D.bandCutExtra q f)) ×
        Fin (Sum.elim (fun b => D.boundaryLength f b*3) (fun _ => 2) x)) = ⟨.inl b,i⟩ := by
    refine Sigma.ext (Equiv.symm_apply_apply _ _) ?_
    exact (Fin.heq_ext_iff (D.bandCutBoundaryLength_old q f b)).mpr rfl
  exact congrArg (fun z => (bandCutSideEquiv q)
    ((Equiv.sumCongr (D.bandCutTriplePositions.trans
      (Equiv.prodCongr D.boundarySide (Equiv.refl _))) (D.bandCutExtraPositions q))
        ((Equiv.sigmaSumDistrib _ _) ⟨f,(Equiv.sumSigmaDistrib (fun x =>
          Fin (Sum.elim (fun b => D.boundaryLength f b*3) (fun _ => 2) x))) z⟩))) he


lemma bandCutBoundarySide_new (f : F) (j : Fin (D.bandCutExtra q f)) (i : Fin 2) :
    D.bandCutBoundarySide q ⟨f,finSumFinEquiv (.inr j),
      Fin.cast (D.bandCutBoundaryLength_new q f j).symm i⟩ =
      bandCutShort q i := by
  have he : (⟨(finSumFinEquiv (m:=D.boundaryCount f) (n:=D.bandCutExtra q f)).symm
      (finSumFinEquiv (.inr j)), Fin.cast (D.bandCutBoundaryLength_new q f j).symm i⟩ :
      (x : Fin (D.boundaryCount f) ⊕ Fin (D.bandCutExtra q f)) ×
        Fin (Sum.elim (fun b => D.boundaryLength f b*3) (fun _ => 2) x)) = ⟨.inr j,i⟩ := by
    refine Sigma.ext (Equiv.symm_apply_apply _ _) ?_
    exact (Fin.heq_ext_iff (D.bandCutBoundaryLength_new q f j)).mpr rfl
  exact congrArg (fun z => (bandCutSideEquiv q)
    ((Equiv.sumCongr (D.bandCutTriplePositions.trans
      (Equiv.prodCongr D.boundarySide (Equiv.refl _))) (D.bandCutExtraPositions q))
        ((Equiv.sigmaSumDistrib _ _) ⟨f,(Equiv.sumSigmaDistrib (fun x =>
          Fin (Sum.elim (fun b => D.boundaryLength f b*3) (fun _ => 2) x))) z⟩))) he


lemma bandCutBoundaryPositive (f : F) (b : Fin (D.bandCutBoundaryCount q f)) :
    0 < D.bandCutBoundaryLength q f b := by
  obtain ⟨b|j,rfl⟩ := (finSumFinEquiv (m:=D.boundaryCount f) (n:=D.bandCutExtra q f)).surjective b
  · rw [bandCutBoundaryLength_old]
    have := D.boundaryPositive f b
    omega
  · rw [bandCutBoundaryLength_new]
    decide

lemma bandCutBoundaryFacet (f : F) (b : Fin (D.bandCutBoundaryCount q f))
    (i : Fin (D.bandCutBoundaryLength q f b)) :
    (D.ports.bandCutPorts q).facet (D.bandCutBoundarySide q ⟨f,b,i⟩)=f := by
  obtain ⟨b|j,rfl⟩ := (finSumFinEquiv (m:=D.boundaryCount f) (n:=D.bandCutExtra q f)).surjective b
  · obtain ⟨i,rfl⟩ := (finCongr (D.bandCutBoundaryLength_old q f b).symm).surjective i
    rw [finCongr_apply,bandCutBoundarySide_old]
    exact (D.ports.bandCutLong_facet q _ _).trans (D.boundaryFacet f b i.divNat)
  · obtain ⟨i,rfl⟩ := (finCongr (D.bandCutBoundaryLength_new q f j).symm).surjective i
    rw [finCongr_apply,bandCutBoundarySide_new]
    exact (D.ports.bandCutShort_facet q _).trans (D.bandCutExtra_eq q f j).symm
end IntegralCharacterVarieties.SurfacePresentation.Diagram

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence PortAssembly

lemma tripled_next_zero {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (⟨((finProdFinEquiv (i,(0:Fin 3))).val+1) % (m*3),Nat.mod_lt _ (by omega)⟩ : Fin (m*3)) =
      finProdFinEquiv (i,(1:Fin 3)) := by
  apply Fin.ext
  change (0+3*i.val+1) % (m*3) = 1+3*i.val
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

lemma tripled_next_one {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (⟨((finProdFinEquiv (i,(1:Fin 3))).val+1) % (m*3),Nat.mod_lt _ (by omega)⟩ : Fin (m*3)) =
      finProdFinEquiv (i,(2:Fin 3)) := by
  apply Fin.ext
  change (1+3*i.val+1) % (m*3) = 2+3*i.val
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

lemma tripled_next_two {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (⟨((finProdFinEquiv (i,(2:Fin 3))).val+1) % (m*3),Nat.mod_lt _ (by omega)⟩ : Fin (m*3)) =
      finProdFinEquiv (⟨(i.val+1)%m,Nat.mod_lt _ hm⟩,(0:Fin 3)) := by
  apply Fin.ext
  change (2+3*i.val+1) % (m*3) = 0+3*((i.val+1)%m)
  rw [show 2+3*i.val+1=(i.val+1)*3 by omega,Nat.mul_mod_mul_right]
  omega

variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity) (q : S)

lemma bandCutLong_pair (f : F) (b : Fin (D.boundaryCount f))
    (i : Fin (D.boundaryLength f b)) (j : Fin 3) :
    bandCutLong q (D.boundarySide ⟨f,b,(finProdFinEquiv (i,j)).divNat⟩,
      (finProdFinEquiv (i,j)).modNat) = bandCutLong q (D.boundarySide ⟨f,b,i⟩,j) := by
  change (fun p : Fin (D.boundaryLength f b) × Fin 3 =>
    bandCutLong q (D.boundarySide ⟨f,b,p.1⟩,p.2))
      (finProdFinEquiv.symm (finProdFinEquiv (i,j)))=_
  rw [finProdFinEquiv.symm_apply_apply]

lemma bandCutLong_next (f : F) (b : Fin (D.boundaryCount f))
    (i : Fin (D.boundaryLength f b*3)) :
    (D.ports.bandCutPorts q).vertexAssembly.corners.boundaryNext
      (bandCutLong q (D.boundarySide ⟨f,b,i.divNat⟩,i.modNat)) =
      bandCutLong q (D.boundarySide ⟨f,b,
        (⟨(i.val+1) % (D.boundaryLength f b*3),Nat.mod_lt _ (by have := D.boundaryPositive f b; omega)⟩ :
          Fin (D.boundaryLength f b*3)).divNat⟩,
        (⟨(i.val+1) % (D.boundaryLength f b*3),Nat.mod_lt _ (by have := D.boundaryPositive f b; omega)⟩ :
          Fin (D.boundaryLength f b*3)).modNat) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  rcases (show j=(0:Fin 3) ∨ j=1 ∨ j=2 by fin_cases j <;> decide) with rfl|rfl|rfl
  · rw [tripled_next_zero (D.boundaryPositive f b) i,bandCutLong_pair,bandCutLong_pair]
    exact D.ports.bandCut_next_first q _
  · rw [tripled_next_one (D.boundaryPositive f b) i,bandCutLong_pair,bandCutLong_pair]
    exact D.ports.bandCut_next_second q _
  · rw [tripled_next_two (D.boundaryPositive f b) i,bandCutLong_pair,bandCutLong_pair,
      D.ports.bandCut_next_last,D.boundaryNext]

lemma bandCutBoundaryNext (f : F) (b : Fin (D.bandCutBoundaryCount q f))
    (i : Fin (D.bandCutBoundaryLength q f b)) :
    (D.ports.bandCutPorts q).vertexAssembly.corners.boundaryNext (D.bandCutBoundarySide q ⟨f,b,i⟩)=
      D.bandCutBoundarySide q ⟨f,b,
        ⟨(i.val+1)%D.bandCutBoundaryLength q f b,Nat.mod_lt _ (D.bandCutBoundaryPositive q f b)⟩⟩ := by
  obtain ⟨b|j,rfl⟩ := (finSumFinEquiv (m:=D.boundaryCount f) (n:=D.bandCutExtra q f)).surjective b
  · obtain ⟨i,rfl⟩ := (finCongr (D.bandCutBoundaryLength_old q f b).symm).surjective i
    rw [finCongr_apply,bandCutBoundarySide_old]
    have he : (⟨((Fin.cast (D.bandCutBoundaryLength_old q f b).symm i).val+1)%
        D.bandCutBoundaryLength q f (finSumFinEquiv (.inl b)),
        Nat.mod_lt _ (D.bandCutBoundaryPositive q f _)⟩ :
          Fin (D.bandCutBoundaryLength q f (finSumFinEquiv (.inl b)))) =
        Fin.cast (D.bandCutBoundaryLength_old q f b).symm
          ⟨(i.val+1)%(D.boundaryLength f b*3),Nat.mod_lt _ (by have := D.boundaryPositive f b; omega)⟩ := by
      apply Fin.ext
      simp only [Fin.val_cast,bandCutBoundaryLength_old]
    rw [he,bandCutBoundarySide_old]
    exact D.bandCutLong_next q f b i
  · obtain ⟨i,rfl⟩ := (finCongr (D.bandCutBoundaryLength_new q f j).symm).surjective i
    rw [finCongr_apply,bandCutBoundarySide_new]
    have he : (⟨((Fin.cast (D.bandCutBoundaryLength_new q f j).symm i).val+1)%
        D.bandCutBoundaryLength q f (finSumFinEquiv (.inr j)),
        Nat.mod_lt _ (D.bandCutBoundaryPositive q f _)⟩ :
          Fin (D.bandCutBoundaryLength q f (finSumFinEquiv (.inr j)))) =
        Fin.cast (D.bandCutBoundaryLength_new q f j).symm
          ⟨(i.val+1)%2,Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext
      simp only [Fin.val_cast,bandCutBoundaryLength_new]
    rw [he,bandCutBoundarySide_new]
    exact D.ports.bandCut_next_short q i

/-- The topological inverse handle cut, with complete boundary cycles. The identity seam is an intermediate awaiting proper lower-gallery replacement. -/
def bandCutDiagram : Diagram F (BandCutSeam S) (BandCutVertex V S q) (bandCutArity arity) where
  ports := D.ports.bandCutPorts q
  rank := D.rank
  seamRank := by
    intro s
    rcases s with ⟨s,k⟩|u
    · exact D.seamRank s
    · cases u
      change D.rank (D.bandCutParent q) = ∑ _ : Fin 1, D.rank (D.bandCutParent q)
      simp
  genus f := if f=D.bandCutParent q then D.genus f-1 else D.genus f
  boundaryCount := D.bandCutBoundaryCount q
  boundaryLength := D.bandCutBoundaryLength q
  boundaryPositive := D.bandCutBoundaryPositive q
  boundarySide := D.bandCutBoundarySide q
  boundaryFacet := D.bandCutBoundaryFacet q
  boundaryNext := D.bandCutBoundaryNext q

lemma bandCutDiagram_genus_drop (hg : 0 < D.genus (D.bandCutParent q)) :
    (D.bandCutDiagram q).genus (D.bandCutParent q)+1 = D.genus (D.bandCutParent q) := by
  simp only [bandCutDiagram,ite_true, if_true]
  omega

end IntegralCharacterVarieties.SurfacePresentation.Diagram

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Foundation_BandCut
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Generator coordinates for a nonseparating cut

The cut sides and endpoint frames determine the new generator coordinates.
Their seam and vertex equations follow from the full-block refinement identities.
-/

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence PortAssembly MatrixExpression
variable {F S V A : Type} {arity : S → ℕ} [CommRing A]
variable (D : Diagram F S V arity) (q : S)

abbrev BandCutUnit := (Matrix (Fin (D.seamDim q)) (Fin (D.seamDim q)) A)ˣ

variable (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ)
variable (J T : D.BandCutUnit (A:=A) q)

/-- The old positive parent-side matrix, in the simultaneous child basis. -/
def bandCutP : D.BandCutUnit (A:=A) q := rebaseUnit (D.seamRank q) (g (.side ⟨q,none⟩))

end IntegralCharacterVarieties.SurfacePresentation.Diagram

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
variable {A : Type} [CommRing A]

@[simp] lemma rebaseUnit_refl {n : ℕ} (h : n=n) (x : (Matrix (Fin n) (Fin n) A)ˣ) :
    rebaseUnit h x=x := rfl

end IntegralCharacterVarieties.SurfacePresentation.Diagram

end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Frames_GradeMaps
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
variable {R : Type*} [CommRing R] {α β : Type*}

def sectionGrade (a : α → ℕ) (k : ℕ) :
    ({i // a i=k} → R) →ₗ[R] (α → R) where
  toFun v i := if h : a i=k then v ⟨i,h⟩ else 0
  map_add' v w := by ext i; by_cases h : a i=k <;> simp [h]
  map_smul' c v := by ext i; by_cases h : a i=k <;> simp [h]

/-- The induced map on a named graded quotient in the original coordinates. -/
def gradeMap (a : α → ℕ) (b : β → ℕ)
    (e : (α → R) ≃ₗ[R] (β → R)) (k : ℕ) :
    ({i // a i=k} → R) →ₗ[R] ({i // b i=k} → R) :=
  (coordinateGrade R b k).comp (e.toLinearMap.comp (sectionGrade a k))

end IntegralCharacterVarieties.NamedBandGrades
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
variable {R : Type*} [CommRing R] {α β : Type*}

@[simp] lemma grade_section (a : α → ℕ) (k : ℕ) (v : {i // a i=k} → R) :
    coordinateGrade R a k (sectionGrade a k v)=v := by
  ext i
  simp [coordinateGrade,sectionGrade,i.property]

lemma section_prefix (a : α → ℕ) (k : ℕ) (v : {i // a i=k} → R) :
    sectionGrade a k v ∈ coordinatePrefix R a (k+1) := by
  intro i hi
  have hn : a i≠k := by omega
  simp [sectionGrade,hn]

lemma grade_prefix_zero (a : α → ℕ) (k : ℕ) (v : α → R)
    (hv : v∈coordinatePrefix R a k) : coordinateGrade R a k v=0 := by
  ext i
  exact hv i.val (le_of_eq i.property.symm)

lemma subtract_section_prefix (a : α → ℕ) (k : ℕ) (v : α → R)
    (hv : v∈coordinatePrefix R a (k+1)) :
    v-sectionGrade a k (coordinateGrade R a k v) ∈ coordinatePrefix R a k := by
  intro i hi
  by_cases he : a i=k
  · simp [sectionGrade,coordinateGrade,he]
  · have hg : k+1≤a i := by omega
    simp [sectionGrade,coordinateGrade,he,hv i hg]

lemma filtered_apply (a : α → ℕ) (b : β → ℕ) (e : (α → R) ≃ₗ[R] (β → R))
    (h : ∀ k,(coordinatePrefix R a k).map e.toLinearMap=coordinatePrefix R b k)
    (k : ℕ) {v : α → R} (hv : v∈coordinatePrefix R a k) :
    e v∈coordinatePrefix R b k := by
  rw [←h k]
  exact ⟨v,hv,rfl⟩

lemma filtered_symm (a : α → ℕ) (b : β → ℕ) (e : (α → R) ≃ₗ[R] (β → R))
    (h : ∀ k,(coordinatePrefix R a k).map e.toLinearMap=coordinatePrefix R b k) :
    ∀ k,(coordinatePrefix R b k).map e.symm.toLinearMap=coordinatePrefix R a k := by
  intro k
  rw [←h k,←Submodule.map_comp]
  simp

lemma gradeMap_naturality (a : α → ℕ) (b : β → ℕ)
    (e : (α → R) ≃ₗ[R] (β → R))
    (h : ∀ k,(coordinatePrefix R a k).map e.toLinearMap=coordinatePrefix R b k)
    (k : ℕ) (v : α → R) (hv : v∈coordinatePrefix R a (k+1)) :
    gradeMap a b e k (coordinateGrade R a k v)=coordinateGrade R b k (e v) := by
  have hh := grade_prefix_zero b k (e (v-sectionGrade a k (coordinateGrade R a k v)))
    (filtered_apply a b e h k (subtract_section_prefix a k v hv))
  rw [map_sub,map_sub,sub_eq_zero] at hh
  exact hh.symm

lemma gradeMap_left_inv (a : α → ℕ) (b : β → ℕ)
    (e : (α → R) ≃ₗ[R] (β → R))
    (h : ∀ k,(coordinatePrefix R a k).map e.toLinearMap=coordinatePrefix R b k)
    (k : ℕ) (v : {i // a i=k} → R) :
    gradeMap b a e.symm k (gradeMap a b e k v)=v := by
  have hn := gradeMap_naturality b a e.symm (filtered_symm a b e h) k
    (e (sectionGrade a k v)) (filtered_apply a b e h _ (section_prefix a k v))
  change gradeMap b a e.symm k (coordinateGrade R b k (e (sectionGrade a k v)))=v
  rw [hn,LinearEquiv.symm_apply_apply,grade_section]

/-- Preservation of split prefixes makes the named row and column refinement maps invertible over
the coefficient ring. -/
def gradeEquiv (a : α → ℕ) (b : β → ℕ) (e : (α → R) ≃ₗ[R] (β → R))
    (h : ∀ k,(coordinatePrefix R a k).map e.toLinearMap=coordinatePrefix R b k)
    (k : ℕ) : ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R) :=
  { gradeMap a b e k with
    invFun := gradeMap b a e.symm k
    left_inv := gradeMap_left_inv a b e h k
    right_inv := gradeMap_left_inv b a e.symm (filtered_symm a b e h) k }

end IntegralCharacterVarieties.NamedBandGrades
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Frames_Graded
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.TwoFlagBand
open scoped Classical
variable {K : Type*} [Field K] {n m r : ℕ}

def supportedCoordinates (d : RankShape n m r) (s : Set (Fin n × Fin m)) :
    Submodule K (BlockCoordinates K d) where
  carrier := {v | ∀ p, p∉s → v p=0}
  zero_mem' _ _ := rfl
  add_mem' hu hv p hp := by rw [Pi.add_apply,hu p hp,hv p hp,add_zero]
  smul_mem' c v hv p hp := by rw [Pi.smul_apply,hv p hp,smul_zero]

theorem supportedCoordinates_eq (d : RankShape n m r) (s : Set (Fin n × Fin m)) :
    supportedCoordinates (K:=K) d s=⨆ (p : Fin n × Fin m) (_ : p∈s),coordinateBlock d p := by
  apply le_antisymm
  · intro v hv
    have hs : (∑ p,Pi.single p (v p))=v := by
      funext p
      simp
    rw [←hs]
    apply Submodule.sum_mem
    intro p _
    by_cases hp : p∈s
    · exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp ⟨v p,rfl⟩)
    · have hz : v p=0 := hv p hp
      simp only [hz,Pi.single_zero]
      exact Submodule.zero_mem _
  · apply iSup_le
    intro p
    apply iSup_le
    intro hp v hv
    rcases hv with ⟨z,rfl⟩
    intro t ht
    have hne : t≠p := by intro he; subst t; exact ht hp
    simp only [LinearMap.single_apply,Pi.single_eq_of_ne hne]

end IntegralCharacterVarieties.TwoFlagBand
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
open TwoFlagBand

abbrev Atoms {n m r : ℕ} (d : RankShape n m r) :=
  (p : Fin n × Fin m) × Fin (d.val p).val

def rowGrade {n m r : ℕ} (d : RankShape n m r) (i : Atoms d) : ℕ := i.1.1.val

def colGrade {n m r : ℕ} (d : RankShape n m r) (i : Atoms d) : ℕ := i.1.2.val

end IntegralCharacterVarieties.NamedBandGrades
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
open TwoFlagBand
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {α : Type*} {n m r : ℕ}

def curryCoordinates (d : RankShape n m r) :
    (Atoms d → K) ≃ₗ[K] BlockCoordinates K d :=
  LinearEquiv.piCurry K (fun _ _ => K)

lemma curry_row_prefix (d : RankShape n m r) (k : ℕ) :
    (coordinatePrefix K (rowGrade d) k).map (curryCoordinates d).toLinearMap=
      supportedCoordinates d {p | p.1.val  <  k} := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩ p hp
    ext j
    exact hw ⟨p,j⟩ (by simpa [rowGrade] using Nat.le_of_not_gt hp)
  · intro hv
    refine ⟨(curryCoordinates d).symm v,?_,LinearEquiv.apply_symm_apply _ _⟩
    intro ⟨p,j⟩ hp
    exact congrFun (hv p (by simpa [rowGrade] using Nat.not_lt.mpr hp)) j

lemma curry_col_prefix (d : RankShape n m r) (k : ℕ) :
    (coordinatePrefix K (colGrade d) k).map (curryCoordinates d).toLinearMap=
      supportedCoordinates d {p | p.2.val  <  k} := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩ p hp
    ext j
    exact hw ⟨p,j⟩ (by simpa [colGrade] using Nat.le_of_not_gt hp)
  · intro hv
    refine ⟨(curryCoordinates d).symm v,?_,LinearEquiv.apply_symm_apply _ _⟩
    intro ⟨p,j⟩ hp
    exact congrFun (hv p (by simpa [colGrade] using Nat.not_lt.mpr hp)) j

lemma row_framedPrefix (d : RankShape n m r)
    (e : BlockCoordinates K d ≃ₗ[K] V) (k : ℕ) :
    framedPrefix (rowGrade d) ((curryCoordinates d).trans e) k=
      (supportedCoordinates d {p | p.1.val  <  k}).map e.toLinearMap := by
  change (coordinatePrefix K (rowGrade d) k).map
    (e.toLinearMap.comp (curryCoordinates d).toLinearMap)=_
  rw [Submodule.map_comp,curry_row_prefix]

lemma col_framedPrefix (d : RankShape n m r)
    (e : BlockCoordinates K d ≃ₗ[K] V) (k : ℕ) :
    framedPrefix (colGrade d) ((curryCoordinates d).trans e) k=
      (supportedCoordinates d {p | p.2.val  <  k}).map e.toLinearMap := by
  change (coordinatePrefix K (colGrade d) k).map
    (e.toLinearMap.comp (curryCoordinates d).toLinearMap)=_
  rw [Submodule.map_comp,curry_col_prefix]

lemma boundedGrid_map_support (d : RankShape n m r)
    (e : BlockCoordinates K d ≃ₗ[K] V) (i j : ℕ) :
    boundedGrid (fun p => (coordinateBlock d p).map e.toLinearMap) i j =
      (supportedCoordinates d {p | p.1.val  <  i  ∧  p.2.val  <  j}).map e.toLinearMap := by
  rw [supportedCoordinates_eq]
  simp only [boundedGrid,Submodule.map_iSup]
  rfl

lemma coordinatePrefix_top (a : α → ℕ) (k : ℕ) (ha : ∀ i,a i < k) :
    coordinatePrefix K a k=⊤ := by
  apply top_unique
  intro v _ i hi
  exact False.elim (Nat.not_le.mpr (ha i) hi)

lemma framedPrefix_top (a : α → ℕ) (f : (α → K) ≃ₗ[K] V)
    (k : ℕ) (ha : ∀ i,a i < k) : framedPrefix a f k=⊤ := by
  unfold framedPrefix
  rw [coordinatePrefix_top a k ha]
  simpa only [Submodule.map_top] using (LinearMap.range_eq_top.mpr f.surjective)

lemma framedPrefix_mono (a : α → ℕ) (f : (α → K) ≃ₗ[K] V) :
    Monotone (framedPrefix a f) := fun _ _ hh => Submodule.map_mono (prefix_mono a hh)

lemma framedPrefix_zero (a : α → ℕ) (f : (α → K) ≃ₗ[K] V) :
    framedPrefix a f 0=⊥ := by
  simp only [framedPrefix,prefix_zero_eq_bot,Submodule.map_bot]

end IntegralCharacterVarieties.NamedBandGrades
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
open TwoFlagBand
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {α β : Type*}

lemma frameChange_filters (a : α → ℕ) (b : β → ℕ)
    (e : (α → R) ≃ₗ[R] V) (f : (β → R) ≃ₗ[R] V)
    (he : ∀ k,framedPrefix a e k=framedPrefix b f k) :
    ∀ k,(coordinatePrefix R a k).map (e.trans f.symm).toLinearMap=coordinatePrefix R b k := by
  intro k
  change (coordinatePrefix R a k).map (f.symm.toLinearMap.comp e.toLinearMap)=_
  rw [Submodule.map_comp]
  change (framedPrefix a e k).map f.symm.toLinearMap=_
  rw [he k,framedPrefix,←Submodule.map_comp]
  simp

def frameGradeEquiv (a : α → ℕ) (b : β → ℕ)
    (e : (α → R) ≃ₗ[R] V) (f : (β → R) ≃ₗ[R] V)
    (he : ∀ k,framedPrefix a e k=framedPrefix b f k) (k : ℕ) :
    ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R) :=
  gradeEquiv a b (e.trans f.symm) (frameChange_filters a b e f he) k

lemma frameGradeEquiv_naturality (a : α → ℕ) (b : β → ℕ)
    (e : (α → R) ≃ₗ[R] V) (f : (β → R) ≃ₗ[R] V)
    (he : ∀ k,framedPrefix a e k=framedPrefix b f k)
    (k : ℕ) (v : V) (hv : v∈framedPrefix a e (k+1)) :
    frameGradeEquiv a b e f he k (framedGrade a e k v)=framedGrade b f k v := by
  obtain ⟨w,hw,rfl⟩ := hv
  change gradeMap a b (e.trans f.symm) k (coordinateGrade R a k (e.symm (e w)))=
    coordinateGrade R b k (f.symm (e w))
  rw [LinearEquiv.symm_apply_apply]
  exact gradeMap_naturality a b (e.trans f.symm) (frameChange_filters a b e f he) k w hw

end IntegralCharacterVarieties.NamedBandGrades
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
open TwoFlagBand
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {α β : Type*} {n m : ℕ}

/-- A common atomic splitting of two endpoint flags preserves all prefixes. -/
lemma actual_band_common_prefixes
    (a : α → Fin n) (b : β → Fin m)
    (f : (α → K) ≃ₗ[K] V) (h : (β → K) ≃ₗ[K] V) :
    ∃ (d : RankShape n m (Module.finrank K V)) (e : (Atoms d → K) ≃ₗ[K] V),
      (∀ k,framedPrefix (rowGrade d) e k=framedPrefix (fun i => (a i).val) f k)  ∧
      (∀ k,framedPrefix (colGrade d) e k=framedPrefix (fun i => (b i).val) h k) := by
  let F := framedPrefix (fun i => (a i).val) f
  let H := framedPrefix (fun i => (b i).val) h
  have hFn : F n=⊤ := framedPrefix_top _ f n (fun i => (a i).isLt)
  have hHm : H m=⊤ := framedPrefix_top _ h m (fun i => (b i).isLt)
  obtain ⟨d,e,he⟩ := finite_shape_frame_covers F H
    (framedPrefix_mono _ f) (framedPrefix_mono _ h)
    (framedPrefix_zero _ f) (framedPrefix_zero _ h) n m hFn hHm
  refine ⟨d,(curryCoordinates d).trans e,?_,?_⟩
  · intro k
    by_cases hk : k ≤ n
    · have hh := he k m hk le_rfl
      rw [hHm,inf_top_eq,boundedGrid_map_support] at hh
      have hs : {p : Fin n × Fin m | p.1.val  <  k  ∧  p.2.val  <  m} = {p | p.1.val  <  k} := by
        ext p; simp
      rw [hs] at hh
      rw [row_framedPrefix]
      exact hh.symm
    · rw [framedPrefix_top _ _ k (fun i => (i.1.1.isLt.trans_le (by omega))),
        framedPrefix_top _ _ k (fun i => (a i).isLt.trans_le (by omega))]
  · intro k
    by_cases hk : k ≤ m
    · have hh := he n k le_rfl hk
      rw [hFn,top_inf_eq,boundedGrid_map_support] at hh
      have hs : {p : Fin n × Fin m | p.1.val  <  n  ∧  p.2.val  <  k} = {p | p.2.val  <  k} := by
        ext p; simp
      rw [hs] at hh
      rw [col_framedPrefix]
      exact hh.symm
    · rw [framedPrefix_top _ _ k (fun i => (i.1.2.isLt.trans_le (by omega))),
        framedPrefix_top _ _ k (fun i => (b i).isLt.trans_le (by omega))]

/-- Simultaneous splitting of two framed endpoint flags into a finite rank array, with row and
column quotient isomorphisms intertwining the named quotient projections on each prefix. -/
theorem actual_named_band_grades
    (a : α → Fin n) (b : β → Fin m)
    (f : (α → K) ≃ₗ[K] V) (h : (β → K) ≃ₗ[K] V) :
    ∃ (d : RankShape n m (Module.finrank K V)) (e : (Atoms d → K) ≃ₗ[K] V)
      (row : (k : ℕ) → ({i // rowGrade d i=k} → K) ≃ₗ[K] ({i // (a i).val=k} → K))
      (col : (k : ℕ) → ({i // colGrade d i=k} → K) ≃ₗ[K] ({i // (b i).val=k} → K)),
      (∀ k,framedPrefix (rowGrade d) e k=framedPrefix (fun i => (a i).val) f k)  ∧
      (∀ k,framedPrefix (colGrade d) e k=framedPrefix (fun i => (b i).val) h k)  ∧
      (∀ k v,v∈framedPrefix (rowGrade d) e (k+1) →
        row k (framedGrade (rowGrade d) e k v)=framedGrade (fun i => (a i).val) f k v)  ∧
      (∀ k v,v∈framedPrefix (colGrade d) e (k+1) →
        col k (framedGrade (colGrade d) e k v)=framedGrade (fun i => (b i).val) h k v) := by
  obtain ⟨d,e,hr,hc⟩ := actual_band_common_prefixes a b f h
  exact ⟨d,e,frameGradeEquiv _ _ e f hr,frameGradeEquiv _ _ e h hc,hr,hc,
    frameGradeEquiv_naturality _ _ e f hr,frameGradeEquiv_naturality _ _ e h hc⟩

end IntegralCharacterVarieties.NamedBandGrades
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Frames_BandBases
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.MatrixIso.block_symm _root_.OAI.IntegralCharacterVarieties.MatrixIso.symm_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.trans_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_block _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_inv _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_mul _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_toUnit _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]
def ofLinearEquiv (e : (α → R) ≃ₗ[R] (β → R)) : MatrixIso R α β where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by
    rw [←LinearMap.toMatrix'_comp]
    simp
  inv_val := by
    rw [←LinearMap.toMatrix'_comp]
    simp
@[simp] lemma linearEquiv_ofLinearEquiv (e : (α → R) ≃ₗ[R] (β → R)) :
    (ofLinearEquiv e).linearEquiv=e := by
  apply LinearEquiv.toLinearMap_injective
  exact LinearMap.toMatrix'.symm_apply_apply _
end IntegralCharacterVarieties.MatrixIso
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {A : Type*} {k : Kind}
namespace AtomicData
variable (D : AtomicData k A)
def mirror : AtomicData k.mirror A where
  atoms z := D.atoms (k.mirrorEnd.symm z)
  corner z := by
    have h := k.mirror_mate (k.mirrorEnd.symm z)
    rw [k.mirrorEnd.apply_symm_apply] at h
    rw [←h,k.mirrorEnd.symm_apply_apply]
    exact D.corner _
  child_subset p c := by
    obtain ⟨p,rfl⟩ := k.mirrorPort.surjective p
    obtain ⟨c,rfl⟩ := (k.mirrorChild p).surjective c
    change D.atoms (k.mirrorEnd.symm (k.mirrorEnd ⟨p,some c⟩)) ⊆
      D.atoms (k.mirrorEnd.symm (k.mirrorEnd ⟨p,none⟩))
    simp only [Equiv.symm_apply_apply]
    exact D.child_subset p c
  partition p t ht := by
    obtain ⟨p,rfl⟩ := k.mirrorPort.surjective p
    change t∈D.atoms (k.mirrorEnd.symm (k.mirrorEnd ⟨p,none⟩)) at ht
    rw [Equiv.symm_apply_apply] at ht
    obtain ⟨c,hc,hu⟩ := D.partition p t ht
    refine ⟨k.mirrorChild p c,?_,?_⟩
    · change t∈D.atoms (k.mirrorEnd.symm (k.mirrorEnd ⟨p,some c⟩))
      rwa [Equiv.symm_apply_apply]
    · intro c' hc'
      obtain ⟨c',rfl⟩ := (k.mirrorChild p).surjective c'
      change t∈D.atoms (k.mirrorEnd.symm (k.mirrorEnd ⟨p,some c'⟩)) at hc'
      rw [Equiv.symm_apply_apply] at hc'
      exact congrArg (k.mirrorChild p) (hu c' hc')
end AtomicData
namespace LocalRanks
@[ext] lemma ext_rank {d e : LocalRanks k} (h : d.rank=e.rank) : d=e := by
  cases d; cases e; cases h; rfl
end LocalRanks
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
open TwoFlagBand
variable {K : Type} [Field K]

def sigmaGradeEquiv {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    {a : (j : Fin n) × Fin (s j) // a.1.val=i.val} ≃ Fin (s i) where
  toFun a := (finCongr (congrArg s (Fin.ext a.property))) a.val.2
  invFun j := ⟨⟨i,j⟩,rfl⟩
  left_inv a := by
    rcases a with ⟨⟨j,x⟩,h⟩
    obtain rfl : j=i := Fin.ext h
    rfl
  right_inv _ := rfl

lemma rowGrade_card {n m r : ℕ} (d : RankShape n m r) (i : Fin n) :
    Fintype.card {a // rowGrade d a=i.val}=d.secondaryRank (.row i) := by
  let e : {a // rowGrade d a=i.val} ≃ {a : d.Atom // a∈d.secondaryAtoms (.row i)} :=
    Equiv.subtypeEquivRight fun a => (Fin.ext_iff).symm
  exact (Fintype.card_congr e).trans (d.card_secondaryAtoms (.row i))

lemma colGrade_card {n m r : ℕ} (d : RankShape n m r) (i : Fin m) :
    Fintype.card {a // colGrade d a=i.val}=d.secondaryRank (.col i) := by
  let e : {a // colGrade d a=i.val} ≃ {a : d.Atom // a∈d.secondaryAtoms (.col i)} :=
    Equiv.subtypeEquivRight fun a => (Fin.ext_iff).symm
  exact (Fintype.card_congr e).trans (d.card_secondaryAtoms (.col i))

lemma row_rank {n m r : ℕ} (d : RankShape n m r) (s : Fin n → ℕ)
    (row : (k : ℕ) → ({a // rowGrade d a=k} → K) ≃ₗ[K]
      ({a : (j : Fin n) × Fin (s j) // a.1.val=k} → K)) (i : Fin n) :
    s i=d.secondaryRank (.row i) := by
  have h := (row i.val).finrank_eq
  simp only [Module.finrank_pi] at h
  simpa only [Fintype.card_fin] using ((Fintype.card_congr (sigmaGradeEquiv s i)).symm.trans h.symm).trans (rowGrade_card d i)

lemma col_rank {n m r : ℕ} (d : RankShape n m r) (s : Fin m → ℕ)
    (col : (k : ℕ) → ({a // colGrade d a=k} → K) ≃ₗ[K]
      ({a : (j : Fin m) × Fin (s j) // a.1.val=k} → K)) (i : Fin m) :
    s i=d.secondaryRank (.col i) := by
  have h := (col i.val).finrank_eq
  simp only [Module.finrank_pi] at h
  simpa only [Fintype.card_fin] using ((Fintype.card_congr (sigmaGradeEquiv s i)).symm.trans h.symm).trans (colGrade_card d i)
end IntegralCharacterVarieties.NamedBandGrades
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
open TwoFlagBand
variable {K : Type} [Field K] {n r : ℕ} (s : Fin n → ℕ)
/-- A named simultaneous splitting of two frames. -/
structure IdentifiedBand
    (f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)) where
  shape : RankShape n n r
  frame : (Atoms shape → K) ≃ₗ[K] (Fin r → K)
  row : (k : ℕ) → ({a // rowGrade shape a=k} → K) ≃ₗ[K]
      ({a : (i : Fin n) × Fin (s i) // a.1.val=k} → K)
  col : (k : ℕ) → ({a // colGrade shape a=k} → K) ≃ₗ[K]
      ({a : (i : Fin n) × Fin (s i) // a.1.val=k} → K)
  rowPrefix : ∀ k,framedPrefix (rowGrade shape) frame k=framedPrefix (fun i => i.1.val) f k
  colPrefix : ∀ k,framedPrefix (colGrade shape) frame k=framedPrefix (fun i => i.1.val) h k
  rowNamed : ∀ k v,v∈framedPrefix (rowGrade shape) frame (k+1) →
    row k (framedGrade (rowGrade shape) frame k v)=framedGrade (fun i => i.1.val) f k v
  colNamed : ∀ k v,v∈framedPrefix (colGrade shape) frame (k+1) →
    col k (framedGrade (colGrade shape) frame k v)=framedGrade (fun i => i.1.val) h k v

variable {s}
lemma identifiedBand_nonempty
    (f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)) :
    Nonempty (IdentifiedBand s f h) := by
  have w := actual_named_band_grades (fun i : (i : Fin n) × Fin (s i) => i.1)
    (fun i : (i : Fin n) × Fin (s i) => i.1) f h
  have hd : Module.finrank K (Fin r → K)=r := by simp
  rw [hd] at w
  obtain ⟨d,e,row,col,hr,hc,hnr,hnc⟩ := w
  exact ⟨⟨d,e,row,col,hr,hc,hnr,hnc⟩⟩

def identifiedBand
    (f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)) :
    IdentifiedBand s f h := Classical.choice (identifiedBand_nonempty f h)

namespace IdentifiedBand
variable {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)
lemma rowRanks (i : Fin n) : s i=w.shape.secondaryRank (.row i) := row_rank w.shape s w.row i
lemma colRanks (i : Fin n) : s i=w.shape.secondaryRank (.col i) := col_rank w.shape s w.col i
end IdentifiedBand
end IntegralCharacterVarieties.NamedBandGrades
end
noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open MatrixExpression NamedBandGrades OccurrenceIncidence
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S)

def namedSeamFrame (u : (Matrix (Fin (D.seamDim q)) (Fin (D.seamDim q)) K)ˣ) :
    (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K) :=
  ((MatrixIso.unit u).reindex (blockIndex (D.childDim q)).symm (finCongr (D.seamRank q))).linearEquiv

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
open scoped Classical
variable {R F : Type} [CommRing R] {k : Kind} (d : LocalRanks k)
    (c : Decoration k F) (rank : F → ℕ)
    (hr : ∀ p a,d.rank p a=rank (c.color ⟨p,a⟩))
    (G : (f : F) → MatrixIso R (Fin (rank f)) (Fin (rank f)))
lemma colorBases_aux {R F : Type} [CommRing R] (rank : F → ℕ)
    (G : (f : F) → MatrixIso R (Fin (rank f)) (Fin (rank f)))
    {c e : F} (hf : c=e) {n m : ℕ} (hc : n=rank c) (he : m=rank e) (hn : m=n) :
    ((G c).reindex (finCongr hc) (finCongr hc)).reindex (finCongr hn) (finCongr hn)=
      (G e).reindex (finCongr he) (finCongr he) := by
  subst e
  subst n
  subst m
  rfl

/-- Bases on named secondary labels satisfy corner coherence at every allowed vertex. -/
def colorBases : d.CoherentBases (R:=R) where
  basis p a := (G (c.color ⟨p,a⟩)).reindex (finCongr (hr p a)) (finCongr (hr p a))
  corner z := colorBases_aux rank G (c.corner z)
    (hr (k.table.mate z).1 (k.table.mate z).2) (hr z.1 z.2) (d.corner z).symm
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Frames_BandGauges
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
namespace IdentifiedBand
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

def fiberEnum (c : Option (Secondary n n)) :
    {a : w.shape.Atom // a∈w.shape.facetAtoms c} ≃ Fin (freshRank r w.shape.secondaryRank c) :=
  (Fintype.equivFin _).trans (finCongr (w.shape.card_facetAtoms c))

def rowFiberEquiv (i : Fin n) :
    {a : w.shape.Atom // a∈w.shape.facetAtoms (some (.row i))} ≃
      {a // rowGrade w.shape a=i.val} :=
  Equiv.subtypeEquivRight fun _ => Fin.ext_iff

def colFiberEquiv (i : Fin n) :
    {a : w.shape.Atom // a∈w.shape.facetAtoms (some (.col i))} ≃
      {a // colGrade w.shape a=i.val} :=
  Equiv.subtypeEquivRight fun _ => Fin.ext_iff

def parentGauge : (Fin r → K) ≃ₗ[K] (Fin r → K) :=
  (LinearEquiv.funCongrLeft K K (w.fiberEnum none)).trans
    ((LinearEquiv.funCongrLeft K K (Equiv.Set.univ w.shape.Atom).symm).trans w.frame)

def rowGauge (i : Fin n) :
    (Fin (w.shape.secondaryRank (.row i)) → K) ≃ₗ[K]
      (Fin (w.shape.secondaryRank (.row i)) → K) :=
  (LinearEquiv.funCongrLeft K K (w.fiberEnum (some (.row i)))).trans
    ((LinearEquiv.funCongrLeft K K (w.rowFiberEquiv i).symm).trans
      ((w.row i.val).trans
        ((LinearEquiv.funCongrLeft K K (sigmaGradeEquiv s i).symm).trans
          (LinearEquiv.funCongrLeft K K (finCongr (w.rowRanks i)).symm))))

def colGauge (i : Fin n) :
    (Fin (w.shape.secondaryRank (.col i)) → K) ≃ₗ[K]
      (Fin (w.shape.secondaryRank (.col i)) → K) :=
  (LinearEquiv.funCongrLeft K K (w.fiberEnum (some (.col i)))).trans
    ((LinearEquiv.funCongrLeft K K (w.colFiberEquiv i).symm).trans
      ((w.col i.val).trans
        ((LinearEquiv.funCongrLeft K K (sigmaGradeEquiv s i).symm).trans
          (LinearEquiv.funCongrLeft K K (finCongr (w.colRanks i)).symm))))

/-- Row and column contacts have separate named gauges, including when their facet labels coincide. -/
def colorGauge (c : Option (Secondary n n)) :
    MatrixIso K (Fin (freshRank r w.shape.secondaryRank c))
      (Fin (freshRank r w.shape.secondaryRank c)) := by
  rcases c with _|(_|_|_)
  · exact MatrixIso.ofLinearEquiv w.parentGauge
  · exact MatrixIso.ofLinearEquiv (w.rowGauge _)
  · exact MatrixIso.ofLinearEquiv (w.colGauge _)
  · exact MatrixIso.refl

def vertexBases (v : Fin (w.shape.atomicBand.length+1)) :
    (w.shape.vertexAtoms v).localRanks.CoherentBases (R:=K) :=
  LocalRanks.colorBases _ (w.shape.atomicBand.decoration v)
    (freshRank r w.shape.secondaryRank) (fun p c => w.shape.vertexAtoms_rank v ⟨p,c⟩) w.colorGauge

def vertexFrames (v : Fin (w.shape.atomicBand.length+1)) :
    (p : (w.shape.atomicBand.kind v).table.Port) →
      MatrixIso K ((w.shape.vertexAtoms v).localRanks.Columns p)
        ((w.shape.vertexAtoms v).localRanks.Parent p) :=
  (w.vertexBases v).reframe (w.shape.vertexAtoms v).frame

/-- The mirror gauge changes only the principal rank fiber; lower strip fibers retain their named
gauges. -/
def mirrorColorGauge (T : MatrixIso K (Fin r) (Fin r)) (c : Option (Secondary n n)) :
    MatrixIso K (Fin (freshRank r w.shape.secondaryRank c))
      (Fin (freshRank r w.shape.secondaryRank c)) := by
  cases c with
  | none => exact (w.colorGauge none).trans T.symm
  | some c => exact w.colorGauge (some c)

def mirrorVertexBases (T : MatrixIso K (Fin r) (Fin r))
    (v : Fin (w.shape.atomicBand.length+1)) :
    (w.shape.vertexAtoms v).mirror.localRanks.CoherentBases (R:=K) :=
  LocalRanks.colorBases _ (w.shape.atomicBand.decoration v).mirror
    (freshRank r w.shape.secondaryRank)
    (fun p c => w.shape.vertexAtoms_rank v ((w.shape.atomicBand.kind v).mirrorEnd.symm ⟨p,c⟩))
    (w.mirrorColorGauge T)

def mirrorVertexFrames (T : MatrixIso K (Fin r) (Fin r))
    (v : Fin (w.shape.atomicBand.length+1)) :
    (p : (w.shape.atomicBand.kind v).mirror.table.Port) →
      MatrixIso K ((w.shape.vertexAtoms v).mirror.localRanks.Columns p)
        ((w.shape.vertexAtoms v).mirror.localRanks.Parent p) :=
  (w.mirrorVertexBases T v).reframe (w.shape.vertexAtoms v).mirror.frame

end IdentifiedBand
end IntegralCharacterVarieties.NamedBandGrades
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Frames_CutFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.PortWiring
open scoped Classical
open VertexTable
variable {F V : Type} {kind : V → Kind} (W : PortWiring kind)
    (d : (v : V) → Decoration (kind v) F) (h : W.ColorMatch d)
lemma colored_local_color (x : LocalEnd V kind) :
    (W.colored d h).facet (((W.colored d h).realize x).1)=(d x.1).color x.2 := by
  change W.seamColor d (((W.assemble _ _).realize x).1)=_
  rw [W.realize_assemble]
  exact W.seamColor_sideOf d h x
end IntegralCharacterVarieties.OccurrenceIncidence.PortWiring
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
open scoped Classical
variable {R : Type} [CommRing R] {k : Kind} {d e : LocalRanks k}
def transportFrames (h : d=e)
    (f : (p : k.table.Port) → MatrixIso R (d.Columns p) (d.Parent p)) :
    (p : k.table.Port) → MatrixIso R (e.Columns p) (e.Parent p) := h ▸ f
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Frames_NamedSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence MatrixExpression HomTransport
variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S)
variable (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)

def namedParentLinear := (MatrixIso.unit (g (.side ⟨q,none⟩))).linearEquiv
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Seams_CutWords
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Ordered words for nonseparating surgery

Group identities describe the boundary words before and after a cut
at a specified occurrence of the parent side.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence PortAssembly MatrixExpression
variable {F S V R A : Type} {arity : S → ℕ} [CommRing R] [CommRing A]
variable (D : Diagram F S V arity) (q : S) (φ : R →+* A)
variable (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ)
variable (J T : D.BandCutUnit (A:=A) q)
variable (h : (f : F) → Fin ((D.bandCutDiagram q).genus f) → Bool →
      (Matrix (Fin (D.rank f)) (Fin (D.rank f)) A)ˣ)

/-- The ordered prefix preceding a chosen boundary occurrence. -/
def boundaryPrefix (f : F) (b : Fin (D.boundaryCount f)) (i : Fin (D.boundaryLength f b)) :=
  ((List.ofFn fun j => (D.boundaryEdgeWord f b j).eval φ g).take i.val).reverse.prod

def boundaryTail (f : F) (b : Fin (D.boundaryCount f)) (i : Fin (D.boundaryLength f b)) :=
  ((List.ofFn fun j => (D.boundaryEdgeWord f b j).eval φ g).drop (i.val+1)).reverse.prod

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Seams_Handles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Handles and boundary gauges for a cut

The retained handle coordinates and boundary gauges determine the new
transport values for inverse nonseparating surgery.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence PortAssembly MatrixExpression
variable {F S V R A : Type} {arity : S → ℕ} [CommRing R] [CommRing A]
variable (D : Diagram F S V arity) (q : S)

abbrev FacetUnit (f : F) := (Matrix (Fin (D.rank f)) (Fin (D.rank f)) A)ˣ

/-- Retain the old handle slots after deleting the last handle on the chosen parent. -/
def bandCutHandleIndex (f : F) (k : Fin ((D.bandCutDiagram q).genus f)) : Fin (D.genus f) :=
  ⟨k.val,by
    have hk := k.isLt
    change k.val < (if f=D.bandCutParent q then D.genus f-1 else D.genus f) at hk
    split at hk <;> omega⟩

def bandCutHandleBase (t : D.FacetUnit (A:=A) (D.bandCutParent q)) (f : F) : D.FacetUnit (A:=A) f :=
  if hf : f=D.bandCutParent q then by subst f; exact t⁻¹ else 1

def bandCutRetainedHandles
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ)
    (t : D.FacetUnit (A:=A) (D.bandCutParent q))
    (f : F) (k : Fin ((D.bandCutDiagram q).genus f)) (b : Bool) : D.FacetUnit (A:=A) f :=
  D.bandCutHandleBase q t f*(show D.FacetUnit (A:=A) f from g (.handle f (D.bandCutHandleIndex q f k) b))*(D.bandCutHandleBase q t f)⁻¹

/-- Boundary gauges determined by the old boundary order. -/
def bandCutCircleBases (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
    (U V : D.FacetUnit (A:=A) (D.bandCutParent q)) : D.CircleBases (R:=A) := fun B =>
  if hf : B.1=D.bandCutParent q then by
    rcases B with ⟨f,b⟩
    dsimp at hf
    subst f
    exact MatrixIso.unit (if b.val < b0.val then U else if b0.val < b.val then V else 1)
  else MatrixIso.refl

variable (φ : R →+* A)
variable (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ)
variable (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
variable (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))
variable (t a : D.FacetUnit (A:=A) (D.bandCutParent q))

/-- The transport along the new seam with an identity child. -/
def bandCutChosenJ : D.BandCutUnit (A:=A) q :=
  rebaseUnit (D.seamRank q)
    ((D.boundaryTail φ g _ b0 i0)⁻¹*a*(D.boundaryPrefix φ g _ b0 i0)⁻¹)

def bandCutChosenT : D.BandCutUnit (A:=A) q :=
  rebaseUnit (D.seamRank q) (D.boundaryPrefix φ g _ b0 i0*t)
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence PortAssembly MatrixExpression
variable {F S V R A : Type} {arity : S → ℕ} [CommRing R] [CommRing A]
variable (D : Diagram F S V arity) (q : S) (φ : R →+* A)
variable (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ)
variable (J T : D.BandCutUnit (A:=A) q)
variable (t : D.FacetUnit (A:=A) (D.bandCutParent q))

variable (hg : 0 < D.genus (D.bandCutParent q))

def bandCutLastHandle : Fin (D.genus (D.bandCutParent q)) :=
  ⟨(D.bandCutDiagram q).genus (D.bandCutParent q),by
    have he := D.bandCutDiagram_genus_drop q hg
    omega⟩

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Seams_InverseSolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Solutions under inverse nonseparating surgery

The boundary and handle identities preserve the surface relations.
Together with the seam and vertex equations they define a solution over the coefficient algebra.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence PortAssembly MatrixExpression
variable {F S V R A : Type} {arity : S → ℕ} [CommRing R] [CommRing A]
variable (D : Diagram F S V arity) (q : S) (φ : R →+* A)
variable (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ)
variable (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
variable (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))
variable (t a : D.FacetUnit (A:=A) (D.bandCutParent q))

abbrev bandCutU := t⁻¹*(t*a*t⁻¹*a⁻¹)
abbrev bandCutV := t⁻¹*a⁻¹*(D.boundaryWord (D.bandCutParent q) b0).eval φ g

def bandCutLiftGauge : D.CircleBases (R:=A) :=
  D.bandCutCircleBases q b0 (D.bandCutU q t a) (D.bandCutV q φ g b0 t a)

def bandCutLiftGenerators := D.gaugeGenerators (D.bandCutLiftGauge q φ g b0 t a) g

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence PortAssembly MatrixExpression HomTransport
variable {F S V R A : Type} {arity : S → ℕ} [CommRing R] [CommRing A] [Algebra R A]
variable (D : Diagram F S V arity) (q : S)
variable (hg : 0 < D.genus (D.bandCutParent q))
variable (P : D.Punctures R) (x : D.Solution P A)
variable (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
variable (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))
variable (hb : D.boundarySide ⟨D.bandCutParent q,b0,i0⟩=⟨q,none⟩)

abbrev bandCutHandleT : D.FacetUnit (A:=A) (D.bandCutParent q) :=
  x.val.val (.handle (D.bandCutParent q) (D.bandCutLastHandle q hg) false)
abbrev bandCutHandleA : D.FacetUnit (A:=A) (D.bandCutParent q) :=
  x.val.val (.handle (D.bandCutParent q) (D.bandCutLastHandle q hg) true)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAICharVarSeams.CharacterVarieties_Seams_ProducedDiagram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# A marked diagram from a field-valued solution

A solution of positive genus determines the band, marked diagram,
punctures, frames, and generator values for a nonseparating cut.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K] [Algebra R K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (hg : 0<D.genus (D.bandCutParent q))
    (P : D.Punctures R) (x : D.Solution P K)
    (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
    (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))

/-- The old generator coordinates after the necessary based-circle gauge. -/
def producedCutSeed := D.bandCutLiftGenerators q (algebraMap R K) x.val.val b0
  (D.bandCutHandleT q hg P x) (D.bandCutHandleA q hg P x)

def producedCutJ := rebaseUnit (D.seamRank q).symm
  (D.bandCutChosenJ q (algebraMap R K) (D.producedCutSeed q hg P x b0) b0 i0
    (D.bandCutHandleA q hg P x))
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end


