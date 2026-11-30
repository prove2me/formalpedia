-- Prove2me | Definitions.hex_b6.hex_ef.Def_rsg_quartic_runtime_05
-- name    : rsg_quartic_runtime_05
-- status  : Definition
-- author  : @sirawit
-- created : 2026-11-30T17:21:46.731359+00:00
-- url     : https://prove2.me/theorems/b6ef6846-07d5-5a24-b457-ffec3236ab73
-- title:
--   Automorphism profiles and guard conditions
-- statement:
--   Defines the colored generator profiles and their kernel, the canonical and residual profiles, guard laws, witness structures, and the vertex numbering of the effective construction.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_cd.hex_db.Def_rsg_quartic_runtime_04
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
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Base

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticAuxSlope

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticCoreProjection
open QuarticDataTensor
open QuarticCoreHyperplane

variable {side : ℕ}

def measured (p : Potential side) (u : Data side) (ℓ : Data side →ₗ[Bit] Bit) (x : Data side) : Bit :=
  ℓ (auxPart side (QuarticJointGuards.delta u (gradient p) x))

theorem double_measured (p : Potential side) (u : Data side) (ℓ : Data side →ₗ[Bit] Bit) (b c : Data side) :
    QuarticJointGuards.delta b (QuarticJointGuards.delta c (measured p u ℓ)) 0 =
      ℓ (auxPart side (tensor p b c u)) := by
  let L := ℓ.comp (auxPart side)
  have push (f : Data side → Data side) (a : Data side) :
      QuarticJointGuards.delta a (L ∘ f) = L ∘ QuarticJointGuards.delta a f := by
    funext x
    exact QuarticAffineDifference.applying L f a x
  change QuarticJointGuards.delta b (QuarticJointGuards.delta c (L ∘ QuarticJointGuards.delta u (gradient p))) 0 = _
  rw [push,push]
  rfl

theorem vanishes (p : Potential side) (u : Data side) (ℓ : Data side →ₗ[Bit] Bit)
    (annihilates : ∀ y ∈ (contracted p u).map (auxPart side), ℓ y = 0) (b c : Data side) :
    QuarticJointGuards.delta b (QuarticJointGuards.delta c (measured p u ℓ)) 0 = 0 := by
  rw [double_measured,tensor_comm_last p b c u,tensor_comm_first p b u c]
  exact annihilates _ ⟨tensor p u b c,Submodule.subset_span ⟨b,c,rfl⟩,rfl⟩

def slope (p : Potential side) (u : Data side) (ℓ : Data side →ₗ[Bit] Bit)
    (annihilates : ∀ y ∈ (contracted p u).map (auxPart side), ℓ y = 0) : Data side →ₗ[Bit] Bit :=
  QuarticAffineDifference.linearPart (measured p u ℓ) (vanishes p u ℓ annihilates)

end RSGPaper.QuarticAuxSlope

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.QuarticAuxJoint

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead (Potential canonical_degree QuarticEntries)
open QuarticCoreProjection
open QuarticCoreHyperplane
open QuarticDataTensor
open QuarticAuxSlope
open QuarticLiteralDirection

variable {side : ℕ}

def model (side : ℕ) : Potential side := QuarticSliceCoefficients.potential 0

def auxiliarySpan (u : Data side) : Submodule Bit (Data side) :=
  (contracted (model side) u).map (auxPart side)

def Ann (u : Data side) (ℓ : Data side →ₗ[Bit] Bit) : Prop :=
  ∀ v ∈ auxiliarySpan u, ℓ v = 0

def row (u : Data side) (ℓ : Data side →ₗ[Bit] Bit) (annihilates : Ann u ℓ) : Position side →ₗ[Bit] Bit :=
  QuarticGuardRows.explicitRow ((slope (model side) u ℓ annihilates).comp (QuarticProjectedData.read side))

end RSGPaper.QuarticAuxJoint

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticBinaryField

def wordOfBits {d : ℕ} (x : Fin d → ZMod 2) : Word d := fun i => decide (x i = 1)

def wordBits {d : ℕ} (x : Word d) : Fin d → ZMod 2 := fun i => bitValue (x i)

theorem wordBits_wordOfBits {d : ℕ} (x : Fin d → ZMod 2) : wordBits (wordOfBits x) = x :=
  funext fun i => bitValue_decide (x i)

noncomputable def fieldValue {d : ℕ} (positive : 0 < d) (x : Word d) : GaloisField 2 d :=
  extensionAlgEquivGaloisField d positive (wordElement x)

theorem fieldBasis_read {d : ℕ} (positive : 0 < d) (x : Word d) :
    (fieldBasis d positive).equivFun (fieldValue positive x) = wordBits x := by
  let e := extensionAlgEquivGaloisField d positive
  simp only [fieldBasis,fieldValue,Module.Basis.map_equivFun,LinearEquiv.trans_apply]
  change (extensionBasis d).equivFun (e.symm (e (wordElement x))) = wordBits x
  rw [AlgEquiv.symm_apply_apply]
  funext i
  exact extensionBasis_read x i

theorem fieldValue_bits {d : ℕ} (positive : 0 < d) (x : Fin d → ZMod 2) :
    fieldValue positive (wordOfBits x) = (fieldBasis d positive).equivFun.symm x := by
  apply (fieldBasis d positive).equivFun.injective
  rw [fieldBasis_read,LinearEquiv.apply_symm_apply,wordBits_wordOfBits]

theorem fieldValue_unit {d : ℕ} (positive : 0 < d) (i : Fin d) :
    fieldValue positive (unitWord i) = fieldBasis d positive i := by
  simp only [fieldValue,fieldBasis,Module.Basis.map_apply,AlgEquiv.coe_toLinearEquiv,wordElement_unit]

def wordProduct {d : ℕ} (x y : Word d) : Word d := multiplyMod (irreducibleWord d) x y

theorem fieldValue_product {d : ℕ} (positive : 0 < d) (x y : Word d) :
    fieldValue positive (wordProduct x y) = fieldValue positive x * fieldValue positive y := by
  rw [wordProduct,fieldValue,wordElement_multiply,map_mul]
  rfl

theorem fieldValue_trace {d : ℕ} (positive : 0 < d) (x : Word d) :
    traceWord x = Algebra.trace (ZMod 2) (GaloisField 2 d) (fieldValue positive x) := by
  rw [fieldValue,Algebra.trace_eq_of_algEquiv,traceWord_correct]

def traceCoefficient {d : ℕ} (square : Bool) (i j k : Fin d) : ZMod 2 :=
  let x := unitWord j
  traceWord (wordProduct (wordProduct (unitWord i) (if square then wordProduct x x else x)) (unitWord k))

theorem traceCoefficient_correct {d : ℕ} (positive : 0 < d) (square : Bool) (i j k : Fin d) :
    traceCoefficient square i j k = Algebra.trace (ZMod 2) (GaloisField 2 d)
      (fieldBasis d positive i *
        (if square then (fieldBasis d positive j)^2 else fieldBasis d positive j) * fieldBasis d positive k) := by
  cases square <;> simp only [traceCoefficient,fieldValue_trace positive,fieldValue_product,
    fieldValue_unit,Bool.false_eq_true,if_false,if_true,pow_two]

def wordAdd {d : ℕ} (x y : Word d) : Word d := fun i => x i ^^ y i

theorem fieldValue_zero {d : ℕ} (positive : 0 < d) : fieldValue positive (zeroWord d) = 0 := by
  apply (fieldBasis d positive).equivFun.injective
  rw [fieldBasis_read,map_zero]
  rfl

theorem fieldValue_add {d : ℕ} (positive : 0 < d) (x y : Word d) :
    fieldValue positive (wordAdd x y) = fieldValue positive x+fieldValue positive y := by
  apply (fieldBasis d positive).equivFun.injective
  rw [map_add,fieldBasis_read,fieldBasis_read,fieldBasis_read]
  funext i
  exact bitValue_xor (x i) (y i)

def wordCube {d : ℕ} (x : Word d) : Word d := wordProduct (wordProduct x x) x

theorem fieldValue_cube {d : ℕ} (positive : 0 < d) (x : Word d) :
    fieldValue positive (wordCube x) = (fieldValue positive x)^3 := by
  rw [wordCube,fieldValue_product,fieldValue_product,pow_succ,pow_two]

def wordPolar {d : ℕ} (x y : Word d) : Word d :=
  wordAdd (wordProduct (wordProduct x x) y) (wordProduct x (wordProduct y y))

theorem fieldValue_polar {d : ℕ} (positive : 0 < d) (x y : Word d) :
    fieldValue positive (wordPolar x y) =
      (fieldValue positive x)^2*fieldValue positive y+fieldValue positive x*(fieldValue positive y)^2 := by
  simp only [wordPolar,fieldValue_add,fieldValue_product,pow_two]

def wordSum {d : ℕ} : List (Word d) → Word d
  | [] => zeroWord d
  | x::xs => wordAdd x (wordSum xs)

theorem fieldValue_sum {d : ℕ} (positive : 0 < d) (xs : List (Word d)) :
    fieldValue positive (wordSum xs) = (xs.map (fieldValue positive)).sum := by
  induction xs with
  | nil => exact fieldValue_zero positive
  | cons x xs ih => simp only [wordSum,fieldValue_add,ih,List.map_cons,List.sum_cons]

private theorem list_sum_coordinates {A : Type} [AddCommMonoid A] (d : ℕ) (f : Fin d → A) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction d with
  | zero => simp
  | succ d ih => rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

def wordSquarefree {d : ℕ} (x : Word d) : Word d :=
  wordAdd (wordCube x) (wordSum (List.ofFn fun i => if x i then wordCube (unitWord i) else zeroWord d))

theorem fieldValue_squarefree {d : ℕ} (positive : 0 < d) (x : Word d) :
    fieldValue positive (wordSquarefree x) = (fieldValue positive x)^3 +
      (fieldBasis d positive).constr (ZMod 2) (fun i => (fieldBasis d positive i)^3) (fieldValue positive x) := by
  rw [wordSquarefree,fieldValue_add,fieldValue_cube,fieldValue_sum,List.map_ofFn,list_sum_coordinates,
    Module.Basis.constr_apply_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have read : (fieldBasis d positive).equivFun (fieldValue positive x) i = bitValue (x i) :=
    congrFun (fieldBasis_read positive x) i
  rw [read]
  change fieldValue positive (if x i then wordCube (unitWord i) else zeroWord d) = _
  cases h : x i <;> simp [h,bitValue,fieldValue_cube,fieldValue_zero,fieldValue_unit]

end RSGPaper.QuarticBinaryField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticRootAction

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open QuarticColoredChart
open QuarticLabelAction
open ColorRemovalAction
open ColorRemovalAutomorphisms
open QuarticStepUniqueness

variable {d r : Channel → ℕ}

abbrev Profiles (d r : Channel → ℕ) := (i : Factor) → Pos (width d i) → Lab (width r i)

end RSGPaper.QuarticRootAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticProfileKernel

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

def readLabel (i : Factor) : Labels r →ₗ[Bit] Lab (width r i) := LinearMap.proj i

def markerLabel (r : Channel → ℕ) : Labels r →ₗ[Bit] Bit :=
  (LinearMap.proj (0 : Fin 1)).comp (readLabel marker)

def rowMaps (R : Rules d r) : Step d → List (Labels r →ₗ[Bit] Bit)
  | .primary _ _ _ => []
  | .binary _ => []
  | .clause _ => []
  | .comparison j a => (R.comparisonRows j a).map fun ℓ =>
      ℓ.comp (readLabel (primary j false)+readLabel (primary j true))
  | .guard j copy a => (R.guardRows j copy a).map fun rule =>
      rule.1.comp (readLabel (primary j copy))+rule.2 • markerLabel r

def labelDifference (p q : Positions d) : Profiles d r →ₗ[Bit] Labels r where
  toFun f i := f i (p i)+f i (q i)
  map_add' f g := by
    funext i
    change f i (p i)+g i (p i)+(f i (q i)+g i (q i)) =
      f i (p i)+f i (q i)+(g i (p i)+g i (q i))
    abel
  map_smul' b f := by
    funext i
    change b•f i (p i)+b•f i (q i) = b•(f i (p i)+f i (q i))
    rw [smul_add]

def kernel (R : Rules d r) : Submodule Bit (Profiles d r) where
  carrier := {f | ∀ s, Valid R s → ∀ p (ℓ : Labels r →ₗ[Bit] Bit), ℓ ∈ rowMaps R s →
    ℓ (labelDifference p (p+position R s) f) = 0}
  zero_mem' := by
    intro s _ p ℓ _
    rw [map_zero,map_zero]
  add_mem' := by
    intro f g hf hg s good p ℓ listed
    change ℓ (labelDifference p (p+position R s) (f+g)) = 0
    rw [map_add,map_add,hf s good p ℓ listed,hg s good p ℓ listed,add_zero]
  smul_mem' := by
    intro b f hf s good p ℓ listed
    change ℓ (labelDifference p (p+position R s) (b•f)) = 0
    rw [map_smul,map_smul,hf s good p ℓ listed,smul_zero]

def evaluate (f : Profiles d r) (p : Positions d) : Labels r := fun i => f i (p i)

def pureAut (f : Profiles d r) : Equiv.Perm (Vertex d r) where
  toFun x := (x.1,x.2+evaluate f x.1)
  invFun x := (x.1,x.2+evaluate f x.1)
  left_inv x := by
    apply Prod.ext
    · rfl
    · change x.2 + evaluate f x.1 + evaluate f x.1 = x.2
      rw [add_assoc,QuarticCayley.double,add_zero]
  right_inv x := by
    apply Prod.ext
    · rfl
    · change x.2 + evaluate f x.1 + evaluate f x.1 = x.2
      rw [add_assoc,QuarticCayley.double,add_zero]

end RSGPaper.QuarticProfileKernel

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

def positionTranslation (a : Positions d) : Equiv.Perm (Vertex d r) :=
  QuarticCayley.translation (a,0)

def generators (directions : List (Positions d)) (profiles : List (Profiles d r)) : List (Equiv.Perm (Vertex d r)) :=
  directions.map positionTranslation ++ profiles.map pureAut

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

structure Residual (s : Profiles d r) where
  localSpace : (i : Factor) → Submodule Bit (Profile (width d i) (width r i))
  constants : ∀ i (v : Lab (width r i)), (fun _ => v) ∈ localSpace i
  stable : ∀ i a f, f ∈ localSpace i → translate a f ∈ localSpace i
  second : ∀ i, secondSpan (s i) ≤ localSpace i

variable {s : Profiles d r}

end RSGPaper.QuarticWitnessKernel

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

def polarRow (a : Position F) : Position F →ₗ[Bit] Gradient F where
  toFun := secondPolar a
  map_add' b c := by
    apply Prod.ext
    · apply DFunLike.ext
      intro z
      change a.2.1 (fieldPolar (b.1+c.1) z) + (b.2.1+c.2.1) (fieldPolar a.1 z) =
        (a.2.1 (fieldPolar b.1 z)+b.2.1 (fieldPolar a.1 z))+
        (a.2.1 (fieldPolar c.1 z)+c.2.1 (fieldPolar a.1 z))
      rw [map_add,LinearMap.add_apply,map_add,LinearMap.add_apply]
      abel
    · apply Prod.ext
      · exact map_add (fieldPolar a.1) b.1 c.1
      · exact (add_zero (0 : F)).symm
  map_smul' t b := by
    change secondPolar a (t • b) = t • secondPolar a b
    have bit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases bit t with rfl | rfl
    · rw [zero_smul,zero_smul]
      simp [secondPolar]
    · rw [one_smul,one_smul]

abbrev Native (data : ℕ) := QuarticDirectionSpan.Position (nativeWidth data)

def nativePolar (data : ℕ) (a : Native data) : Native data →ₗ[Bit] Native data :=
  (embedding data).comp ((polarRow (projection data a)).comp (projection data))

theorem canonical_difference (data : ℕ) (a x : Native data) :
    QuarticJointGuards.delta a (QuarticNativeSecond.profile data) x =
      QuarticNativeSecond.profile data a + nativePolar data a x :=
  QuarticSecondProfile.native_difference _ _ _ a x

end RSGPaper.QuarticSecondCorrection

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

abbrev posWidth (side : ℕ) := positionWidth (firstWidth side)
abbrev labWidth (side : ℕ) := labelWidth (dataWidth side) (firstWidth side)
abbrev Label (side : ℕ) := PrimaryLabel (dataWidth side) (firstWidth side)

variable {side : ℕ}

def decode (f : Profile (posWidth side) (labWidth side)) (x : Position side) : Label side :=
  (layout side).label (f ((layout side).position.symm x))

def encode (f : Position side → Label side) (x : Pos (posWidth side)) : Lab (labWidth side) :=
  (layout side).label.symm (f ((layout side).position x))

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

def native (w : Slot side → Bit) (x : Position side) : Label side :=
  (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w) x,
    firstProfile side x,QuarticNativeSecond.profile (dataWidth side) x)

def primaryProfile (w : Slot side → Bit) : Profile (posWidth side) (labWidth side) := encode (native w)

def systemProfile (w : Channel → Slot side → Bit) :
    Profiles (fun _ => posWidth side) (fun _ => labWidth side)
  | .inl (j,_) => primaryProfile (w j)
  | .inr _ => id

end RSGPaper.QuarticCanonicalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1540000

noncomputable section

namespace RSGPaper.QuarticNativeWitnessSpace

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGraphSteps (Channel Factor Vertex primary)
open QuarticRootAction
open QuarticProfileKernel

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def constant (side : ℕ) : Label side →ₗ[Bit] (Position side → Label side) where
  toFun z := fun _ => z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def constants (S : Submodule Bit (Position side → Label side)) : Submodule Bit (Label side) :=
  S.comap (constant side)

end RSGPaper.QuarticNativeWitnessSpace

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
set_option maxHeartbeats 1880000

noncomputable section

namespace RSGPaper.QuarticNormalizationData

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticLocalProfiles
open QuarticCanonicalResidual
open QuarticNativeWitnessSpace
open QuarticProjectedData
open QuarticSecondCorrection
open QuarticDataTensor

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def Shape (f : Position side → Label side) (p : Coefficients (dataWidth side))
    (L : Position side →ₗ[Bit] Position side) : Prop :=
  ∀ x, f x = (QuarticCanonicalData.profile p x,firstProfile side x,QuarticNativeSecond.profile (dataWidth side) x+L x)

def DifferenceClosed (S : Submodule Bit (Position side → Label side)) : Prop :=
  ∀ f ∈ S, ∀ a : Position side, Δ a f ∈ S

end RSGPaper.QuarticNormalizationData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1660000

noncomputable section

namespace RSGPaper.QuarticSecondJoint

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticSecondCorrection
open QuarticFirstPolar
open QuarticGuardRows
open QuarticJointGuards

def row {side : ℕ} (j : Data side) (ℓ : Position side →ₗ[Bit] Bit) : Position side →ₗ[Bit] Bit :=
  explicitRow (ℓ.comp (nativePolar (dataWidth side) (a j)))

end RSGPaper.QuarticSecondJoint

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticFirstNormalization

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection
open QuarticFirstGuardRows
open QuarticNativeCorrection

variable {m : ℕ}

def changeAt (f : Position m → Position m) (a x : Position m) : Position m := f (x+a)+f x

structure Constraints (M : Cube m →ₗ[Bit] Cube m) (f : Position m → Position m) : Prop where
  scalar : ∀ a x, pairing a (changeAt f a x) = pairing a (profile M a)
  unit : ∀ a ∈ unitDirections m, ∀ j, (∀ x, row m j (polar a x) = 0) →
    ∀ x, row m j (changeAt f a x) = row m j (profile M a)
  pair : ∀ i j : Fin m, i ≠ j → ∀ x,
    pairing (vAxis i+vAxis j) (changeAt f (uAxis i+uAxis j) x) =
      pairing (vAxis i+vAxis j) (profile M (uAxis i+uAxis j))

end RSGPaper.QuarticFirstNormalization

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticGuardTable

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticCanonicalProfiles
open QuarticFirstPolar
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis)
open QuarticProjectedData
open QuarticGraphSteps (Channel)

abbrev Clause (side : ℕ) := Channel → Option (Slot side × Bool)

variable {side : ℕ}

def clauseInput : Option (Slot side × Bool) → Data side
  | none => 0
  | some (slot,negative) => literal slot negative

def clauseDirections (c : Clause side) (j : Channel) : Pos (posWidth side) :=
  (layout side).position.symm (a (clauseInput (c j)))

def clauseSet (clauses : List (Clause side)) : Set (Channel → Pos (posWidth side)) :=
  {v | ∃ c ∈ clauses, v = clauseDirections c}

theorem clause_high (clauses : List (Clause side)) (v : Channel → Pos (posWidth side))
    (belongs : v ∈ clauseSet clauses) (j : Channel) : high (layout side) (v j) = 1 := by
  obtain ⟨c,_,rfl⟩ := belongs
  change ((layout side).position ((layout side).position.symm _)).2.2 = 1
  rw [LinearEquiv.apply_symm_apply]
  rfl

abbrev NativeRow (side : ℕ) := (Label side →ₗ[Bit] Bit) × Bit

def dataRow (ℓ : Data side →ₗ[Bit] Bit) : Label side →ₗ[Bit] Bit := ℓ.comp (LinearMap.fst _ _ _)
def firstRow (ℓ : Position side →ₗ[Bit] Bit) : Label side →ₗ[Bit] Bit :=
  ℓ.comp (q₁ (dataWidth side) (firstWidth side))
def secondRow (ℓ : Position side →ₗ[Bit] Bit) : Label side →ₗ[Bit] Bit :=
  ℓ.comp (q₂ (dataWidth side) (firstWidth side))

def package (r : NativeRow side) : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit :=
  (r.1.comp (layout side).label.toLinearMap,r.2)

def secondSupport (ℓ : Position side →ₗ[Bit] Bit) : Prop :=
  ∀ g : QuarticSecondPolar.Gradient (QuarticNativeSecond.E (dataWidth side)),
    g.2.2 = 0 → ℓ (QuarticNativeSecond.embedding (dataWidth side) g) = 0

def tripleDirection (i j l : DataIndex side) : Position side :=
  QuarticFixedRows.triple side (QuarticSliceCoefficients.index side i)
    (QuarticSliceCoefficients.index side j) (QuarticSliceCoefficients.index side l)

def tripleRecord (i j l : DataIndex side) : NativeRow side :=
  let I := QuarticSliceCoefficients.index side i
  let J := QuarticSliceCoefficients.index side j
  let L := QuarticSliceCoefficients.index side l
  let dir := tripleDirection i j l
  let ρ := QuarticFixedRows.row I J L
  (dataRow (dotLinear (read side dir))+firstRow ρ,
    QuarticSliceCoefficients.potential 0 {L,J,I}+ρ (firstProfile side dir))

inductive Request (clauses : List (Clause side)) (channel : Channel) (copy : Bool) :
    Position side → NativeRow side → Prop
  | firstScalar (x : Position side) :
      Request clauses channel copy x (firstRow (pairingRow x),pairing x (firstProfile side x))
  | secondScalar (x : Position side) :
      Request clauses channel copy x
        (secondRow (pairingRow x),pairing x (QuarticNativeSecond.profile (dataWidth side) x))
  | firstUnit (x : Position side) (unit : x ∈ unitDirections (firstWidth side))
      (i : QuarticFirstGuardRows.Output (firstWidth side))
      (annihilates : ∀ y, QuarticFirstGuardRows.row (firstWidth side) i (polar x y) = 0) :
      Request clauses channel copy x
        (firstRow (QuarticFirstGuardRows.row (firstWidth side) i),
          QuarticFirstGuardRows.row (firstWidth side) i (firstProfile side x))
  | firstPair (i j : Fin (firstWidth side)) (different : i ≠ j) :
      Request clauses channel copy (uAxis i+uAxis j)
        (firstRow (pairingRow (vAxis i+vAxis j)),pairing (vAxis i+vAxis j) (firstProfile side (uAxis i+uAxis j)))
  | secondUnit (x : Position side) (unit : x ∈ unitDirections (firstWidth side))
      (ℓ : Position side →ₗ[Bit] Bit) (annihilates : secondSupport ℓ) :
      Request clauses channel copy x (secondRow ℓ,0)
  | outsideData (x : Position side) (zero : read side x = 0) (i : Fin (dataWidth side)) :
      Request clauses channel copy x (dataRow (LinearMap.proj i),0)
  | withinGroup (i j : Fin (dataWidth side)) (same : group side i = group side j) :
      Request clauses channel copy (lift side (e j)) (dataRow (LinearMap.proj i),0)
  | mixedData (i j : Fin (dataWidth side)) (different : i ≠ j) :
      Request clauses channel copy (lift side (e i+e j)) (dataRow (dotLinear (e i+e j)),0)
  | fixedTriple (i j l : DataIndex side) (special : ¬ QuarticFreeEntries.IsReal i)
      (ij : dataGroup i ≠ dataGroup j) (il : dataGroup i ≠ dataGroup l) (jl : dataGroup j ≠ dataGroup l) :
      Request clauses channel copy (tripleDirection i j l) (tripleRecord i j l)
  | secondClause (c : Clause side) (inside : c ∈ clauses) (first : copy = false)
      (ℓ : Position side →ₗ[Bit] Bit) :
      Request clauses channel copy (a (clauseInput (c channel)))
        (secondRow ℓ+firstRow (QuarticSecondJoint.row (clauseInput (c channel)) ℓ),0)
  | auxiliaryClause (c : Clause side) (inside : c ∈ clauses) (first : copy = false)
      (slot : Slot side) (sign : Bool) (active : c channel = some (slot,sign))
      (ℓ : Data side →ₗ[Bit] Bit) (annihilates : QuarticAuxJoint.Ann (literal slot sign) ℓ) :
      Request clauses channel copy (a (literal slot sign))
        (dataRow (ℓ.comp (QuarticCoreProjection.auxPart side))+
          firstRow (QuarticAuxJoint.row (literal slot sign) ℓ annihilates),0)

 instance native_map_finite (side : ℕ) : Finite (Label side →ₗ[Bit] Bit) :=
  Finite.of_injective (fun f : Label side →ₗ[Bit] Bit => (f : Label side → Bit)) DFunLike.coe_injective

noncomputable def guardRows (clauses : List (Clause side)) (channel : Channel) (copy : Bool)
    (dir : Pos (posWidth side)) : List ((Lab (labWidth side) →ₗ[Bit] Bit) × Bit) := by
  classical
  letI := Fintype.ofFinite (NativeRow side)
  exact (((Finset.univ : Finset (NativeRow side)).filter
    (Request clauses channel copy ((layout side).position dir))).toList).map package

def rules (clauses : List (Clause side)) :
    QuarticGraphColors.Rules (fun _ => posWidth side) (fun _ => labWidth side) :=
  QuarticPrimaryLayout.rules (fun _ => layout side) (clauseSet clauses) (clause_high clauses) (guardRows clauses)

end RSGPaper.QuarticGuardTable

end

section

set_option autoImplicit false
set_option maxHeartbeats 1760000

noncomputable section

namespace RSGPaper.QuarticGuardLaws

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps (Channel Vertex primary marker width primaryGeometry)
open QuarticRootAction (Profiles)
open QuarticProfileKernel

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def Holds (clauses : List (Clause side)) (j : Channel) (copy : Bool) (f : Position side → Label side) : Prop :=
  ∀ a ≠ 0, ∀ r : NativeRow side, Request clauses j copy a r → ∀ x, r.1 (Δ a f x) = r.2

end RSGPaper.QuarticGuardLaws

end

section

set_option autoImplicit false
set_option maxHeartbeats 1820000

noncomputable section

namespace RSGPaper.QuarticNormalizeGuards

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardLaws
open QuarticProjectedData
open QuarticFirstPolar
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis wAxis)
open QuarticGraphSteps (Channel)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def dataProfile (f : Position side → Label side) : Position side → Data side := fun x => (f x).1
def first (f : Position side → Label side) : Position side → Position side := fun x => (f x).2.1

end RSGPaper.QuarticNormalizeGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticCancellation

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizationData
open QuarticNativeWitnessSpace
open QuarticProjectedData
open QuarticCoreHyperplane
open QuarticDataTensor
open QuarticSecondCorrection

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def attainable (S : Submodule Bit (Position side → Label side)) (a : Position side) :
    Submodule Bit (Data side) where
  carrier := {z | ∃ h ∈ S, h 0 = 0 ∧ (∀ x, (h x).2 = 0) ∧ h a = (z,0,0)}
  zero_mem' := ⟨0,S.zero_mem,rfl,fun _ => rfl,rfl⟩
  add_mem' := by
    rintro z z' ⟨h,hs,h0,hquad,ha⟩ ⟨k,ks,k0,kquad,ka⟩
    refine ⟨h+k,S.add_mem hs ks,?_,?_,?_⟩
    · rw [Pi.add_apply,h0,k0,add_zero]
    · intro x
      change (h x).2+(k x).2 = 0
      rw [hquad,kquad,add_zero]
    · rw [Pi.add_apply,ha,ka]
      apply Prod.ext
      · rfl
      · exact add_zero _
  smul_mem' := by
    rintro t z ⟨h,hs,h0,hquad,ha⟩
    refine ⟨t•h,S.smul_mem t hs,?_,?_,?_⟩
    · rw [Pi.smul_apply,h0,smul_zero]
    · intro x
      change t • (h x).2 = 0
      rw [hquad,smul_zero]
    · rw [Pi.smul_apply,ha]
      apply Prod.ext
      · rfl
      · exact smul_zero _

end RSGPaper.QuarticCancellation

end

section

set_option autoImplicit false
set_option maxHeartbeats 1920000

noncomputable section

namespace RSGPaper.QuarticCanonicalWitness

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticStepUniqueness (guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

def NonemptyClauses (clauses : List (Clause side)) : Prop :=
  ∀ c ∈ clauses, ∃ j slot sign, c j = some (slot,sign)

end RSGPaper.QuarticCanonicalWitness

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.QuarticUncoloredChart

open BooleanMonomials
open QuarticChannelLayout
open ColorRemovalGraph
open ColorRemovalGroup

variable {U : Type} {t : ℕ}

def boolBit : Bool ≃ Bit where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv := by decide
  right_inv := by decide

def sideWord : Bool ≃ Pos 1 := boolBit.trans oneCube.symm.toEquiv

def extended (C : BinaryChart U) (t : ℕ) : BinaryChart (Vertex U t) where
  d := C.d+1
  r := C.r+t
  coord := {
    toFun v := ((splitCube C.d 1).symm ((C.coord v.1).1,sideWord v.2.1),
      (splitCube C.r t).symm ((C.coord v.1).2,v.2.2))
    invFun p := let a := splitCube C.d 1 p.1
      let b := splitCube C.r t p.2
      (C.coord.symm (a.1,b.1),sideWord.symm a.2,b.2)
    left_inv := by
      rintro ⟨u,s,v⟩
      simp only [LinearEquiv.apply_symm_apply,Equiv.symm_apply_apply,Prod.eta]
    right_inv := by
      rintro ⟨p,q⟩
      simp only [Equiv.apply_symm_apply,Prod.eta,LinearEquiv.symm_apply_apply]
  }

end RSGPaper.QuarticUncoloredChart

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticEffectiveChart

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticFiniteIndex
open QuarticPaletteGeometry
open ColorRemovalAction

private def factorAddresses (w : ℕ) :
    (Σ i : Factor, Fin (width (fun _ => w) i)) ≃ ((Channel × Bool) × Fin w) ⊕ Bool where
  toFun
    | ⟨.inl i,j⟩ => .inl (i,j)
    | ⟨.inr i,_⟩ => .inr i
  invFun
    | .inl (i,j) => ⟨.inl i,j⟩
    | .inr i => ⟨.inr i,0⟩
  left_inv := by
    rintro ⟨i,j⟩
    rcases i with i|i
    · rfl
    · have same : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  right_inv := by rintro (⟨i,j⟩|i) <;> rfl

def addresses (w : ℕ) : (Σ i : Factor, Fin (width (fun _ => w) i)) ≃ Fin (14*w+2) :=
  let c : Channel × Bool ≃ Fin 14 := ((Equiv.refl _).prodCongr binaryIndex).trans finProdFinEquiv
  let p : (Channel × Bool) × Fin w ≃ Fin (14*w) := (c.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  ((factorAddresses w).trans (p.sumCongr binaryIndex)).trans finSumFinEquiv

def flatten (w : ℕ) : ((i : Factor) → Pos (width (fun _ => w) i)) ≃ Pos (14*w+2) where
  toFun x j := let i := (addresses w).symm j; x i.1 i.2
  invFun x i j := x (addresses w ⟨i,j⟩)
  left_inv x := by
    funext i j
    change (let k := (addresses w).symm (addresses w ⟨i,j⟩); x k.1 k.2) = x i j
    rw [Equiv.symm_apply_apply]
  right_inv x := by
    funext j
    exact congrArg x ((addresses w).apply_symm_apply j)

def chart (d r : ℕ) : BinaryChart (Vertex (fun _ => d) (fun _ => r)) :=
  ⟨14*d+2,14*r+2,(flatten d).prodCongr (flatten r)⟩

end RSGPaper.QuarticEffectiveChart

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticEffectivePalette

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

/-- Evaluate the raw color by searching a given list of candidate steps. -/
def rawFromSteps (R : Rules d r) (steps : List (Step d))
    (accepts : Vertex d r → Step d → Bool) (w : Vertex d r) : Option (Key d) :=
  (steps.find? (accepts w)).map (fun s => (w.1,rows R s w.2))

theorem rawFromSteps_correct (R : Rules d r) (steps : List (Step d))
    (accepts : Vertex d r → Step d → Bool) (correct : ∀ w s, accepts w s = true ↔ Matches R w s)
    (covers : ∀ w s, Matches R w s → s ∈ steps) (w : Vertex d r) :
    rawFromSteps R steps accepts w = rawColor R w := by
  unfold rawFromSteps
  cases found : steps.find? (accepts w) with
  | none =>
    symm
    apply Classical.not_not.mp
    intro different
    obtain ⟨s,fits⟩ := (raw_exists R w).mp different
    exact (List.find?_eq_none.mp found s (covers w s fits)) ((correct w s).mpr fits)
  | some s => exact (raw_at R w s ((correct w s).mp (List.find?_some found))).symm

section Index

variable {A : Type} [BEq A] [LawfulBEq A]

def locate (keys : List A) (x : A) : Option (Fin keys.length) :=
  if h : keys.idxOf x < keys.length then some ⟨keys.idxOf x,h⟩ else none

end Index

section Palette

variable [BEq (Key d)] [LawfulBEq (Key d)]

def keys (verts : List (Vertex d r)) (raw : Vertex d r → Option (Key d)) : List (Key d) :=
  (verts.filterMap raw).eraseDups

def index (verts : List (Vertex d r)) (raw : Vertex d r → Option (Key d)) (w : Vertex d r) :
    Option (Fin (keys verts raw).length) := (raw w).bind (locate (keys verts raw))

def paletteFrom (verts : List (Vertex d r)) (raw : Vertex d r → Option (Key d)) (loopless : raw 0 = none) :
    Palette (Vertex d r) (keys verts raw).length :=
  QuarticCayley.palette (index verts raw) (by simp [index,loopless])

end Palette

end RSGPaper.QuarticEffectivePalette

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticVertexNumbers

open ChartNumericInput

def bitsAt {s : ℕ} (i : Fin (2^s)) : Pos s :=
  fun j => if EIGBinaryAddress.bitsOf s i.val j then 1 else 0

theorem bitsAt_correct {s : ℕ} (i : Fin (2^s)) : vectorCode (bitsAt i) = i.val := by
  have reads : (fun j => decide (bitsAt i j = 1)) = EIGBinaryAddress.bitsOf s i.val := by
    funext j
    cases h : EIGBinaryAddress.bitsOf s i.val j <;> simp [bitsAt,h]
  rw [vectorCode,reads,EIGBinaryAddress.number_bitsOf _ _ i.isLt]

def cubeIndex (s : ℕ) : Pos s ≃ Fin (2^s) where
  toFun v := ⟨vectorCode v,vectorCode_lt v⟩
  invFun := bitsAt
  left_inv v := (vectorCode_injective s) (bitsAt_correct ⟨vectorCode v,vectorCode_lt v⟩)
  right_inv i := Fin.ext (bitsAt_correct i)

variable {U : Type}

def vertexIndex (ch : BinaryChart U) : U ≃ Fin (2^(ch.d+ch.r)) :=
  ch.coord.trans (((cubeIndex ch.d).prodCongr (cubeIndex ch.r)).trans
    (finProdFinEquiv.trans (finCongr (pow_add 2 ch.d ch.r).symm)))

def vertices (ch : BinaryChart U) : List U := List.ofFn (vertexIndex ch).symm

def graph (ch : BinaryChart U) (G : SimpleGraph U) : SimpleGraph (Fin (2^(ch.d+ch.r))) :=
  G.comap (vertexIndex ch).symm

def chart (ch : BinaryChart U) : BinaryChart (Fin (2^(ch.d+ch.r))) :=
  ⟨ch.d,ch.r,(vertexIndex ch).symm.trans ch.coord⟩

end RSGPaper.QuarticVertexNumbers

end


