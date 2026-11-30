-- Prove2me | solution 1 for RSGPaper.QuarticEffectiveGraph.shape
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:19:08.438152+00:00
-- url     : https://prove2.me/submissions/cec01de1-f571-4f54-ba85-c6f85cf69c32

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_9f.hex_2b.Thm_RSGPaper_ColorRemovalWordPlan_numeric_color_removal
import Theorems.hex_db.hex_8c.Thm_RSGPaper_QuarticPrimaryLayout_graph_properties
import Mathlib
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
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
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSystem

open EIGAmbientLabel
open EIGLinearSolve
open EIGSiteChecks
open scoped BigOperators

theorem basis_sum {n : ℕ} (a : Bits n) : (∑ i : Fin n, a i • basis i) = a := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ different
    simp [basis, Pi.single_eq_of_ne different.symm]
  · simp

theorem apply_basis {n : ℕ} (f : Bits n →ₗ[Bit] Bit) (a : Bits n) :
    f a = ∑ i : Fin n, f (basis i) * a i := by
  conv_lhs => rw [← basis_sum a]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

end RSGPaper.EIGLinearSystem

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
set_option maxHeartbeats 1300000

noncomputable section

namespace RSGPaper.QuarticPalette

open QuarticGraphSteps
open QuarticGraphColors
open QuarticStepUniqueness
open ColorRemovalGraph
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

theorem same_step (R : Rules d r) (a b : Vertex d r) (s : Step d)
    (fits : Matches R a s) (same_color : rawColor R a = rawColor R b) : Matches R b s := by
  have known : rawColor R b ≠ none := by
    rw [← same_color]
    exact (raw_exists R a).mpr ⟨s,fits⟩
  obtain ⟨t,other⟩ := (raw_exists R b).mp known
  rw [raw_at R a s fits,raw_at R b t other] at same_color
  have step : s = t := position_injective R s t fits.1 other.1
    (fits.2.1.trans ((Prod.mk.inj (Option.some.inj same_color)).1.trans other.2.1.symm))
  simpa only [step] using other

theorem same_rows (R : Rules d r) (a b : Vertex d r) (s : Step d)
    (fits : Matches R a s) (same_color : rawColor R a = rawColor R b) : rows R s a.2 = rows R s b.2 := by
  have other := same_step R a b s fits same_color
  rw [raw_at R a s fits,raw_at R b s other] at same_color
  exact (Prod.mk.inj (Option.some.inj same_color)).2

theorem classify_color (R : Rules d r) (a b : Vertex d r) :
    classify R a = classify R b ↔ rawColor R a = rawColor R b := by
  by_cases ha : rawColor R a = none <;> by_cases hb : rawColor R b = none
  · simp [classify,ha,hb]
  · simp [classify,ha,hb,Ne.symm hb]
  · simp [classify,ha,hb]
  · simp [classify,ha,hb,colorIndex]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem classify_of_match (R : Rules d r) (w : Vertex d r) (s : Step d) (fits : Matches R w s) :
    ∃ i, classify R w = some i := by
  have nonempty := (raw_exists R w).mpr ⟨s,fits⟩
  exact ⟨_,dif_pos nonempty⟩

end RSGPaper.QuarticPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticChannelLayout

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticPrimaryLayout

theorem geometric_width (side : ℕ) : 2 ≤ firstWidth side := by
  unfold firstWidth nativeWidth fieldWidth
  omega

end RSGPaper.QuarticChannelLayout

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

variable {side : ℕ}

theorem listed (clauses : List (Clause side)) (channel : Channel) (copy : Bool)
    (dir : Pos (posWidth side)) (r : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit) :
    r ∈ guardRows clauses channel copy dir ↔
      ∃ n : NativeRow side, Request clauses channel copy ((layout side).position dir) n ∧ package n = r := by
  classical
  simp [guardRows]

end RSGPaper.QuarticGuardTable

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticVertexNumbers

open ChartNumericInput

variable {U : Type}

theorem mem_vertices (ch : BinaryChart U) (v : U) : v ∈ vertices ch :=
  List.mem_ofFn.mpr ⟨vertexIndex ch v,(vertexIndex ch).symm_apply_apply v⟩

end RSGPaper.QuarticVertexNumbers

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

section Index

variable {A : Type} [BEq A] [LawfulBEq A]

theorem locate_get (keys : List A) {x : A} (present : x ∈ keys) :
    (locate keys x).map keys.get = some x := by
  have small := List.idxOf_lt_length_of_mem present
  simp only [locate,dif_pos small,Option.map_some,List.get_eq_getElem,List.getElem_idxOf]

end Index

section Palette

variable [BEq (Key d)] [LawfulBEq (Key d)]

theorem index_recovers (verts : List (Vertex d r)) (raw : Vertex d r → Option (Key d))
    (w : Vertex d r) (present : w ∈ verts) : (index verts raw w).map (keys verts raw).get = raw w := by
  cases h : raw w with
  | none => simp [index,h]
  | some k =>
    have inside : k ∈ keys verts raw := List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨w,present,h⟩)
    simpa [index,h] using locate_get _ inside

theorem index_same (verts : List (Vertex d r)) (raw : Vertex d r → Option (Key d))
    (covers : ∀ w, w ∈ verts) (u v : Vertex d r) :
    index verts raw u = index verts raw v ↔ raw u = raw v := by
  constructor
  · intro eq
    have see := congrArg (Option.map (keys verts raw).get) eq
    rwa [index_recovers verts raw u (covers u),index_recovers verts raw v (covers v)] at see
  · intro eq
    simp only [index,eq]

theorem index_none (verts : List (Vertex d r)) (raw : Vertex d r → Option (Key d))
    (w : Vertex d r) (present : w ∈ verts) : index verts raw w = none ↔ raw w = none := by
  constructor
  · intro absent
    have see := index_recovers verts raw w present
    rw [absent,Option.map_none] at see
    exact see.symm
  · intro absent
    simp [index,absent]

theorem palette_same_colors (R : Rules d r) (verts : List (Vertex d r)) (covers : ∀ w, w ∈ verts)
    (raw : Vertex d r → Option (Key d)) (computed : raw = rawColor R) (loopless : raw 0 = none) :
    colored (paletteFrom verts raw loopless) = colored (palette R) := by
  ext g
  constructor <;> intro kept u v
  · apply (classify_color R _ _).mpr
    rw [← computed,← index_same verts raw covers]
    exact kept u v
  · apply (index_same verts raw covers _ _).mpr
    rw [computed,← classify_color R]
    exact kept u v

theorem palette_same_graph (R : Rules d r) (verts : List (Vertex d r)) (covers : ∀ w, w ∈ verts)
    (raw : Vertex d r → Option (Key d)) (computed : raw = rawColor R) (loopless : raw 0 = none) :
    baseGraph (paletteFrom verts raw loopless) = baseGraph (palette R) := by
  ext u v
  change (∃ i, index verts raw (u+v) = some i) ↔ ∃ i, classify R (u+v) = some i
  simp only [Option.ne_none_iff_exists'.symm]
  have compare := classify_color R (u+v) 0
  rw [classify_zero R,← computed,loopless] at compare
  exact not_congr ((index_none verts raw (u+v) (covers (u+v))).trans compare.symm)

end Palette

end RSGPaper.QuarticEffectivePalette

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticEffectiveLinearForms

open QuarticGraphSteps
open QuarticEffectiveSteps
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles

variable {A : Type} [AddCommGroup A] [Module Bit A] {n : ℕ}

theorem fromCoefficients_all (coord : A ≃ₗ[Bit] Pos n) (f : A →ₗ[Bit] Bit) :
    ∃ coeff, fromCoefficients coord coeff = f := by
  let function := f.comp coord.symm.toLinearMap
  let coeff : Pos n := fun j => function (EIGLinearSystem.basis j)
  refine ⟨coeff,?_⟩
  ext x
  change CubicGauge.dotLinear coeff (coord x) = f x
  rw [CubicGauge.dotLinear_read,CubicGauge.dot]
  have expands := (EIGLinearSystem.apply_basis function (coord x)).symm
  rw [show function (coord x) = f x by
    change f (coord.symm (coord x)) = _
    rw [LinearEquiv.symm_apply_apply]] at expands
  exact expands

theorem mem_enumerate (coord : A ≃ₗ[Bit] Pos n) (f : A →ₗ[Bit] Bit) : f ∈ enumerate coord := by
  obtain ⟨coeff,read⟩ := fromCoefficients_all coord f
  exact List.mem_map.mpr ⟨coeff,mem_cubes _ _,read⟩

theorem mem_positionForms (side : ℕ) (f : Position side →ₗ[Bit] Bit) : f ∈ positionForms side :=
  mem_enumerate (layout side).position.symm f

theorem mem_dataForms (side : ℕ) (f : Data side →ₗ[Bit] Bit) : f ∈ dataForms side :=
  mem_enumerate (LinearEquiv.refl Bit (Data side)) f

end RSGPaper.QuarticEffectiveLinearForms

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticGuardEntries

open QuarticGraphSteps
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticEffectiveSteps
open QuarticEffectiveLinearForms
open ChartNumericInput

variable {side : ℕ}

theorem mem_selected {X Y : Type} {P : X → Prop} (items : List X) (test : X → Bool)
    (correct : ∀ x, test x = true ↔ P x) (emit : (x : X) → P x → Y)
    {x : X} (listed : x ∈ items) (holds : P x) : emit x holds ∈ selected items test correct emit := by
  apply List.mem_filterMap.mpr
  refine ⟨x,listed,?_⟩
  rw [dif_pos ((correct x).mpr holds)]

theorem equalNative_correct (x y : Position side) : equalNative x y = true ↔ x = y := by
  unfold equalNative
  rw [decide_eq_true_eq]
  exact ((vectorCode_injective _).comp (layout side).position.symm.injective).eq_iff

theorem rowsAt_exact {clauses : List (Clause side)} {channel : Channel} {copy : Bool}
    (source : List (Entry clauses channel copy))
    (complete : ∀ x r (req : Request clauses channel copy x r), entry req ∈ source)
    (x : Position side) (row : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit) :
    row ∈ rowsAt source x ↔ ∃ native, Request clauses channel copy x native ∧ package native = row := by
  constructor
  · intro found
    obtain ⟨⟨p,⟨r,valid⟩⟩,present,equal⟩ := List.mem_map.mp found
    have location : x = p := (equalNative_correct _ _).mp (List.mem_filter.mp present).2
    subst p
    exact ⟨r,valid,equal⟩
  · rintro ⟨r,valid,equal⟩
    exact List.mem_map.mpr ⟨entry valid,List.mem_filter.mpr ⟨complete x r valid,
      (equalNative_correct _ _).mpr rfl⟩,equal⟩

theorem mem_dataIndices (side : ℕ) (x : DataIndex side) : x ∈ dataIndices side :=
  List.mem_map.mpr ⟨QuarticSliceCoefficients.index side x,List.mem_finRange _,Equiv.symm_apply_apply _ _⟩

theorem mem_pairs {X Y : Type} {as : List X} {bs : List Y} {a : X} {b : Y}
    (ha : a ∈ as) (hb : b ∈ bs) : (a,b) ∈ pairs as bs :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem hb⟩

end RSGPaper.QuarticGuardEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticGuardDataEntries

open QuarticGraphSteps
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticProjectedData
open QuarticGuardTable
open QuarticChannelLayout
open QuarticGuardEntries
open QuarticEffectiveSteps
open QuarticEffectiveLinearForms
open ChartNumericInput
open BooleanMonomials
open CubicGauge

variable {side : ℕ}
variable (clauses : List (Clause side)) (j : Channel) (copy : Bool)

theorem outside_complete (x : Position side) (zero : read side x = 0) (i : Fin (dataWidth side)) :
    entry (Request.outsideData (clauses := clauses) (channel := j) (copy := copy) x zero i) ∈ outside clauses j copy := by
  apply List.mem_flatMap.mpr
  refine ⟨⟨x,zero⟩,?_,List.mem_map_of_mem (List.mem_finRange i)⟩
  exact mem_selected _ _ _ _ (mem_nativePositions side x) zero

theorem within_complete (a b : Fin (dataWidth side)) (same : group side a = group side b) :
    entry (Request.withinGroup (clauses := clauses) (channel := j) (copy := copy) a b same) ∈ within clauses j copy :=
  mem_selected _ _ _ _ (mem_pairs (List.mem_finRange a) (List.mem_finRange b)) same

theorem mixed_complete (a b : Fin (dataWidth side)) (different : a ≠ b) :
    entry (Request.mixedData (clauses := clauses) (channel := j) (copy := copy) a b different) ∈ mixed clauses j copy :=
  mem_selected _ _ _ _ (mem_pairs (List.mem_finRange a) (List.mem_finRange b)) different

theorem fixed_complete (trace : TraceRecords side) (agrees : trace = tripleRecord)
    (a b c : DataIndex side) (special : ¬QuarticFreeEntries.IsReal a)
    (ab : dataGroup a ≠ dataGroup b) (ac : dataGroup a ≠ dataGroup c) (bc : dataGroup b ≠ dataGroup c) :
    entry (Request.fixedTriple (clauses := clauses) (channel := j) (copy := copy) a b c special ab ac bc) ∈
      fixed clauses j copy trace agrees := by
  subst trace
  exact mem_selected _ _ _ _ (mem_pairs (mem_dataIndices side a)
    (mem_pairs (mem_dataIndices side b) (mem_dataIndices side c))) (show acceptable (a,b,c) from ⟨special,ab,ac,bc⟩)

end RSGPaper.QuarticGuardDataEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticGuardQuadraticEntries

open QuarticGuardEntries
open QuarticGuardTable
open QuarticGraphSteps
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticEffectiveSteps
open QuarticEffectiveLinearForms
open QuarticEffectiveGuardTests
open QuarticFirstCorrection (uAxis vAxis wAxis)
open QuarticFirstGuardRows (Output unitDirections)

variable {side : ℕ}
variable (clauses : List (Clause side)) (j : Channel) (copy : Bool)

theorem mem_unitEntries (x : Axis side) : x ∈ unitEntries side := by
  obtain ⟨pos,ok⟩ := x
  rcases ok with (⟨i,rfl⟩ | ⟨i,rfl⟩) | w
  · apply List.mem_append_left; apply List.mem_append_left
    exact List.mem_map_of_mem (List.mem_finRange i)
  · apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_finRange i)
  · obtain rfl : pos = wAxis (firstWidth side) := w
    apply List.mem_append_right
    exact List.mem_cons_self

theorem mem_outputs {m : ℕ} (i : Output m) : i ∈ outputs m := by
  cases i with
  | u i => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)))
  | v i => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))
  | w => exact List.mem_append_right _ List.mem_cons_self

theorem firstScalar_complete (x : Position side) :
    entry (Request.firstScalar (clauses := clauses) (channel := j) (copy := copy) x) ∈ firstScalar clauses j copy :=
  List.mem_map_of_mem (mem_nativePositions side x)

theorem secondScalar_complete (second : Position side → Position side)
    (agrees : second = QuarticNativeSecond.profile (dataWidth side)) (x : Position side) :
    entry (Request.secondScalar (clauses := clauses) (channel := j) (copy := copy) x) ∈ secondScalar clauses j copy second agrees := by
  subst second
  exact List.mem_map_of_mem (mem_nativePositions side x)

theorem firstUnit_complete (x : Position side) (unit : x ∈ unitDirections (firstWidth side))
    (i : Output (firstWidth side)) (ann : ∀ y, QuarticFirstGuardRows.row (firstWidth side) i (QuarticFirstPolar.polar x y) = 0) :
    entry (Request.firstUnit (clauses := clauses) (channel := j) (copy := copy) x unit i ann) ∈ firstUnit clauses j copy :=
  mem_selected _ _ _ _ (mem_pairs (mem_unitEntries ⟨x,unit⟩) (mem_outputs i)) ann

theorem firstPair_complete (a b : Fin (firstWidth side)) (apart : a ≠ b) :
    entry (Request.firstPair (clauses := clauses) (channel := j) (copy := copy) a b apart) ∈ firstPair clauses j copy :=
  mem_selected _ _ _ _ (mem_pairs (List.mem_finRange a) (List.mem_finRange b)) apart

theorem secondUnit_complete (x : Position side) (unit : x ∈ unitDirections (firstWidth side))
    (ℓ : Position side →ₗ[Bit] Bit) (ann : secondSupport ℓ) :
    entry (Request.secondUnit (clauses := clauses) (channel := j) (copy := copy) x unit ℓ ann) ∈ secondUnit clauses j copy :=
  mem_selected _ _ _ _ (mem_pairs (mem_unitEntries ⟨x,unit⟩) (mem_positionForms side ℓ)) ann

end RSGPaper.QuarticGuardQuadraticEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticGuardClauseEntries

open QuarticGuardEntries
open QuarticGuardTable
open QuarticGraphSteps
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticEffectiveLinearForms
open QuarticEffectiveGuardTests
open QuarticCanonicalProfiles

variable {side : ℕ}
variable (clauses : List (Clause side)) (j : Channel) (copy : Bool)

attribute [local irreducible] QuarticAuxJoint.model QuarticAuxJoint.row

theorem quadratic_complete (direction : Direction side) (dir_agrees : direction = a)
    (couple : SecondCoupler side) (row_agrees : couple = QuarticSecondJoint.row)
    (c : Clause side) (present : c ∈ clauses) (first : copy = false) (ℓ : Position side →ₗ[Bit] Bit) :
    entry (Request.secondClause (clauses := clauses) (channel := j) (copy := copy) c present first ℓ) ∈
      quadratic clauses j copy direction dir_agrees couple row_agrees := by
  subst direction
  subst couple
  unfold quadratic
  rw [dif_pos first]
  exact List.mem_flatMap.mpr ⟨⟨c,present⟩,List.mem_attach _ _,List.mem_map_of_mem (mem_positionForms side ℓ)⟩

set_option maxHeartbeats 6500000 in
theorem auxiliary_complete (direction : Direction side) (dir_agrees : direction = a)
    (tensor : Tensor side) (tensor_agrees : tensor = QuarticDataTensor.tensor (QuarticAuxJoint.model side))
    (couple : AuxiliaryCoupler side) (row_agrees : couple = QuarticAuxJoint.row)
    (c : Clause side) (present : c ∈ clauses) (first : copy = false)
    (slot : Slot side) (sign : Bool) (active : c j = some (slot,sign))
    (ℓ : Data side →ₗ[Bit] Bit) (ann : QuarticAuxJoint.Ann (literal slot sign) ℓ) :
    entry (Request.auxiliaryClause (clauses := clauses) (channel := j) (copy := copy)
        c present first slot sign active ℓ ann) ∈ auxiliary clauses j copy direction dir_agrees tensor tensor_agrees couple row_agrees := by
  subst direction
  subst couple
  unfold auxiliary
  rw [dif_pos first]
  refine List.mem_flatMap.mpr ⟨⟨c,present⟩,List.mem_attach _ _,?_⟩
  simp only [auxiliaryAt]
  split
  · rename_i absent
    rw [active] at absent
    contradiction
  · rename_i s b eq
    have same : (s,b) = (slot,sign) := Option.some.inj (eq.symm.trans active)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact mem_selected _ _ _ _ (mem_dataForms side ℓ) ann

end RSGPaper.QuarticGuardClauseEntries

end

section

set_option autoImplicit false

noncomputable section

namespace RSGPaper.QuarticGuardReindex

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

theorem rows_agree (R : Rules d r) (guard : GuardRows d r)
    (same : ∀ j copy a row, row ∈ guard j copy a ↔ row ∈ R.guardRows j copy a)
    (s : Step d) (x y : Labels r) :
    rows (replaceGuards R guard) s x = rows (replaceGuards R guard) s y ↔ rows R s x = rows R s y := by
  cases s with
  | primary | binary | clause | comparison => rfl
  | guard j copy a =>
    unfold rows replaceGuards
    rw [List.map_inj_left,List.map_inj_left]
    exact forall_congr' fun x => imp_congr (same j copy a x) Iff.rfl

private theorem preserve_raw_equality (A B : Rules d r)
    (fits : ∀ w s, Matches A w s ↔ Matches B w s)
    (equal_rows : ∀ s x y, rows A s x = rows A s y → rows B s x = rows B s y)
    (u v : Vertex d r) (eq : rawColor A u = rawColor A v) : rawColor B u = rawColor B v := by
  classical
  by_cases exists_step : ∃ s, Matches A u s
  · obtain ⟨s,holds⟩ := exists_step
    have other := same_step A u v s holds eq
    have positionEqual : u.1 = v.1 := holds.2.1.symm.trans other.2.1
    have rowEqual := equal_rows s u.2 v.2 (same_rows A u v s holds eq)
    rw [raw_at B u s ((fits u s).mp holds),raw_at B v s ((fits v s).mp other),positionEqual,rowEqual]
  · have noneA : rawColor A u = none := Classical.not_not.mp (fun h => exists_step ((raw_exists A u).mp h))
    have none_at (w : Vertex d r) (empty : rawColor A w = none) : rawColor B w = none := by
      apply Classical.not_not.mp
      intro someB
      obtain ⟨s,step⟩ := (raw_exists B w).mp someB
      exact ((raw_exists A w).mpr ⟨s,(fits w s).mpr step⟩) empty
    rw [none_at u noneA,none_at v (eq.symm.trans noneA)]

theorem same_raw_classes (R : Rules d r) (guard : GuardRows d r)
    (same : ∀ j copy a row, row ∈ guard j copy a ↔ row ∈ R.guardRows j copy a)
    (u v : Vertex d r) :
    rawColor (replaceGuards R guard) u = rawColor (replaceGuards R guard) v ↔ rawColor R u = rawColor R v :=
  ⟨preserve_raw_equality (replaceGuards R guard) R (fun _ _ => Iff.rfl)
      (fun s x y => (rows_agree R guard same s x y).mp) u v,
    preserve_raw_equality R (replaceGuards R guard) (fun _ _ => Iff.rfl)
      (fun s x y => (rows_agree R guard same s x y).mpr) u v⟩

theorem same_colored (R : Rules d r) (guard : GuardRows d r)
    (same : ∀ j copy a row, row ∈ guard j copy a ↔ row ∈ R.guardRows j copy a) :
    colored (palette (replaceGuards R guard)) = colored (palette R) := by
  ext g
  constructor <;> intro h u v
  · exact (classify_color R _ _).mpr ((same_raw_classes R guard same _ _).mp
      ((classify_color (replaceGuards R guard) _ _).mp (h u v)))
  · exact (classify_color (replaceGuards R guard) _ _).mpr ((same_raw_classes R guard same _ _).mpr
      ((classify_color R _ _).mp (h u v)))

private theorem present_iff (R : Rules d r) (w : Vertex d r) :
    (∃ i, classify R w = some i) ↔ ∃ s, Matches R w s := by
  constructor
  · rintro ⟨i,seen⟩
    apply (raw_exists R w).mp
    intro absent
    have no : classify R w = none := by simp [classify,absent]
    rw [no] at seen
    contradiction
  · rintro ⟨s,fits⟩
    exact classify_of_match R w s fits

theorem same_base (R : Rules d r) (guard : GuardRows d r) :
    baseGraph (palette (replaceGuards R guard)) = baseGraph (palette R) := by
  ext u v
  change (∃ i, classify (replaceGuards R guard) (u+v) = some i) ↔ ∃ i, classify R (u+v) = some i
  exact (present_iff (replaceGuards R guard) (u+v)).trans (present_iff R (u+v)).symm

end RSGPaper.QuarticGuardReindex

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.QuarticEffectiveGuards

open QuarticGuardEntries
open QuarticGuardTable
open QuarticGraphSteps
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticEffectiveSteps
open QuarticGuardClauseEntries
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem complete (ops : Operations side) (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (x : Position side) (r : NativeRow side) (req : Request clauses j copy x r) :
    entry req ∈ entries ops clauses j copy := by
  cases req with
  | firstScalar x =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardQuadraticEntries.firstScalar_complete _ _ _ x⟩
  | secondScalar x =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardQuadraticEntries.secondScalar_complete _ _ _
      ops.second ops.second_correct x⟩
  | firstUnit x unit i ann =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardQuadraticEntries.firstUnit_complete _ _ _ x unit i ann⟩
  | firstPair i k apart =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardQuadraticEntries.firstPair_complete _ _ _ i k apart⟩
  | secondUnit x unit ℓ ann =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardQuadraticEntries.secondUnit_complete _ _ _ x unit ℓ ann⟩
  | outsideData x zero i =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardDataEntries.outside_complete _ _ _ x zero i⟩
  | withinGroup i k eq =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardDataEntries.within_complete _ _ _ i k eq⟩
  | mixedData i k apart =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardDataEntries.mixed_complete _ _ _ i k apart⟩
  | fixedTriple i k l special ik il kl =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardDataEntries.fixed_complete _ _ _ _
      ops.traces_correct i k l special ik il kl⟩
  | secondClause c has first ℓ =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],quadratic_complete _ _ _ _
      ops.direction_correct _ ops.secondCouple_correct c has first ℓ⟩
  | auxiliaryClause c has first slot sign active ℓ ann =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],auxiliary_complete _ _ _ _
      ops.direction_correct _ ops.tensor_correct _ ops.auxiliaryCouple_correct c has first slot sign active ℓ ann⟩

theorem same_rows (ops : Operations side) (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (p : Pos (posWidth side)) (row : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit) :
    row ∈ guardRows ops clauses j copy p ↔ row ∈ QuarticGuardTable.guardRows clauses j copy p :=
  (rowsAt_exact _ (complete ops clauses j copy) _ row).trans (listed clauses j copy p row).symm

end RSGPaper.QuarticEffectiveGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticCompiledPalette

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticEffectiveGuards
open QuarticEffectiveSteps
open QuarticGuardTable
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticVertexNumbers
open QuarticEffectivePalette
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem vertexList_all (side : ℕ) (w : VertexAt side) : w ∈ vertexList side := mem_vertices _ w

theorem base_correct (ops : Operations side) (clauses : List (Clause side)) :
    baseGraph (palette ops clauses) = baseGraph (QuarticPalette.palette (QuarticGuardTable.rules clauses)) := by
  calc
    _ = baseGraph (QuarticPalette.palette (rules ops clauses)) :=
      palette_same_graph _ _ (vertexList_all side) _ (raw_correct ops clauses) _
    _ = _ := by rw [rules_correct,QuarticGuardReindex.same_base]

theorem group_correct (ops : Operations side) (clauses : List (Clause side)) :
    colored (palette ops clauses) = colored (QuarticPalette.palette (QuarticGuardTable.rules clauses)) := by
  calc
    _ = colored (QuarticPalette.palette (rules ops clauses)) :=
      palette_same_colors _ _ (vertexList_all side) _ (raw_correct ops clauses) _
    _ = _ := by rw [rules_correct,QuarticGuardReindex.same_colored _ _ (same_rows ops clauses)]

end RSGPaper.QuarticCompiledPalette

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
open QuarticCanonicalResidual
open QuarticStepUniqueness (guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

abbrev VertexAt (side : ℕ) := Vertex (fun _ => posWidth side) (fun _ => labWidth side)

end RSGPaper.QuarticSufficiency

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticGraphSize

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticChannelLayout

theorem sum_width (n : ℕ) : (∑ i : Factor, width (fun _ => n) i) = 14*n+2 := by
  rw [Fintype.sum_sum_type]
  simp [width, Finset.sum_const, Fintype.card_prod]

theorem cube_card (n : ℕ) : Fintype.card (Pos n) = 2^n := by
  simp only [Pos,Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem product_order (d r : ℕ) :
    Fintype.card (Vertex (fun _ => d) (fun _ => r)) = 2^(14*(d+r)+4) := by
  rw [Fintype.card_congr (chart (fun _ => d) (fun _ => r)).coord]
  change Fintype.card (Pos (∑ i : Factor, width (fun _ => d) i) ×
    Pos (∑ i : Factor, width (fun _ => r) i)) = _
  rw [Fintype.card_prod,cube_card,cube_card,← pow_add,sum_width,sum_width]
  congr 1
  omega

theorem order_from_side (side : ℕ) : Fintype.card (Vertex
    (fun _ => positionWidth (firstWidth side)) (fun _ => labelWidth (dataWidth side) (firstWidth side))) =
    2^coloredExponent side := by
  rw [product_order]
  congr 1
  unfold labelWidth positionWidth firstWidth nativeWidth fieldWidth coloredExponent
  omega

end RSGPaper.QuarticGraphSize

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticGraphReduction

open RSGRecognition
open QuarticGuardTable
open QuarticSufficiency
open QuarticCanonicalWitness
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphColors
open QuarticGraphSteps (binaryGeometry)
open QuarticUncoloredChart
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem colored_transitive (clauses : List (Clause side)) :
    ∀ u v : VertexAt side, ∃ π : colored (basePalette clauses), π.val u = v := by
  intro u v
  let R := QuarticGuardTable.rules clauses
  refine ⟨⟨QuarticCayley.translation (u+v),
    QuarticCayley.translation_preserves (QuarticPalette.classify R) (QuarticPalette.classify_zero R) _⟩,?_⟩
  change u+v+u = v
  rw [add_comm u v,add_assoc,QuarticCayley.double,add_zero]

theorem colored_neighbors (clauses : List (Clause side)) :
    ∀ u : VertexAt side, ∃ v, (baseGraph (basePalette clauses)).Adj u v := by
  let R := QuarticGuardTable.rules clauses
  let step : VertexAt side := (binaryGeometry false,0)
  have way : QuarticPalette.Matches R step (.binary false) := ⟨trivial,rfl,fun _ _ => rfl⟩
  obtain ⟨k,color⟩ := QuarticPalette.classify_of_match R step _ way
  intro u
  refine ⟨u+step,k,?_⟩
  change QuarticPalette.classify R (u+(u+step)) = some k
  rw [QuarticCayley.cancel_twice]
  exact color

end RSGPaper.QuarticGraphReduction

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

namespace RSGPaper.QuarticEffectiveGraph

open RSGRecognition
open QuarticGuardTable
open QuarticGraphReduction
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphSteps
open QuarticChannelLayout
open QuarticUncoloredChart
open QuarticCompiledPalette (VertexAt)
open ColorRemovalAction
open ColorRemovalAutomorphisms
open ColorRemovalGraph

variable {side : ℕ}

attribute [local irreducible] operations QuarticCompiledPalette.raw

theorem base_correct (clauses : List (Clause side)) : baseGraph (palette clauses) = baseGraph (basePalette clauses) :=
  QuarticCompiledPalette.base_correct _ _

theorem group_correct (clauses : List (Clause side)) : colored (palette clauses) = colored (basePalette clauses) :=
  QuarticCompiledPalette.group_correct _ _

private theorem dedup_length {A : Type} [BEq A] (xs : List A) : xs.eraseDups.length ≤ xs.length := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ ((dedup_length _).trans (List.length_filter_le _ xs))
termination_by xs.length
decreasing_by exact lt_of_le_of_lt (List.length_filter_le _ _) (Nat.lt_succ_self _)

theorem colors_bound (clauses : List (Clause side)) : numColors clauses ≤ 2^coloredExponent side := by
  unfold numColors QuarticEffectivePalette.keys
  have flt := List.length_filterMap_le (QuarticCompiledPalette.raw (operations side) clauses)
    (QuarticCompiledPalette.vertexList side)
  have vertexLength : (QuarticCompiledPalette.vertexList side).length = 2^coloredExponent side := by
    let C := QuarticEffectiveChart.chart (posWidth side) (labWidth side)
    change (List.ofFn (QuarticVertexNumbers.vertexIndex C).symm).length = _
    rw [List.length_ofFn]
    change 2^((14*posWidth side+2)+(14*labWidth side+2)) = 2^coloredExponent side
    congr 1
    simp only [posWidth,labWidth,positionWidth,labelWidth,firstWidth,nativeWidth,fieldWidth,coloredExponent]
    omega
  exact (dedup_length _).trans (flt.trans vertexLength.le)

private theorem compatible_iff {U : Type} {G H : SimpleGraph U} {A B : Subgroup (Equiv.Perm U)}
    (same_graph : G=H) (same_group : A=B) (k : IndexKind) :
    (∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ ∀ a, (σ a).val ∈ A) ↔
      (∃ σ : IdxType H k → GraphAut H, IsSystem H k σ ∧ ∀ a, (σ a).val ∈ B) := by
  subst H
  subst B
  exact Iff.rfl

set_option maxHeartbeats 5000000 in
theorem shape_proved (fuel : Word) (clauses : List (Clause side)) (width : fuel.length = 2^labelDimension side) :
    let G := graph fuel clauses
    G.Connected ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      (∃ e : colored (palette clauses) × ColorRemovalGroup.SideAction (labelDimension side) ≃* GraphAut G,
        ∀ p, (e p).val = p.2.on p.1.val) ∧ IsVertexTransitive G ∧
      (∀ k : IndexKind, HasSystem G k ↔
        ∃ σ : IdxType (baseGraph (basePalette clauses)) k → GraphAut (baseGraph (basePalette clauses)),
          IsSystem (baseGraph (basePalette clauses)) k σ ∧ ∀ a, (σ a).val ∈ colored (basePalette clauses)) := by
  have wide : 5 ≤ coloredExponent side := by unfold coloredExponent; omega
  have baseSize := order_from_side side
  obtain ⟨connectedBase,bipBase,_⟩ := QuarticPrimaryLayout.graph_properties (fun _ => layout side)
    (fun _ => geometric_width side) (clauseSet clauses) (clause_high clauses) (guardRows clauses)
  have connected : (baseGraph (palette clauses)).Connected := by rw [base_correct]; exact connectedBase
  have neighbors : ∀ u, ∃ v, (baseGraph (palette clauses)).Adj u v := by
    rw [base_correct]
    exact colored_neighbors clauses
  obtain ⟨conn,bip,actions,trans,systems⟩ :=
    ColorRemovalWordPlan.numeric_color_removal (palette clauses) fuel (coloredExponent side)
      wide baseSize.le (colors_bound clauses) width connected neighbors
  have bipartite : (baseGraph (palette clauses)).IsBipartite := by rw [base_correct]; exact bipBase
  obtain ⟨bip,prime⟩ := bip bipartite
  have inherited : ∀ u v, ∃ g : colored (palette clauses), g.val u = v := by
    rw [group_correct]
    exact colored_transitive clauses
  refine ⟨conn,bip,prime,actions,trans inherited,?_⟩
  intro k
  exact (systems k).trans (compatible_iff (base_correct clauses) (group_correct clauses) k)

end RSGPaper.QuarticEffectiveGraph

end

theorem solution :
∀ {side : ℕ} (fuel : RSGRecognition.Word) (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  List.length fuel = 2 ^ RSGPaper.QuarticGraphReduction.labelDimension side →
    have G := RSGPaper.QuarticEffectiveGraph.graph fuel clauses;
    G.Connected ∧
      G.IsBipartite ∧
        RSGPaper.NoNontrivialModule G ∧
          (∃ (e :
              ↥(RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticEffectiveGraph.palette clauses)) ×
                  RSGPaper.ColorRemovalGroup.SideAction (RSGPaper.QuarticGraphReduction.labelDimension side) ≃*
                ↥(RSGRecognition.GraphAut G)),
              ∀
                (p :
                  ↥(RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticEffectiveGraph.palette clauses)) ×
                    RSGPaper.ColorRemovalGroup.SideAction (RSGPaper.QuarticGraphReduction.labelDimension side)),
                (e p).val = p.2.on p.1.val) ∧
            RSGPaper.IsVertexTransitive G ∧
              ∀ (k : RSGPaper.IndexKind),
                RSGPaper.HasSystem G k ↔
                  ∃ (σ :
                    RSGPaper.IdxType
                        (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                          (RSGPaper.QuarticGraphReduction.basePalette clauses))
                        k →
                      ↥(RSGRecognition.GraphAut
                          (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                            (RSGPaper.QuarticGraphReduction.basePalette clauses)))),
                    RSGPaper.IsSystem
                        (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                          (RSGPaper.QuarticGraphReduction.basePalette clauses))
                        k σ ∧
                      ∀
                        (a :
                          RSGPaper.IdxType
                            (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                              (RSGPaper.QuarticGraphReduction.basePalette clauses))
                            k),
                        ↑(σ a) ∈
                          RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticGraphReduction.basePalette clauses) := by
  exact RSGPaper.QuarticEffectiveGraph.shape_proved
#print axioms solution
