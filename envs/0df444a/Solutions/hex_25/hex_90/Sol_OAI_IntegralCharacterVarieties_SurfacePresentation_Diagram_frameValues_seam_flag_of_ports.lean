-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_seam_flag_of_ports
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:53:01.091336+00:00
-- url     : https://prove2.me/submissions/cc23510a-f8f4-437c-9919-002e8c85b994

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.ModularLattice
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_09.hex_a4.Def_OAICharVarSeams000
import Definitions.hex_c1.hex_28.Def_OAIQ529CVS000

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_Flags
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.NamedBandGrades.grade_section _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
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

lemma filteredMatrixStabilizer_iff {R : Type*} [CommRing R] {α β : Type*}
    [Fintype β] (a : α → ℕ) (b : β → ℕ) (M : Matrix α β R) :
    M ∈ filteredMatrixStabilizer a b ↔
      ∀ k q, q ∈ coordinatePrefix R b (k+1) →
        M *ᵥ q ∈ coordinatePrefix R a k := by
  constructor
  · intro hM k q hq i hi
    apply Finset.sum_eq_zero
    intro j _
    change M i j * q j = 0
    by_cases h : b j ≤ a i
    · rw [hM i j h,zero_mul]
    · rw [hq j (by omega),mul_zero]
  · intro hM i j hij
    have hq : Pi.single j (1:R) ∈ coordinatePrefix R b (b j+1) := by
      intro t ht
      have hne : t ≠ j := by intro H; subst t; omega
      exact Pi.single_eq_of_ne hne _
    have H := hM (b j) (Pi.single j 1) hq i hij
    simpa [Matrix.mulVec_single,Matrix.col] using H


end IntegralCharacterVarieties
namespace IntegralCharacterVarieties
open scoped Classical
variable {R : Type*} [CommRing R] {α : Type*} (a : α → ℕ)

/-- The strict-upper criterion is valid over every full coefficient ring. -/
theorem sameCoordinateFlag_iff_lowering (e : (α → R) ≃ₗ[R] (α → R)) :
    SameCoordinateFlag a e ↔ ∀ k v, v ∈ coordinatePrefix R a (k+1) →
      e v-v ∈ coordinatePrefix R a k := by
  constructor
  · rintro ⟨hF,hG⟩ k v hv i hi
    have hev : e v ∈ coordinatePrefix R a (k+1) := by
      rw [← hF (k+1)]
      exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
    change e v i-v i=0
    by_cases he : a i=k
    · have hg := congrFun (hG k v hv) ⟨i,he⟩
      exact sub_eq_zero.mpr hg
    · have hki : k+1 ≤ a i := by omega
      rw [hev i hki,hv i hki,sub_self]
  · intro h
    have hforward : ∀ k v, v ∈ coordinatePrefix R a k → e v ∈ coordinatePrefix R a k := by
      intro k v hv
      cases k with
      | zero =>
        rw [prefix_zero_eq_bot] at hv ⊢
        have hv0 : v=0 := hv
        simp only [hv0,map_zero,Submodule.mem_bot]
      | succ k =>
        have hh := h k v hv
        have hh' := prefix_mono a (Nat.le_succ k) hh
        simpa only [sub_add_cancel] using (coordinatePrefix R a (k+1)).add_mem hh' hv
    constructor
    · intro k
      induction k with
      | zero => simp [prefix_zero_eq_bot]
      | succ k ih =>
        apply le_antisymm
        · rintro _ ⟨v,hv,rfl⟩
          exact hforward (k+1) v hv
        · intro v hv
          have hd := h k v hv
          rw [← ih] at hd
          rcases Submodule.mem_map.mp hd with ⟨u,hu,heu⟩
          apply Submodule.mem_map.mpr
          refine ⟨v-u,(coordinatePrefix R a (k+1)).sub_mem hv (prefix_mono a (Nat.le_succ k) hu),?_⟩
          simp only [map_sub]
          change e v-e u=v
          change e u=e v-v at heu
          rw [heu]
          abel
    · intro k v hv
      ext i
      have hh := h k v hv i.val (le_of_eq i.property.symm)
      exact sub_eq_zero.mp hh

variable {V : Type*} [AddCommGroup V] [Module R V]

lemma sameFramedFlag_iff (e f : (α → R) ≃ₗ[R] V) :
    SameFramedFlag a e f ↔ SameCoordinateFlag a (e.trans f.symm) := by
  constructor
  · rintro ⟨hF,hG⟩
    constructor
    · intro k
      apply le_antisymm
      · rintro _ ⟨v,hv,rfl⟩
        have he : e v ∈ framedPrefix a e k := Submodule.mem_map.mpr ⟨v,hv,rfl⟩
        rw [hF k] at he
        rcases Submodule.mem_map.mp he with ⟨w,hw,hew⟩
        change f.symm (e v) ∈ coordinatePrefix R a k
        change f w=e v at hew
        rw [← hew,LinearEquiv.symm_apply_apply]
        exact hw
      · intro v hv
        have hf : f v ∈ framedPrefix a f k := Submodule.mem_map.mpr ⟨v,hv,rfl⟩
        rw [← hF k] at hf
        rcases Submodule.mem_map.mp hf with ⟨w,hw,hew⟩
        apply Submodule.mem_map.mpr
        refine ⟨w,hw,?_⟩
        change f.symm (e w)=v
        change e w=f v at hew
        rw [hew,LinearEquiv.symm_apply_apply]
    · intro k v hv
      have hg := hG k (e v) (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
      simpa only [framedGrade,LinearMap.comp_apply,LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply] using hg.symm
  · rintro ⟨hF,hG⟩
    constructor
    · intro k
      apply le_antisymm
      · rintro _ ⟨v,hv,rfl⟩
        have hh : (e.trans f.symm) v ∈ coordinatePrefix R a k := by
          rw [← hF k]
          exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
        exact Submodule.mem_map.mpr ⟨(e.trans f.symm) v,hh,by simp⟩
      · rintro _ ⟨v,hv,rfl⟩
        rw [← hF k] at hv
        rcases Submodule.mem_map.mp hv with ⟨w,hw,hew⟩
        exact Submodule.mem_map.mpr ⟨w,hw,by simpa only [LinearEquiv.coe_coe,
          LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] using congrArg f hew⟩
    · rintro k _ ⟨v,hv,rfl⟩
      simpa only [framedGrade,LinearMap.comp_apply,LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply] using (hG k v hv).symm

end IntegralCharacterVarieties
open scoped Classical Matrix

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_SurfacePresentation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties
open scoped Classical Matrix

namespace MatrixIso
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Identified-flag equality, in matrix coordinates without equating or forgetting any of its named fibers. -/
theorem sameFramedFlag_iff (a : α → ℕ) (x y : MatrixIso R α β) :
    SameFramedFlag a x.linearEquiv y.linearEquiv ↔
      ∀ i j, a j ≤ a i → (y.inv*x.val) i j=(1 : Matrix α α R) i j := by
  rw [IntegralCharacterVarieties.sameFramedFlag_iff,sameCoordinateFlag_iff_lowering]
  have hM := filteredMatrixStabilizer_iff a a (y.inv*x.val-1)
  have hact : ∀ v : α → R,
      (y.inv*x.val-1) *ᵥ v=(x.linearEquiv.trans y.linearEquiv.symm) v-v := by
    intro v
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    congr 1
    exact (Matrix.mulVec_mulVec _ _ _).symm
  simp only [hact] at hM
  rw [← hM]
  change (∀ i j, a j ≤ a i → (y.inv*x.val) i j-(1 : Matrix α α R) i j=0) ↔ _
  simp only [sub_eq_zero]

end MatrixIso
end IntegralCharacterVarieties

namespace IntegralCharacterVarieties
open scoped Classical Matrix

attribute [instance] FlagComparison.sourceFinite FlagComparison.targetFinite

end IntegralCharacterVarieties

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_GeneratorGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
open HomTransport
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma unit_linearEquiv {n : ℕ} (x : (Matrix (Fin n) (Fin n) R)ˣ) :
    (unit x).linearEquiv=matrixUnitEquiv x := by
  apply LinearEquiv.ext
  intro v
  rfl
end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_RefinedDiagram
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

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)

lemma frameValues_attach (f : D.PortFrames (R:=R)) (p : LocalPort V D.ports.kind) :
    D.frameValues f (D.ports.attach p).1 (D.ports.attach p).2=D.localFrameUnit f p := by
  unfold frameValues
  generalize_proofs h
  have aux {I : Type} (T : I → Type) (w : (i : I) → T i)
      {i j : I} (he : i=j) (ht : T i=T j) : cast ht (w i)=w j := by
    subst j
    rfl
  exact aux _ (D.localFrameUnit f) (D.ports.attach.symm_apply_apply p) h

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_NamedSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R α β α' β' : Type*} [CommRing R] [Fintype α] [Fintype β]
  [Fintype α'] [Fintype β']
lemma sameFramedFlag_reindex (a : α → ℕ) (x y : MatrixIso R α β)
    (e : α' ≃ α) (f : β' ≃ β)
    (h : SameFramedFlag a x.linearEquiv y.linearEquiv) :
    SameFramedFlag (fun i => a (e i)) (x.reindex e f).linearEquiv (y.reindex e f).linearEquiv := by
  rw [sameFramedFlag_iff] at h ⊢
  intro i j hij
  change (y.inv.submatrix e f * x.val.submatrix f e) i j = _
  rw [Matrix.submatrix_mul_equiv]
  change (y.inv*x.val) (e i) (e j)=_
  rw [h (e i) (e j) hij]
  exact congrFun (congrFun (Matrix.submatrix_one_equiv e) i) j
end IntegralCharacterVarieties.MatrixIso
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R α β α' β' : Type*} [CommRing R] [Fintype α] [Fintype β]
  [Fintype α'] [Fintype β']
lemma sameFramedFlag_reindex_iff (a : α → ℕ) (x y : MatrixIso R α β)
    (e : α' ≃ α) (f : β' ≃ β) :
    SameFramedFlag (fun i => a (e i)) (x.reindex e f).linearEquiv
      (y.reindex e f).linearEquiv ↔ SameFramedFlag a x.linearEquiv y.linearEquiv := by
  constructor
  · intro h
    rw [sameFramedFlag_iff] at h ⊢
    intro i j hij
    have hh := h (e.symm i) (e.symm j) (by simpa only [Equiv.apply_symm_apply] using hij)
    change (y.inv.submatrix e f * x.val.submatrix f e) (e.symm i) (e.symm j)=_ at hh
    rw [Matrix.submatrix_mul_equiv] at hh
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply,
      Matrix.one_apply,Equiv.symm_apply_eq,Equiv.apply_symm_apply] using hh
  · exact sameFramedFlag_reindex a x y e f
end IntegralCharacterVarieties.MatrixIso
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_FramedFlags
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)
lemma namedColumnsMatch_refl (s : S) : D.namedColumnsMatch (s:=s) rfl=Equiv.refl _ := by
  apply Equiv.ext
  intro i
  apply Sigma.ext (by rfl)
  apply (Fin.heq_ext_iff rfl).mpr
  rfl
lemma portColumnMatch_named_forward (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portColumnMatch p u h).trans (D.portNamedColumns u).symm=
      (D.portNamedColumns p).symm.trans (D.namedColumnsMatch h) := by
  apply Equiv.ext
  intro i
  have hh : (((D.portColumnMatch p u h).trans (D.portNamedColumns u).symm) i).1=
      (((D.portNamedColumns p).symm.trans (D.namedColumnsMatch h)) i).1 := by
    change (D.ports.childEquiv u) ((D.ports.childEquiv u).symm
      (finCongr (congrArg arity h) ((D.ports.childEquiv p) i.1)))=_
    exact Equiv.apply_symm_apply _ _
  apply Sigma.ext hh
  apply (Fin.heq_ext_iff (congrArg (D.childDim (D.ports.attach u).1) hh)).mpr
  rfl
lemma portColumnMatch_named (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    ((D.portNamedColumns p).symm.trans (D.namedColumnsMatch h)).trans (D.portNamedColumns u)=
      D.portColumnMatch p u h := by
  rw [←D.portColumnMatch_named_forward p u h, Equiv.trans_assoc,
    Equiv.symm_trans_self,Equiv.trans_refl]
lemma namedColumnsMatch_index {s t : S} (h : s=t) :
    (D.namedColumnsMatch h).trans (blockIndex (D.childDim t)).symm=
      ((blockIndex (D.childDim s)).symm).trans (finCongr (congrArg D.seamDim h)) := by
  subst t
  erw [D.namedColumnsMatch_refl]
  have he : finCongr (congrArg D.seamDim (rfl : s=s))=Equiv.refl _ := by ext i; rfl
  erw [he]
  rfl
lemma portColumnMatch_index (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portColumnMatch p u h).trans (D.portColumnIndex u)=
      (D.portColumnIndex p).trans (finCongr (congrArg D.seamDim h)) := by
  rw [←D.portColumnMatch_named p u h]
  change ((((D.portNamedColumns p).symm.trans (D.namedColumnsMatch h)).trans
    (D.portNamedColumns u)).trans ((D.portNamedColumns u).symm.trans (blockIndex (D.childDim _)).symm))=
    (((D.portNamedColumns p).symm.trans (blockIndex (D.childDim _)).symm).trans _)
  erw [Equiv.trans_assoc,Equiv.trans_assoc,←Equiv.trans_assoc (D.portNamedColumns u),
    Equiv.self_trans_symm,Equiv.refl_trans, D.namedColumnsMatch_index h]
  exact (Equiv.trans_assoc _ _ _).symm
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)
lemma portColumnMatch_from_index (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portColumnIndex p).symm.trans (D.portColumnMatch p u h)=
      (finCongr (congrArg D.seamDim h)).trans (D.portColumnIndex u).symm := by
  apply Equiv.ext
  intro i
  apply (D.portColumnIndex u).injective
  have hh := Equiv.congr_fun (D.portColumnMatch_index p u h) ((D.portColumnIndex p).symm i)
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using hh
lemma portParentMatch_from_index (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portRowIndex p).symm.trans (D.portParentMatch p u h)=
      (finCongr (congrArg D.seamDim h)).trans (D.portRowIndex u).symm := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  rfl
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression HomTransport
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)
/-- Framed-flag transport respecting the seam child enumeration. -/
lemma localFrameFlag_match (f : D.PortFrames (R:=R))
    (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (hs : SameFramedFlag (fun i => D.seamGrade (D.ports.attach p).1 (D.portColumnIndex p i))
      (f p).linearEquiv
      ((f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)).linearEquiv) :
    SameFramedFlag (D.seamGrade (D.ports.attach p).1)
      (MatrixIso.unit (D.localFrameUnit f p)).linearEquiv
      ((MatrixIso.unit (D.localFrameUnit f u)).reindex
        (finCongr (congrArg D.seamDim h)) (finCongr (congrArg D.seamDim h))).linearEquiv := by
  have hx : (MatrixIso.unit (D.localFrameUnit f p)).reindex
      (D.portColumnIndex p) (D.portRowIndex p)=f p := by
    simp only [localFrameUnit,MatrixIso.unit_toUnit,MatrixIso.reindex_reindex_eq,
      Equiv.self_trans_symm,MatrixIso.reindex_refl_eq]
  have hy : ((MatrixIso.unit (D.localFrameUnit f u)).reindex
      (finCongr (congrArg D.seamDim h)) (finCongr (congrArg D.seamDim h))).reindex
      (D.portColumnIndex p) (D.portRowIndex p)=
      (f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h) := by
    simp only [localFrameUnit,MatrixIso.unit_toUnit,MatrixIso.reindex_reindex_eq,
      ←D.portColumnMatch_from_index p u h,←D.portParentMatch_from_index p u h,
      ←Equiv.trans_assoc,Equiv.self_trans_symm,Equiv.refl_trans]
  apply (MatrixIso.sameFramedFlag_reindex_iff _ _ _
    (D.portColumnIndex p) (D.portRowIndex p)).mp
  rw [hx,hy]
  exact hs
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression HomTransport
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)
/-- Attached negative and positive ports determine the seam framed-flag condition. -/
lemma frameValues_seam_flag_of_ports_oai (f : D.PortFrames (R:=R))
    (p u : LocalPort V D.ports.kind) (s : S)
    (hp : D.ports.attach p=(s,false)) (hu : D.ports.attach u=(s,true))
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (hs : SameFramedFlag (fun i => D.seamGrade (D.ports.attach p).1 (D.portColumnIndex p i))
      (f p).linearEquiv
      ((f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)).linearEquiv) :
    SameFramedFlag (D.seamGrade s)
      (matrixUnitEquiv (D.frameValues f s false))
      (matrixUnitEquiv (D.frameValues f s true)) := by
  have hh := D.localFrameFlag_match f p u h hs
  rw [←D.frameValues_attach,←D.frameValues_attach] at hh
  have aux {a b : S × Bool} (ha : a=(s,false)) (hb : b=(s,true))
      (he : a.1=b.1)
      (ht : SameFramedFlag (D.seamGrade a.1)
        (MatrixIso.unit (D.frameValues f a.1 a.2)).linearEquiv
        ((MatrixIso.unit (D.frameValues f b.1 b.2)).reindex
          (finCongr (congrArg D.seamDim he)) (finCongr (congrArg D.seamDim he))).linearEquiv) :
      SameFramedFlag (D.seamGrade s)
        (matrixUnitEquiv (D.frameValues f s false))
        (matrixUnitEquiv (D.frameValues f s true)) := by
    subst a
    subst b
    simpa only [finCongr_refl,MatrixIso.reindex_refl_eq,MatrixIso.unit_linearEquiv] using ht
  exact aux hp hu h hh
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_seam_flag_of_ports_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_seam_flag_of_ports_oai
