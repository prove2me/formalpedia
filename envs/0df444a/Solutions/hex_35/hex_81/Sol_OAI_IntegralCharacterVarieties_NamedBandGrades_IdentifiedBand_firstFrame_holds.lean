-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.firstFrame_holds
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:22:43.066276+00:00
-- url     : https://prove2.me/submissions/a4add40a-1200-4928-a5bb-24fc7a26f1e8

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
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_AtomicFrames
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
namespace AtomicData
variable {k : Kind} {A : Type*} (D : AtomicData k A)

variable [Fintype A]

lemma atom_port (p : k.table.Port) (i : D.localRanks.Columns p) :
    D.atom ⟨p,none⟩ (D.portEquiv p i)=D.atom ⟨p,some i.1⟩ i.2 := by
  change ((D.enum ⟨p,none⟩).symm ((D.enum ⟨p,none⟩)
    (D.flatten p ⟨i.1,(D.enum ⟨p,some i.1⟩).symm i.2⟩))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end AtomicData
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_VertexGauge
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

lemma finite_basis_transport {I : Type*} (r : I → ℕ)
    (G : (i : I) → MatrixIso R (Fin (r i)) (Fin (r i)))
    (i j : I) (a b : ℕ) (ha : a=r i) (hb : b=r j) (hij : i=j) (hab : a=b) :
    ((G j).reindex (finCongr hb) (finCongr hb)).reindex (finCongr hab) (finCongr hab)=
      (G i).reindex (finCongr ha) (finCongr ha) := by
  subst j
  subst b
  simp only [finCongr_refl,reindex_refl_eq]

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_GradeMaps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
variable {R V α β : Type*} [CommRing R] [AddCommGroup V] [Module R V]

lemma grade_sumGrades (a : α → ℕ) (b : β → ℕ)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R)) (k : ℕ) (v : α → R) :
    coordinateGrade R b k (sumGrades a b q v)=q k (coordinateGrade R a k v) := by
  ext i
  rcases i with ⟨i,hi⟩
  subst k
  rfl

lemma prefix_sumGrades (a : α → ℕ) (b : β → ℕ)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R)) (k : ℕ) :
    (coordinatePrefix R a k).map (sumGrades a b q).toLinearMap=coordinatePrefix R b k := by
  have hh (a : α → ℕ) (b : β → ℕ)
      (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R))
      (v : α → R) (hv : v∈coordinatePrefix R a k) :
      sumGrades a b q v∈coordinatePrefix R b k := by
    intro i hi
    have hz : coordinateGrade R a (b i) v=0 := by
      ext j
      exact hv j.val (j.property.symm ▸ hi)
    have he := congrFun (grade_sumGrades a b q (b i) v) ⟨i,rfl⟩
    rw [hz,map_zero] at he
    exact he
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact hh a b q v hv
  · intro v hv
    let w := sumGrades b a (fun k => (q k).symm) v
    have hw : w∈coordinatePrefix R a k := by
      intro i hi
      have hz : coordinateGrade R b (a i) v=0 := by
        ext j
        exact hv j.val (j.property.symm ▸ hi)
      have he := congrFun (grade_sumGrades b a (fun k => (q k).symm) (a i) v) ⟨i,rfl⟩
      rw [hz,map_zero] at he
      exact he
    refine ⟨w,hw,?_⟩
    ext i
    have he := congrFun (grade_sumGrades a b q (b i) w) ⟨i,rfl⟩
    rw [show coordinateGrade R a (b i) w=(q (b i)).symm (coordinateGrade R b (b i) v) from
      grade_sumGrades b a (fun k => (q k).symm) (b i) v,
      LinearEquiv.apply_symm_apply] at he
    exact he

lemma sumGrades_symm (a : α → ℕ) (b : β → ℕ)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R)) :
    (sumGrades a b q).symm=sumGrades b a (fun k => (q k).symm) := by
  ext v i
  rfl

/-- Convert named grade maps to full seam frames by a block-diagonal correction over the coefficient
ring. -/
theorem namedFrame_holds (a : α → ℕ) (b : β → ℕ)
    (e : (α → R) ≃ₗ[R] V) (f : (β → R) ≃ₗ[R] V)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R))
    (hp : ∀ k,framedPrefix a e k=framedPrefix b f k)
    (hg : ∀ k v,v∈framedPrefix a e (k+1) → q k (framedGrade a e k v)=framedGrade b f k v) :
    SameFramedFlag b ((sumGrades a b q).symm.trans e) f := by
  have hp' (k : ℕ) : framedPrefix b ((sumGrades a b q).symm.trans e) k=framedPrefix a e k := by
    change (coordinatePrefix R b k).map (e.toLinearMap.comp (sumGrades a b q).symm.toLinearMap)=_
    rw [Submodule.map_comp,sumGrades_symm,prefix_sumGrades]
    rfl
  refine ⟨fun k => (hp' k).trans (hp k),?_⟩
  intro k v hv
  rw [hp'] at hv
  change coordinateGrade R b k (sumGrades a b q (e.symm v))=framedGrade b f k v
  rw [grade_sumGrades]
  exact hg k v hv
end IntegralCharacterVarieties.NamedBandGrades
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_Endpoints
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.MatrixIso.block_symm _root_.OAI.IntegralCharacterVarieties.MatrixIso.symm_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.trans_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_block _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_inv _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_mul _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_toUnit _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma basis_at_color (v : Fin (w.shape.atomicBand.length+1))
    (p : (w.shape.atomicBand.kind v).table.Port)
    (a : Option ((w.shape.atomicBand.kind v).table.Child p))
    (c : Option (Secondary n n)) (hc : (w.shape.atomicBand.decoration v).color ⟨p,a⟩=c)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,a⟩=freshRank r w.shape.secondaryRank c) :
    ((w.vertexBases v).basis p a).reindex (finCongr hr).symm (finCongr hr).symm=w.colorGauge c := by
  have hh := MatrixIso.finite_basis_transport (freshRank r w.shape.secondaryRank) w.colorGauge
    c ((w.shape.atomicBand.decoration v).color ⟨p,a⟩)
    (freshRank r w.shape.secondaryRank c) ((w.shape.vertexAtoms v).rank ⟨p,a⟩)
    rfl (w.shape.vertexAtoms_rank v ⟨p,a⟩) hc.symm hr.symm
  change (((w.colorGauge ((w.shape.atomicBand.decoration v).color ⟨p,a⟩)).reindex
    (finCongr (w.shape.vertexAtoms_rank v ⟨p,a⟩))
    (finCongr (w.shape.vertexAtoms_rank v ⟨p,a⟩))).reindex
    (finCongr hr.symm) (finCongr hr.symm))=w.colorGauge c
  simpa only [finCongr_refl,MatrixIso.reindex_refl_eq] using hh

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
lemma linearEquiv_block {ι : Type*} [Fintype ι] {a b : ι → Type*}
    [∀ i,Fintype (a i)] [∀ i,Fintype (b i)]
    (f : ∀ i,MatrixIso R (a i) (b i)) (x : ((i : ι) × a i) → R) (i : ι) (j : b i) :
    (block f).linearEquiv x ⟨i,j⟩=(f i).linearEquiv (fun t => x ⟨i,t⟩) j := by
  change ∑ t,Matrix.blockDiagonal' (fun i => (f i).val) ⟨i,j⟩ t*x t=_
  rw [Fintype.sum_sigma]
  simp [Matrix.blockDiagonal',MatrixIso.linearEquiv,Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
end IntegralCharacterVarieties.MatrixIso
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
open scoped Classical
variable {R A : Type} [CommRing R] [Fintype A] {k : Kind}
    (D : AtomicData k A) (G : D.localRanks.CoherentBases (R:=R))
lemma reframe_inverse (p : k.table.Port) (v : D.localRanks.Parent p → R)
    (c : k.table.Child p) (i : Fin (D.rank ⟨p,some c⟩)) :
    (G.reframe D.frame p).linearEquiv.symm v ⟨c,i⟩=
      (G.basis p (some c)).linearEquiv
        (fun j => (G.basis p none).linearEquiv.symm v (D.portEquiv p ⟨c,j⟩)) i := by
  rw [LocalRanks.CoherentBases.reframe,MatrixIso.linearEquiv_trans_symm_apply,
    MatrixIso.linearEquiv_trans_symm_apply]
  change (MatrixIso.block (fun a => G.basis p (some a))).linearEquiv _ ⟨c,i⟩=_
  refine (MatrixIso.linearEquiv_block (fun a => G.basis p (some a))
    ((D.frame p).linearEquiv.symm ((G.basis p none).linearEquiv.symm v)) c i).trans ?_
  apply congrArg (fun x => (G.basis p (some c)).linearEquiv x i)
  funext j
  exact MatrixIso.linearEquiv_congr_symm_apply _ _ _
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical
variable {R : Type} [CommRing R] {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
lemma linearEquiv_reindex_symm (f : MatrixIso R α β) (a : γ ≃ α) (b : δ ≃ β)
    (x : δ → R) (j : γ) :
    (f.reindex a b).linearEquiv.symm x j=f.linearEquiv.symm (fun i => x (b.symm i)) (a j) :=
  linearEquiv_reindex f.symm b a x j
end IntegralCharacterVarieties.MatrixIso
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma fiberEnum_atom (v : Fin (w.shape.atomicBand.length+1)) (z)
    (c : Option (Secondary n n)) (hc : (w.shape.atomicBand.decoration v).color z=c)
    (hr : (w.shape.vertexAtoms v).rank z=freshRank r w.shape.secondaryRank c)
    (i : Fin ((w.shape.vertexAtoms v).rank z)) :
    ((w.fiberEnum c).symm (finCongr hr i)).val=(w.shape.vertexAtoms v).atom z i := by
  subst c
  change ((Fintype.equivFin _).symm
    ((finCongr (w.shape.card_facetAtoms _)).symm (finCongr hr i))).val=_
  rfl

lemma parentGauge_inverse (v : Fin r → K) (i : Fin r) :
    w.parentGauge.symm v i=w.frame.symm v ((w.fiberEnum none).symm i).val := rfl

lemma rowGauge_apply (i : Fin n) (v : Fin (w.shape.secondaryRank (.row i)) → K) (j : Fin (s i)) :
    w.rowGauge i v (finCongr (w.rowRanks i) j)=
      w.row i.val (fun a => v (w.fiberEnum (some (.row i)) ((w.rowFiberEquiv i).symm a)))
        ⟨⟨i,j⟩,rfl⟩ := by
  change w.row i.val (fun a => v (w.fiberEnum (some (.row i)) ((w.rowFiberEquiv i).symm a)))
    ((sigmaGradeEquiv s i).symm ((finCongr (w.rowRanks i)).symm (finCongr (w.rowRanks i) j)))=_
  rw [Equiv.symm_apply_apply]
  rfl
end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical
variable {R : Type} [CommRing R] {α β : Type} [Fintype α] [Fintype β]
lemma apply_of_reindex (u : MatrixIso R α α) (v : MatrixIso R β β) (e : α ≃ β)
    (h : u.reindex e.symm e.symm=v) (x : α → R) (i : α) :
    u.linearEquiv x i=v.linearEquiv (fun j => x (e.symm j)) (e i) := by
  have hh := congrArg (fun M : MatrixIso R β β =>
    M.linearEquiv (fun j => x (e.symm j)) (e i)) h
  simpa only [linearEquiv_reindex,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
lemma symm_apply_of_reindex (u : MatrixIso R α α) (v : MatrixIso R β β) (e : α ≃ β)
    (h : u.reindex e.symm e.symm=v) (x : α → R) (i : α) :
    u.linearEquiv.symm x i=v.linearEquiv.symm (fun j => x (e.symm j)) (e i) := by
  have hh := congrArg (fun M : MatrixIso R β β =>
    M.linearEquiv.symm (fun j => x (e.symm j)) (e i)) h
  simpa only [linearEquiv_reindex_symm,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
end IntegralCharacterVarieties.MatrixIso
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)
lemma first_parent_inverse (v : Fin r → K)
    (j : Fin ((w.shape.vertexAtoms 0).rank ⟨(w.shape.atomicBand.kind 0).input,none⟩)) :
    ((w.vertexBases 0).basis (w.shape.atomicBand.kind 0).input none).linearEquiv.symm
      (fun j => v (finCongr w.firstParent_rank j)) j=
      w.frame.symm v ((w.shape.vertexAtoms 0).atom ⟨(w.shape.atomicBand.kind 0).input,none⟩ j) := by
  erw [MatrixIso.symm_apply_of_reindex _ _ (finCongr w.firstParent_rank)
    (w.basis_at_color 0 _ none none w.shape.atomicBand.input_parent w.firstParent_rank)]
  simp only [Equiv.apply_symm_apply,colorGauge]
  erw [MatrixIso.linearEquiv_ofLinearEquiv]
  change w.parentGauge.symm v (finCongr w.firstParent_rank j)=_
  rw [w.parentGauge_inverse]
  exact congrArg (w.frame.symm v)
    (w.fiberEnum_atom 0 _ none w.shape.atomicBand.input_parent w.firstParent_rank j)

lemma first_frame_inverse (v : Fin r → K)
    (c : (w.shape.atomicBand.kind 0).table.Child (w.shape.atomicBand.kind 0).input)
    (i : Fin ((w.shape.vertexAtoms 0).rank ⟨(w.shape.atomicBand.kind 0).input,some c⟩)) :
    w.firstFrame.symm v (w.firstColumns ⟨c,i⟩)=
      w.row (w.firstChild c).val
        (fun a => w.frame.symm v a.val)
        ⟨w.firstColumns ⟨c,i⟩,rfl⟩ := by
  change ((w.vertexFrames 0 _).reindex _ _).linearEquiv.symm v _=_
  erw [MatrixIso.linearEquiv_reindex_symm,Equiv.symm_apply_apply]
  change ((w.vertexBases 0).reframe (w.shape.vertexAtoms 0).frame _).linearEquiv.symm _ ⟨c,i⟩=_
  erw [AtomicData.reframe_inverse]
  have hin (j) := w.first_parent_inverse v ((w.shape.vertexAtoms 0).portEquiv _ ⟨c,j⟩)
  have hf : (fun j => ((w.vertexBases 0).basis (w.shape.atomicBand.kind 0).input none).linearEquiv.symm
    (fun j => v (finCongr w.firstParent_rank j)) ((w.shape.vertexAtoms 0).portEquiv _ ⟨c,j⟩))=
    (fun j => w.frame.symm v ((w.shape.vertexAtoms 0).atom ⟨(w.shape.atomicBand.kind 0).input,some c⟩ j)) := by
    funext j
    exact (hin j).trans (congrArg (w.frame.symm v) ((w.shape.vertexAtoms 0).atom_port _ ⟨c,j⟩))
  erw [hf]
  erw [MatrixIso.apply_of_reindex _ _ (finCongr
    ((w.shape.vertexAtoms_rank 0 _).trans (congrArg (freshRank r w.shape.secondaryRank)
      (w.firstChild_color c))))
    (w.basis_at_color 0 _ (some c) (some (.row (w.firstChild c))) (w.firstChild_color c) _)]
  change (MatrixIso.ofLinearEquiv (w.rowGauge (w.firstChild c))).linearEquiv _ _=_
  erw [MatrixIso.linearEquiv_ofLinearEquiv]
  rw [show (finCongr ((w.shape.vertexAtoms_rank 0 _).trans
      (congrArg (freshRank r w.shape.secondaryRank) (w.firstChild_color c))) i)=
    finCongr (w.rowRanks (w.firstChild c)) (finCongr (w.firstChild_rank c) i) from rfl]
  erw [w.rowGauge_apply]
  apply congrArg (fun z => w.row (w.firstChild c).val z ⟨w.firstColumns ⟨c,i⟩,rfl⟩)
  funext a
  apply congrArg (w.frame.symm v)
  have hh := w.fiberEnum_atom 0 ⟨(w.shape.atomicBand.kind 0).input,some c⟩
    (some (.row (w.firstChild c))) (w.firstChild_color c)
    ((w.shape.vertexAtoms_rank 0 _).trans (congrArg (freshRank r w.shape.secondaryRank)
      (w.firstChild_color c)))
    ((finCongr ((w.shape.vertexAtoms_rank 0 _).trans (congrArg (freshRank r w.shape.secondaryRank)
      (w.firstChild_color c)))).symm
        (w.fiberEnum (some (.row (w.firstChild c))) ((w.rowFiberEquiv (w.firstChild c)).symm a)))
  simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] at hh
  exact hh.symm

lemma firstFrame_eq : w.firstFrame=
    (sumGrades (rowGrade w.shape) (fun i : (i : Fin n) × Fin (s i) => i.1.val) w.row).symm.trans w.frame := by
  have he : w.firstFrame.symm=
      ((sumGrades (rowGrade w.shape) (fun i : (i : Fin n) × Fin (s i) => i.1.val) w.row).symm.trans w.frame).symm := by
    ext v j
    obtain ⟨⟨c,i⟩,rfl⟩ := w.firstColumns.surjective j
    exact w.first_frame_inverse v c i
  exact congrArg LinearEquiv.symm he

/-- The first gallery frame preserves the named quotient maps of the original frame. -/
theorem firstFrame_holds_oai : SameFramedFlag (fun i : (i : Fin n) × Fin (s i) => i.1.val)
    w.firstFrame f := by
  rw [w.firstFrame_eq]
  exact namedFrame_holds _ _ w.frame f w.row w.rowPrefix w.rowNamed

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.firstFrame_holds_oai := @OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.firstFrame_holds_oai
