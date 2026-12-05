-- Prove2me | solution 1 for GlobalTheory.DerivFaithful.mul_mem_filt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:13:19.926348+00:00
-- url     : https://prove2.me/submissions/2b39fef1-0c08-40dd-b56a-43416ced1646

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory
open GlobalTheory.DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]
theorem solution (e : ι → U) {i j : ℕ} {x y : U} (hx : x ∈ filt e i) (hy : y ∈ filt e j) :
    x * y ∈ filt e (i + j) := by
  have hm : x * y ∈ filt e i * filt e j := Submodule.mul_mem_mul hx hy
  unfold GlobalTheory.DerivFaithful.filt at hm ⊢
  rw [Submodule.span_mul_span] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨a, ⟨l, hl, rfl⟩, b, ⟨l', hl', rfl⟩, rfl⟩
  refine ⟨l ++ l', by simp only [List.length_append]; omega, ?_⟩
  simp [GlobalTheory.DerivFaithful.wordProd]
