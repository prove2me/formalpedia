-- Prove2me | solution 1 for GlobalTheory.FinTranslate.pureTensorL_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:05:07.977935+00:00
-- url     : https://prove2.me/submissions/823ed84a-b2c8-4203-969d-bfa5926209c0

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinTranslate
open GlobalTheory.DualPairCheck
variable {D : D7}
variable (S T : HSp D)
variable {S T}
variable (S T)
variable (ψ : AddChar (AF D.host.F) ℂ)
variable {S T ψ}
namespace GlobalTheory.FinTranslate
theorem _root_.solution {ι X : Type} (A : ι → (X → ℂ) → (X → ℂ)) (H : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (h : ∀ i g, A i (H g) = H (A i g)) (f : X → ℂ) (P : MvPolynomial ι ℂ) :
    pureTensorL A (H f) P = H (pureTensorL A f P) := by
  have : pureTensorL A (H f) = H ∘ₗ pureTensorL A f := by
    refine (MvPolynomial.basisMonomials ι ℂ).ext fun k => ?_
    rw [LinearMap.comp_apply, pureTensorL, pureTensorL, Module.Basis.constr_basis, Module.Basis.constr_basis]
    unfold opPow
    induction (Multiset.toList (Finsupp.toMultiset k)) with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons, List.foldr_cons, ih, h]
  rw [this, LinearMap.comp_apply]
end GlobalTheory.FinTranslate
