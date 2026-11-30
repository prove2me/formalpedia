-- Prove2me | solution 1 for GlobalTheory.StrictHensOfHens.trans_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:57.458749+00:00
-- url     : https://prove2.me/submissions/a084732d-0f62-43c0-afda-c136902bafea

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeResidueFieldOfFiniteEtale
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulOfSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.StrictHensOfHens
open Polynomial
variable {R : Type} [CommRing R] [HenselianLocalRing R] {Ω : Type} [Field Ω]
  [Algebra (ResidueField R) Ω] [IsSepClosure (ResidueField R) Ω]
namespace GlobalTheory.StrictHensOfHens
theorem _root_.solution (E F : Idx R Ω) (h : E ≤ F) : Function.Injective (trans R Ω E F h) := by
  letI : Algebra (Lift R Ω E) (Lift R Ω F) := (trans R Ω E F h).toRingHom.toAlgebra
  haveI : IsScalarTower R (Lift R Ω E) (Lift R Ω F) :=
    IsScalarTower.of_algebraMap_eq (fun r => ((trans R Ω E F h).commutes r).symm)
  haveI : Algebra.Etale (Lift R Ω E) (Lift R Ω F) := Algebra.Etale.of_restrictScalars R _ _
  haveI : Module.Flat (Lift R Ω E) (Lift R Ω F) := Algebra.Smooth.flat _ _
  haveI : IsLocalHom (algebraMap (Lift R Ω E) (Lift R Ω F)) := isLocalHom_trans E F h
  haveI : Module.FaithfullyFlat (Lift R Ω E) (Lift R Ω F) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  haveI := Module.FaithfullyFlat.faithfulSMul (A := Lift R Ω E) (B := Lift R Ω F)
  exact FaithfulSMul.algebraMap_injective (Lift R Ω E) (Lift R Ω F)
end GlobalTheory.StrictHensOfHens
