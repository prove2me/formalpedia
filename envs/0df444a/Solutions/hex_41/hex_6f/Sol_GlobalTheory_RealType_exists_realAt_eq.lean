-- Prove2me | solution 1 for GlobalTheory.RealType.exists_realAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:38:07.970487+00:00
-- url     : https://prove2.me/submissions/d28d8c86-c801-4106-89c8-57b096e230dc

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Theorems.hex_be.hex_3b.Thm_GlobalTheory_RealType_exists_realFr_eq
import Theorems.hex_2b.hex_66.Thm_GlobalTheory_RealType_frC_on

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.CoefModel (realGL)
open GlobalTheory.AutMult (toFin toInf)
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.RealType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
variable {L : LevCh D T} {sc : Consts} {G : GridData L sc} {U : Set T} (θ : InfFam D) (N : Std G U) (X : Node)
variable {X}
variable (Λ : Module.Dual ℂ (VV ℂ (wt G X))) (V : FinPt G X → VV ℂ (wt G X))
variable {θ} (hθ : IsInfFam θ)
include hθ
namespace GlobalTheory.RealType
theorem _root_.solution (hX : DefNode D.R.m X) (u : D.what₂.Tau → GL (Fin (G.V X).rank) ℂ)
    (hu : ∀ τ, (u τ).1 ∈ Matrix.unitaryGroup (Fin (G.V X).rank) ℂ) : ∃ k : GinfC (G.V X), realAt θ N X k = u :=
  exists_realFr_eq (B := embGL (tauE D) (N.fr X)) hθ (frC_on N hX) u hu
end GlobalTheory.RealType
