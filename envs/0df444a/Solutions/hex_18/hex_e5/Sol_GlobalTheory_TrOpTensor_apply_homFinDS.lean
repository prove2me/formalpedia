-- Prove2me | solution 1 for GlobalTheory.TrOpTensor.apply_homFinDS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:16:41.766208+00:00
-- url     : https://prove2.me/submissions/1026cb97-cc9a-4aad-b969-166dabebfae7

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_9e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePartActDiscreteSeriesHomFactorwiseStatement
import Definitions.hex_6e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleRepHasTraceFiniteAdelicPureTensorFunct
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarEqRestrictedProductMeasureUnitaryFiniteAdeliStatement
import Definitions.hex_23.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFiniteIndicatorSmulArchFunctionStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralContinuousMultilinearMapPiMeasureStatement
import Definitions.hex_e4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIndicatorProjFinSmul
import Theorems.hex_d5.hex_78.Thm_GlobalTheory_AutMult_mem_homTensorPi
import Theorems.hex_aa.hex_df.Thm_GlobalTheory_AutMult_toInf_mul_toFin
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_11.hex_bc.Thm_GlobalTheory_T_infinitePart_act_discreteSeriesHom_factorwise


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S
noncomputable section
open GlobalTheory GlobalTheory.TrOpTensor
open scoped Classical
namespace GlobalTheory.TrOpTensor
theorem _root_.solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {W : Type} [AddCommGroup W]
    [Module ℂ W] {σ : Representation ℂ (GfC V) W} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : GA D V →* (H →L[ℂ] H)} {T : W →ₗ[ℂ] ContinuousMultilinearMap ℂ M.H H}
    (hT : T ∈ homFinDS σ M π ⊤) (g : GA D V) (w : W) (y : ∀ τ, M.H τ) :
    π g (T w y) = T (σ (toFin V g) w) fun τ => dsRep M τ (projArch D.sp.cm.sig V.gram (placeOf D τ) g) (y τ) := by
  have h := mem_homTensorPi.1 hT
  have e := GlobalTheory.T.infinitePart_act_discreteSeriesHom_factorwise D V S M H π ⊤ (T (σ (toFin V g) w)) (hT.1 _) g y
  calc π g (T w y) = π (toInf V g : GA D V) (π (toFin V g : GA D V) (T w y)) := by
        conv_lhs => rw [← toInf_mul_toFin g]
        rw [map_mul]; rfl
    _ = π (toInf V g : GA D V) (T (σ (toFin V g) w) y) := by rw [h.2.1]; rfl
    _ = _ := e
end GlobalTheory.TrOpTensor
