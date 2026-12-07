-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEigen.loc_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:35:52.834222+00:00
-- url     : https://prove2.me/submissions/a6001216-4d94-4971-be8a-0189914c7a21

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_f0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftFourierCoefficients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEigen
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSEigen
theorem _root_.solution (hinj : ∀ g g' : G2, (∀ v, finAt v g = finAt v g') → (∀ w, infAt w g = infAt w g') → g = g')
    {v : Pl} {x : GL (Fin 2) (Qv v)} {h h' : G2} (hx : IsLoc2 v x h) (hx' : IsLoc2 v x h') : h = h' :=
  hinj h h' (fun v' => by
    by_cases e : v' = v
    · subst e; rw [hx.1, hx'.1]
    · rw [hx.2.1 v' e, hx'.2.1 v' e]) fun w => by rw [hx.2.2 w, hx'.2.2 w]
end GlobalTheory.CompanionTheory.RSEigen
