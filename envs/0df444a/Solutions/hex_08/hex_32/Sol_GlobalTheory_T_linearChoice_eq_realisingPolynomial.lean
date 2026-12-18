-- Prove2me | solution 1 for GlobalTheory.T.linearChoice_eq_realisingPolynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:08.912702+00:00
-- url     : https://prove2.me/submissions/b4d18211-45a5-41e5-9a47-89a48a4de979

import Mathlib
import Definitions.hex_c3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearChoiceEqRealisingPolynomial
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_40.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearChoiceEqRealisingPolynomialStatement
import Theorems.hex_bc.hex_b7.Thm_GlobalTheory_TwV_DelA_phiC_eq_of_realises


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (i : ℕ) {n : ℕ} (h : (X.Pj i).m + 1 = n) (a : D.what₂.Tau → ℤ) (Q : MvPolynomial (GL3Theta.FrV D n) ℂ) (R : XR (X.Pj i) ℂ), Realises X D pos i h a Q R → phiC X D pos i h a Q = R := by
  first | exact @GlobalTheory.TwV.DelA.phiC_eq_of_realises | exact GlobalTheory.TwV.DelA.phiC_eq_of_realises | (intros; apply GlobalTheory.TwV.DelA.phiC_eq_of_realises <;> assumption)
end _root_.GlobalTheory.T
