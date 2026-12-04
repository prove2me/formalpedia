-- Prove2me | solution 1 for GlobalTheory.VacuumFockLaws.fockScale_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:43:42.252651+00:00
-- url     : https://prove2.me/submissions/fae34904-ca8b-4117-9a81-e53569396263

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VacuumFockVectors
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Theorems.hex_ae.hex_26.Thm_GlobalTheory_VacuumFockLaws_fockScale_sq
import Theorems.hex_61.hex_bf.Thm_Formalism_L2_Theta_xi_zero_im_pos
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix Complex
open GlobalTheory.Chain GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open GlobalTheory.Ker (ipO)
open scoped Classical ComplexConjugate
open GlobalTheory GlobalTheory.VacuumFockLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar}
namespace GlobalTheory.VacuumFockLaws
theorem _root_.solution (τ : D.what₂.Tau) : (fockScale D τ : ℂ) ≠ 0 := by
  intro h
  have h2 := fockScale_sq (D := D) τ
  rw [h, zero_mul] at h2
  have him : 0 < (tauE D τ D.host.xi0).im := Formalism.L2.Theta.xi_zero_im_pos D τ
  have hp : (0 : ℝ) < 8 * Real.pi * (tauE D τ D.host.xi0).im := by positivity
  have h3 : (8 * Real.pi * (tauE D τ D.host.xi0).im : ℝ) = 0 := by exact_mod_cast h2.symm
  exact hp.ne' h3
end GlobalTheory.VacuumFockLaws
