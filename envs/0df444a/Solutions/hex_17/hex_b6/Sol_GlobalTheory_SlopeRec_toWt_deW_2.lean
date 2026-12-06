-- Prove2me | solution 2 for GlobalTheory.SlopeRec.toWt_deW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:28:12.069291+00:00
-- url     : https://prove2.me/submissions/9261ee3d-827c-4a11-80cc-b3a127a22707

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_5a.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DescentConstants
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_07.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AMiEqAMinusQ
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaExponentIdentities
import Theorems.hex_56.hex_bf.Thm_GlobalTheory_SlopeRec_psiOf_bijective
import Theorems.hex_ce.hex_78.Thm_GlobalTheory_SlopeRec_toWt_psiOf
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_SlopeRec_sig_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.CompHt
open Formalism.L2.Pj hiding kap
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E}
variable {Dw : Datum H}
variable {T : Par D} {j : ℕ}
namespace GlobalTheory.SlopeRec
theorem _root_.solution (h : T.Pins) (hj : InR D j) : toWt (T.Dw j) (fun _ => deW D j) = hodgeWt (T.Dw j) := by
  funext τ i
  obtain ⟨t, rfl⟩ := (psiOf_bijective h).2 τ
  rw [toWt_psiOf, hodgeWt, barWt, deW, ← (sig_eq h hj).1]
end GlobalTheory.SlopeRec
