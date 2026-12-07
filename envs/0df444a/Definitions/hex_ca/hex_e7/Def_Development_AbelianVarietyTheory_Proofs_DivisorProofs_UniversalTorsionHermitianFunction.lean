-- Prove2me | Definitions.hex_ca.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTorsionHermitianFunction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTorsionHermitianFunction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T19:26:49.8177+00:00
-- url     : https://prove2.me/theorems/cae753b9-6c78-5abc-a53a-0b3d5bab6909
-- title:
--   Universal Torsion Hermitian Function
-- statement:
--   Definitions and structural lemmas for Universal Torsion Hermitian Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalTorsionHermitianFunction.lean

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_17.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlat
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory.TorsionForm (IsDatum IsTorsionForm Ext)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (riem transl translPullFactor IsFactor thetaExp IsLat IsPeriodMap)
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnivTorsion
def thJ (g : ℕ) : Fl g → Pt (symMat g) g → ℂ :=
  fun l P => Complex.exp (2 * Real.pi * Complex.I * thetaExp (tauU P.1) l P.2)
def thH (g : ℕ) : Pt (symMat g) g → ℝ := fun P => Real.exp (-2 * Real.pi *
  ((fun i => (P.2 i).im) ⬝ᵥ ((((tauU P.1).map Complex.im)⁻¹) *ᵥ fun i => (P.2 i).im)))
end GlobalTheory.UnivTorsion
namespace GlobalTheory.UnivTorsion
end GlobalTheory.UnivTorsion


