-- Prove2me | Definitions.hex_ee.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationHeightIndependence
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationHeightIndependence
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:52:27.881049+00:00
-- url     : https://prove2.me/theorems/ee7a48ea-a9d4-5a43-819b-1780a5a8277e
-- title:
--   Realisation Height Independence
-- statement:
--   Definitions and structural lemmas for Realisation Height Independence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RealisationHeightIndependence.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_35.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionVerticalPerturbationBoundStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_d7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormIntegralVerticalInvarianceStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Theorems.hex_7c.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Inter_IsPullHerm_tensor_388239f11d06

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {D : ℕ} {σ : Type}
def wordPot (S : AnSys D σ) (thH : LocPot S.X) (v : Option σ) : LocPot S.X :=
  v.elim thH fun a => S.th a + thH
def wordU (S : AnSys D σ) (t : ℝ) (v : Option σ) : S.X → ℝ :=
  v.elim (fun _ => 0) fun a => S.phT a t
def wordNum (S : AnSys D σ) (thH : LocPot S.X) (v : Fin D → Option σ) : ℝ :=
  mInt S.A (fun j => wordPot S thH (v j)) fun _ => 1
def wordBound [Fintype σ] (S : AnSys D σ) (thH : LocPot S.X) : ℝ :=
  ∑ v : Fin D → Option σ, |wordNum S thH v|
def wLine {S : AnSys D σ} {P : Ideal (MRing ι)} (Re : Realis S P) (H : HermLine ι) (t : ℝ) (v : Option σ) :
    HermLine ι :=
  v.elim H fun a => (Re.line a t).tensor H
end GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
namespace GlobalTheory.CompanionTheory.Ar.PB
open CoeffWord
end GlobalTheory.CompanionTheory.Ar.PB


