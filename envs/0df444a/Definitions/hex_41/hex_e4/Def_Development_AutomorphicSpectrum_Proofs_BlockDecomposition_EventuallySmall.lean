-- Prove2me | Definitions.hex_41.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallySmall
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallySmall
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:46:58.854604+00:00
-- url     : https://prove2.me/theorems/41e408b0-da92-520d-bd25-ac3a6026f3b6
-- title:
--   Eventually Small
-- statement:
--   Definitions and structural lemmas for Eventually Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallySmall.lean

import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.ResMu
open Set GlobalTheory.Eis
variable {D : D7} {p : ℕ}
def res (H : G D p → ℝ≥0) (f : G D p → ℂ) (σ : ℝ) (h : G D p) : ℂ :=
  ((σ - p / 2 : ℝ) : ℂ) * eisS (fam H f ((p : ℂ) / 2) (σ : ℂ)) h
def ufil (p : ℕ) : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] ((p : ℝ) / 2))
def resA (H : G D p → ℝ≥0) (f : G D p → ℂ) (h : G D p) : ℂ :=
  limUnder ((ufil p : Ultrafilter ℝ) : Filter ℝ) fun σ => res H f σ h
end GlobalTheory.CompanionTheory.ResMu


