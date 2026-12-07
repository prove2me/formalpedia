-- Prove2me | Definitions.hex_d1.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResABound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResABound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:24:19.048274+00:00
-- url     : https://prove2.me/theorems/d1857a96-6b6b-51ef-922d-c5b86d5afae7
-- title:
--   Res ABound
-- statement:
--   Definitions and structural lemmas for Res ABound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResABound.lean

import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResATranslate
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
end GlobalTheory.CompanionTheory.ResMu


