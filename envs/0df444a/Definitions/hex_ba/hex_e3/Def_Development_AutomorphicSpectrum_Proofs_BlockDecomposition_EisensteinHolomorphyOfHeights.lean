-- Prove2me | Definitions.hex_ba.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHolomorphyOfHeights
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHolomorphyOfHeights
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T06:50:53.781493+00:00
-- url     : https://prove2.me/theorems/bae3cd55-5d74-5591-8336-4a3a2550efb1
-- title:
--   Eisenstein Holomorphy Of Heights
-- statement:
--   Definitions and structural lemmas for Eisenstein Holomorphy Of Heights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinHolomorphyOfHeights.lean

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_04.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinConvergent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal Matrix NNReal
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.AdelicU GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn
open PositivityTheory.Rg.Rsw
noncomputable section
namespace GlobalTheory.CompanionTheory.EisHolFam
open GlobalTheory.StdUnn.HeightExists GlobalTheory.StdUnn.PolesModel
end GlobalTheory.CompanionTheory.EisHolFam
end


