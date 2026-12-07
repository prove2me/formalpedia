-- Prove2me | Definitions.hex_46.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulNBlockInr
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulNBlockInr
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:56:17.586391+00:00
-- url     : https://prove2.me/theorems/463f2050-c1b2-5193-809c-ca87255d4974
-- title:
--   Mul NBlock Inr
-- statement:
--   Definitions and structural lemmas for Mul NBlock Inr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulNBlockInr.lean

import Mathlib
import Definitions.hex_9f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L GlobalTheory.CompanionTheory.MuC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
noncomputable section
namespace GlobalTheory.CompanionTheory.MuC
variable {D : D7} {p : ℕ}
end GlobalTheory.CompanionTheory.MuC
end


