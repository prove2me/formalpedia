-- Prove2me | Definitions.hex_d3.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingularHermitianCongruentBlockNormalForm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingularHermitianCongruentBlockNormalForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:23:37.092835+00:00
-- url     : https://prove2.me/theorems/d382d119-e3da-595e-82cd-4ec27b55fcf3
-- title:
--   Singular Hermitian Congruent Block Normal Form
-- statement:
--   Definitions and structural lemmas for Singular Hermitian Congruent Block Normal Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingularHermitianCongruentBlockNormalForm.lean

import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.Deg.NF
end GlobalTheory.CompanionTheory.WeilSiegel.Deg.NF
namespace GlobalTheory.CompanionTheory.WeilSiegel.Deg
end GlobalTheory.CompanionTheory.WeilSiegel.Deg


