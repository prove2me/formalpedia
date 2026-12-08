-- Prove2me | Definitions.hex_ba.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenOfRightInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenOfRightInvariant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T01:45:24.027557+00:00
-- url     : https://prove2.me/theorems/ba06c7f3-9d4d-51db-a940-33ad159bc031
-- title:
--   Eigen Of Right Invariant
-- statement:
--   Definitions and structural lemmas for Eigen Of Right Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EigenOfRightInvariant.lean

import Mathlib
import Definitions.hex_d4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionEigenfunctionMaximalCompact
import Definitions.hex_b0.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetUpperTriangularBlock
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.Jp.B3
variable {D : D7} {n : ℕ} {v : Pl D}
end GlobalTheory.CompanionTheory.Jp.B3
end


