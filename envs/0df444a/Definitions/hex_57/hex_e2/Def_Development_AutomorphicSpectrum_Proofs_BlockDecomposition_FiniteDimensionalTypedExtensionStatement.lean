-- Prove2me | Definitions.hex_57.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedExtensionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedExtensionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:38:51.430228+00:00
-- url     : https://prove2.me/theorems/57e2dac7-3842-56e8-8993-2e677912f9b3
-- title:
--   Finite Dimensional Typed Extension Statement
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Typed Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalTypedExtensionStatement.lean

import Mathlib
import Definitions.hex_86.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedExtension
import Definitions.hex_94.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacterStatement
import Definitions.hex_ca.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwistAbsoluteCharacterStatement
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff


