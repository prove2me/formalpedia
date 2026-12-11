-- Prove2me | Definitions.hex_c4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdSpanInf
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdSpanInf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T05:42:46.306109+00:00
-- url     : https://prove2.me/theorems/c4980feb-188c-5571-a02e-eac3f1e4fc5b
-- title:
--   Mem Prod Span Inf
-- statement:
--   Definitions and structural lemmas for Mem Prod Span Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemProdSpanInf.lean

import Mathlib
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.LimV.Slices
variable {A B : Type}
end GlobalTheory.CompanionTheory.LimV.Slices
end


