-- Prove2me | Definitions.hex_56.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorAdelicLatticeCompact
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorAdelicLatticeCompact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:02:11.55995+00:00
-- url     : https://prove2.me/theorems/56e7223d-e3cc-56c3-9a66-e8f686730c4b
-- title:
--   Annihilator Adelic Lattice Compact
-- statement:
--   Definitions and structural lemmas for Annihilator Adelic Lattice Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnnihilatorAdelicLatticeCompact.lean

import Mathlib
import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker GlobalTheory.CompanionTheory.CutOff
open scoped ContDiff
noncomputable section
namespace GlobalTheory.CompanionTheory.AnnLattice
variable {E : Type} [Field E] [NumberField E]
variable {ψ : AddChar (Ad E) ℂ}
end GlobalTheory.CompanionTheory.AnnLattice
end


