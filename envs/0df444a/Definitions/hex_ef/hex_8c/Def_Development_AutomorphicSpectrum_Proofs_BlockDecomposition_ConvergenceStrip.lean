-- Prove2me | Definitions.hex_ef.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceStrip
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceStrip
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:45:27.201455+00:00
-- url     : https://prove2.me/theorems/ef8c86b1-5e02-5e37-9f09-3657bf94ce4f
-- title:
--   Convergence Strip
-- statement:
--   Definitions and structural lemmas for Convergence Strip, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceStrip.lean

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory.CompanionTheory.EGlue
namespace GlobalTheory.CompanionTheory.EGlue.ConvStripProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def nodeRank : {N : ℕ} → Tr E N → Option ℕ
  | _, .leaf _ _ => none
  | _, @Tr.node _ _ _ _ r _ _ _ => some r
end GlobalTheory.CompanionTheory.EGlue.ConvStripProof
end


