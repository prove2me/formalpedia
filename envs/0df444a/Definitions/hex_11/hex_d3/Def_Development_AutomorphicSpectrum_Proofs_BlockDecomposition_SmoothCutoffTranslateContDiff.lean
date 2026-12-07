-- Prove2me | Definitions.hex_11.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCutoffTranslateContDiff
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCutoffTranslateContDiff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:03:26.828843+00:00
-- url     : https://prove2.me/theorems/11d36c1c-f51f-5735-9235-b9df1a1885cf
-- title:
--   Smooth Cutoff Translate Cont Diff
-- statement:
--   Definitions and structural lemmas for Smooth Cutoff Translate Cont Diff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothCutoffTranslateContDiff.lean

import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
namespace GlobalTheory.CompanionTheory.CutOff
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
def tauM (x : Fin k → Cinf E) : LieI (InfinitePlace E) k := Matrix.of.symm (rowM (rowI x))
end GlobalTheory.CompanionTheory.CutOff
end


