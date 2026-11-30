-- Prove2me | Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:41:56.440838+00:00
-- url     : https://prove2.me/theorems/d0fcd91e-f6ed-4428-96ce-d5fdfd73c887
-- title:
--   Det One Add Of Sq
-- statement:
--   Definitions and structural lemmas for Det One Add Of Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
namespace GlobalTheory.CompanionTheory.LocFlagPf
def vm {K L : Type} [Field K] [Field L] (ι : K →+* L) {n : ℕ} (x : Fin n → K) : Fin n → L := fun i => ι (x i)
section Place
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Place
section Frame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n k : ℕ}
end Frame
end GlobalTheory.CompanionTheory.LocFlagPf


