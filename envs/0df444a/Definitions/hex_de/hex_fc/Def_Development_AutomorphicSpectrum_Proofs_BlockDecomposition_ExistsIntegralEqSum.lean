-- Prove2me | Definitions.hex_de.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntegralEqSum
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntegralEqSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:59.439923+00:00
-- url     : https://prove2.me/theorems/defc6c21-9a00-558c-9744-6d784c8da50e
-- title:
--   Exists Integral Eq Sum
-- statement:
--   Definitions and structural lemmas for Exists Integral Eq Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIntegralEqSum.lean

import Mathlib
import Definitions.hex_66.hex_c9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ThetaFixedGlobalOfTraceInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
namespace GlobalTheory.CompanionTheory.HeckeStabY
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def transOp (S : Finset (GL (Fin n) (Af E))) (c : GL (Fin n) (Af E) → ℂ) : Module.End ℂ (Sm E n) :=
  ∑ s ∈ S, c s • finRep E n s
end GlobalTheory.CompanionTheory.HeckeStabY
end


