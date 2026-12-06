-- Prove2me | Definitions.hex_b0.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussF
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussF
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:46:01.925592+00:00
-- url     : https://prove2.me/theorems/b0e34faf-88cb-5fa8-be26-f39c961a3319
-- title:
--   Gauss F
-- statement:
--   Definitions and structural lemmas for Gauss F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussF.lean

import Definitions.hex_da.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
namespace PositivityTheory.Rg.Sw.Glob
open GaussH
variable {n : ℕ}
end PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob.GaussH
variable {n : ℕ}
def mkGR (M : M2 n) (hM : M.det ≠ 0) (hG : InG M) : GR n := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hM, hG⟩
end PositivityTheory.Rg.Sw.Glob.GaussH


