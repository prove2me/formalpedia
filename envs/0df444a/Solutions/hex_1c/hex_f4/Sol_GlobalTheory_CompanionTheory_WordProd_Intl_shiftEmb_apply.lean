-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WordProd.Intl.shiftEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:11:39.865546+00:00
-- url     : https://prove2.me/submissions/901c4ec0-3c75-4588-8071-78a96d46db1d

import Mathlib
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_ac.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterleavingTwoColourEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordProd GlobalTheory.CompanionTheory.WordProd.Intl
namespace GlobalTheory.CompanionTheory.WordProd.Intl
theorem _root_.solution {m k : ℕ} (σ : Fin m ↪o Fin k) (a : Fin m) :
    shiftEmb σ a = (σ a).succ := rfl
end GlobalTheory.CompanionTheory.WordProd.Intl
