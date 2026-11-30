-- Prove2me | solution 1 for O3.anchorPrefixMethod_runFuel_accepted_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:51.870322+00:00
-- url     : https://prove2.me/submissions/2d8b7c38-fad7-47fa-845b-b65edcb071f3

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (oracle : PairOracle d)
    (input : MethodInput d) (f0 : ℝ) (g0 : Vec d) (G : ℝ)
    (fuel epoch : ℕ) (history : OracleTrace d) :
    (anchorPrefixMethod d).runFuel oracle (fuel + 1)
        (.accepted input f0 g0 G epoch) history =
      some
        { returned := anchorProbePoint (anchorPrefixConfig input f0 g0 G).q
            (anchorPrefixConfig input f0 g0 G).x₀
            (anchorPrefixConfig input f0 g0 G).g₀
            (anchorPrefixConfig input f0 g0 G).G
            (anchorPrefixConfig input f0 g0 G).M₀ epoch
          queries := history } := by
  rfl
end O3
