-- Prove2me | Definitions.hex_11.hex_6b.Def_VSubmissionOAICombinatoricsProgressionColoringDigitProductBounds
-- name    : VSubmissionOAICombinatoricsProgressionColoringDigitProductBounds
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T07:50:07.297117+00:00
-- url     : https://prove2.me/theorems/116baf21-0465-5c70-9f11-43ff72cb0c8b
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.DigitProductBounds
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.DigitProductBounds` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_c9.hex_cd.Def_VSubmissionOAICombinatoricsProgressionColoringDigitProduct
import Definitions.hex_47.hex_75.Def_VSubmissionOAICombinatoricsProgressionColoringUpperBound

namespace OAI

namespace QuantitativeVanDerWaerden

/-- The product of any number of copies of one cyclic Boolean coloring. -/
theorem cyclic_binary_product_lower {N k m : ℕ} {C : ZMod N → Bool}
    (hN : 2 ≤ N) (hk : 2 ≤ k) (hC : CyclicAvoids C k) :
    N ^ m < W (2 ^ m) k := by
  exact binary_digit_product_lt_W hN hk hC
    (finite_ramsey (pow_pos (by decide : 0 < (2 : ℕ)) m) (by omega))

theorem cyclic_binary_color_lower {N k r : ℕ} {C : ZMod N → Bool}
    (hN : 2 ≤ N) (hk : 2 ≤ k) (hr : 2 ≤ r) (hC : CyclicAvoids C k) :
    N ^ Nat.log 2 r < W r k := by
  exact binary_digit_product_log_lt_W hN hk hr hC
    (finite_ramsey (by omega) (by omega))

end QuantitativeVanDerWaerden

end OAI


