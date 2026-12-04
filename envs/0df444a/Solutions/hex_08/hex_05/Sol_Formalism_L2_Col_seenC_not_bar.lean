-- Prove2me | solution 1 for Formalism.L2.Col.seenC.not_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:39:12.350174+00:00
-- url     : https://prove2.me/submissions/779cb07e-b2d0-4b17-98e6-c02aa32ecb14

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_71.hex_16.Thm_P2M_Formalism_L2_Col_conjP_conjP___e05468ada6ac
import Theorems.hex_89.hex_5e.Thm_Formalism_L2_Col_not_seen_both


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
namespace seenC
theorem _root_.solution (hPr : Pr.Ok) {u : Pr.Word} {w : HeightOneSpectrum (𝓞 X.K)} (h : seenC Pr u w) (τ : X.Tau)
    (P : {P // P ∈ Pr.vT u}) : ¬ SeesPbar w τ P.1 := by
  intro hb
  refine not_seen_both hPr u w τ (h τ) ((conjP_pullW_mem_vT_iff hPr u τ w).1 ?_)
  rw [show pullW τ w = conjPrime₂ P.1 from hb, conjP_conjP'₂]
  exact P.2
end seenC
end Formalism.L2.Col
