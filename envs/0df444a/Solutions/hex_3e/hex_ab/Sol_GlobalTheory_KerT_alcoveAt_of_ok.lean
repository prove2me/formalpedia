-- Prove2me | solution 1 for GlobalTheory.KerT.alcoveAt_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:17:34.841909+00:00
-- url     : https://prove2.me/submissions/e7d796b2-f715-41e2-823d-7ba6c1dc8da2

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_ed.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubAddLeSpread
import Theorems.hex_17.hex_e1.Thm_GlobalTheory_KerT_sub_add_le_spread
import Theorems.hex_8c.hex_54.Thm_Formalism_L2_Col_Sizes_two_spread_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
open GlobalTheory GlobalTheory.KerT
namespace GlobalTheory.KerT
theorem _root_.solution : ∀ (Z : Dat), Z.Ok → ∀ (u : Z.Pr.Word) (j : ℕ), j ≤ Z.R.m → AlcoveAt Z.W u j := by
  intro Z hZ u j hj τ a b
  have h1 := hZ.sizes.two_spread_lt u j hj τ
  have h2 := sub_add_le_spread (Z.W.lamTrue u j τ) a b
  linarith
end GlobalTheory.KerT
