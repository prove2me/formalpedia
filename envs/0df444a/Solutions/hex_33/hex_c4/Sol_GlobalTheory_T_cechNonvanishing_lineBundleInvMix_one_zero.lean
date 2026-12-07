-- Prove2me | solution 1 for GlobalTheory.T.cechNonvanishing_lineBundleInvMix_one_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:36:51.26954+00:00
-- url     : https://prove2.me/submissions/bcd3c56c-043b-43bc-9312-0f45b417b0ca

import Mathlib
import Definitions.hex_2f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNonvanishingLineBundleInvMixOneZero
import Definitions.hex_8b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Tri
import Definitions.hex_f5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNonvanishingLineBundleInvMixOneZeroStatement
import Theorems.hex_f9.hex_cc.Thm_GlobalTheory_AmpleGen_nv_mix_one_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleGen
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A] (L : LB A.left), L.IsLB → ∀ j : ℕ, NV A L j → NV A (mix A L 1 0) j := by
  first | exact @GlobalTheory.AmpleGen.nv_mix_one_zero | exact GlobalTheory.AmpleGen.nv_mix_one_zero | (intros; apply GlobalTheory.AmpleGen.nv_mix_one_zero <;> assumption)
end _root_.GlobalTheory.T
