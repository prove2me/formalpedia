-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.class_form_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:21:37.265758+00:00
-- url     : https://prove2.me/submissions/4da8fc40-8529-4bd7-8efb-c1969f11d676

import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_7a.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesForms
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (i : ℕ) (c : ℂ) (x y : Formalism.MainNotions.product_first_zeroth_parts.Fn D u i) :
    (D.fm u).ipC i (c • x) y = starRingEnd ℂ c * (D.fm u).ipC i x y := by
  unfold Formalism.BasicNotions.MemberForms.ipC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Pi.smul_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  ring
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
