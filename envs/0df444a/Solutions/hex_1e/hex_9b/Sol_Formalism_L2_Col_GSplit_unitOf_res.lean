-- Prove2me | solution 1 for Formalism.L2.Col.GSplit.unitOf_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:49:01.857672+00:00
-- url     : https://prove2.me/submissions/d346a16b-5fff-4fbb-a7b2-3290576f445f

import Definitions.hex_d5.hex_75.Def_Formalism_LocalToGlobal_Columns_TiedGlCore
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_e8.hex_3f.Def_Formalism_LocalToGlobal_Columns_TiedGlPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
open Formalism.L2.Forms (kv redM)
variable {X : Fields} {Pr : Primes X} (hc : Formalism.BasicNotions.CMData X.F X.E) (hPr : Pr.Ok)
variable {hc}
namespace Formalism.L2.Col
namespace GSplit
theorem _root_.solution (S : GSplit (Pr := Pr) hc) (i : Fin 2) (v : HeightOneSpectrum (𝓞 X.F)) (h : (Pr.g i : 𝓞 X.F) ∈ v.asIdeal)
    (ϖ : 𝓞 X.E) (hϖ : (Pr.g i : 𝓞 X.E) ∣ ϖ - 1) :
    IsLocalRing.residue (v.adicCompletionIntegers X.F) (S.unitOf hPr i v h ϖ hϖ) = 1 := by
  rw [← S.res_one hPr i v h ϖ hϖ, gloRho_oToS]
  rfl
end GSplit
end Formalism.L2.Col
