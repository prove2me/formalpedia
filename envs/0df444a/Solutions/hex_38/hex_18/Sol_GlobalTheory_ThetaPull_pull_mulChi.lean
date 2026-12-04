-- Prove2me | solution 1 for GlobalTheory.ThetaPull.pull_mulChi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:23:39.681408+00:00
-- url     : https://prove2.me/submissions/1ee9ff21-e615-4377-81a6-9bf97d85eecd

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_0c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GlRelNegTAndQdet
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_b8.hex_d7.Thm_GlobalTheory_CuspRep_det_thetaGL
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff
open GlobalTheory GlobalTheory.ThetaPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace GlobalTheory.ThetaPull
theorem _root_.solution (χ : HChar E) (φ : Sm E a) : pull E a (mulChi a χ φ) = mulChi a (thetaChar χ) (pull E a φ) :=
  Subtype.ext <| funext fun g => congrArg (fun u : ℂˣ => φ.1 (thetaA E a g) * u)
    ((congrArg χ.1 (det_thetaGL _ g)).trans (map_inv χ.1 _))
end GlobalTheory.ThetaPull
