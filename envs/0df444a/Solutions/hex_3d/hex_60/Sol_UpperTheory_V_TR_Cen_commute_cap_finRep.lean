-- Prove2me | solution 1 for UpperTheory.V.TR.Cen.commute_cap_finRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:00:31.490484+00:00
-- url     : https://prove2.me/submissions/fe029343-e4d9-4be5-a97b-46cf1cd284ac

import Mathlib
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Theorems.hex_ca.hex_83.Thm_UpperTheory_V_TR_Cen_commute_cap_of_commute_Eop
import Theorems.hex_30.hex_79.Thm_GlobalTheory_CuspRep_lie_rt_fin
import Theorems.hex_ca.hex_9a.Thm_UpperTheory_V_TR_lie_rt_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host
open GlobalTheory.CuspRep (Af GA finGL)
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.Cen
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
namespace UpperTheory.V.TR.Cen
theorem _root_.solution (τ : InfinitePlace E) (u : ℂ) (k : GL (Fin a) (Af E)) : Commute (cap τ u) (finRep E a k) :=
  commute_cap_of_commute_Eop τ u _ fun _ _ => lie_rt_fin _ k
end UpperTheory.V.TR.Cen
