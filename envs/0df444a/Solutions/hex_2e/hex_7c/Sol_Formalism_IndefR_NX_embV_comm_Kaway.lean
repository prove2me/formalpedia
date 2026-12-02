-- Prove2me | solution 1 for Formalism.IndefR.NX.embV_comm_Kaway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T14:04:26.140003+00:00
-- url     : https://prove2.me/submissions/f9ee977d-a252-4ef1-a239-5fb5fd9fd1be

import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
import Theorems.hex_2e.hex_4e.Thm_Formalism_IndefR_NX_compVH_apply
import Theorems.hex_1f.hex_86.Thm_Formalism_IndefR_NX_embV_comm_away

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.NX
theorem _root_.solution (V : HSp D) {v : HeightOneSpectrum (𝓞 D.host.F)} (s : SplitD D v) (K : Subgroup (GA D V)) :
    ∀ c ∈ Kaway V K v, ∀ y, c * embV V s y = embV V s y * c :=
  fun c hc y => embV_comm_away V s c (by rw [← compVH_apply]; exact hc.2) y
end Formalism.IndefR.NX
