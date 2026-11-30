-- Prove2me | solution 1 for LateralTheory.Q.SChainPf.SChain_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:44:14.827521+00:00
-- url     : https://prove2.me/submissions/bfd443bf-eef6-4f4a-82fb-51a2a9ec0473

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Theorems.hex_1e.hex_c0.Thm_LateralTheory_Q_SChainPf_bd_bd
import Theorems.hex_f0.hex_5e.Thm_LateralTheory_Q_SChainPf_bd_cm
import Theorems.hex_9c.hex_fa.Thm_LateralTheory_Q_SChainPf_cm_comp
import Theorems.hex_ef.hex_ce.Thm_LateralTheory_Q_SChainPf_cm_prism
import Theorems.hex_95.hex_a1.Thm_LateralTheory_Q_SChainPf_triv_bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SChainPf
variable {A : Type} [CommRing A]
namespace LateralTheory.Q.SChainPf
theorem _root_.solution : UpperTheory.V.ZK.SChain :=
  fun _ _ => ⟨fun _ _ m z => bd_bd m z, fun _ _ _ _ f m z => bd_cm f m z,
    fun _ _ _ _ _ _ f g m z => cm_comp f g m z, fun _ _ _ _ f k m z => cm_prism f k m z,
    fun _ _ _ m z hz => triv_bd m z hz⟩
end LateralTheory.Q.SChainPf
