-- Prove2me | solution 2 for GlobalTheory.PMon.Ram.senFinite_of_noTower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:19:26.578487+00:00
-- url     : https://prove2.me/submissions/cc9a8164-a6ca-498d-b06a-c4492fdd7801

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCongruenceFiltrationGaloisRepStatement
import Definitions.hex_3a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteImageOfTrivialOnOpenStatement
import Definitions.hex_af.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongrFiltrationDetectingCharactersCoboundaryStatement
import Definitions.hex_06.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenFiniteOfNoTower
import Theorems.hex_c9.hex_a6.Thm_GlobalTheory_T_exists_congruenceFiltration_galoisRep
import Theorems.hex_0e.hex_f1.Thm_GlobalTheory_T_exists_detecting_characters_congr_filtration
import Theorems.hex_63.hex_03.Thm_GlobalTheory_T_finite_image_of_trivial_on_inf_isOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram
namespace GlobalTheory.PMon.Ram
theorem _root_.solution (hNT : NoTower) : SenFinite := by
  intro l _ n _ _ K ρ hc M hM
  obtain ⟨N, hN, hanti, hopen, hpow, hroot, hker⟩ := GlobalTheory.T.exists_congruenceFiltration_galoisRep l n K ρ hc
  have hdet := GlobalTheory.T.exists_detecting_characters_congr_filtration l n K ρ M hM N hN
  obtain ⟨k, hk⟩ := hNT l K N hanti hopen hpow hroot hdet
  refine GlobalTheory.T.finite_image_of_trivial_on_inf_isOpen l K (GL n ℚ_[l]) ρ (IK K) (N k) (hopen k) ?_
  intro g hgI hgN
  exact hker g (fun j => hk j ⟨hgI, hgN⟩)
end GlobalTheory.PMon.Ram
