-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_of_forall_fracSub_09382e76e5ce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:04:44.141141+00:00
-- url     : https://prove2.me/submissions/dc06a6f1-f0c4-45d8-9b75-2887755f3992

import Mathlib
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_b3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowMulInvMemLatOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
theorem _root_.solution (A : Subalgebra S Ω) (a : Ω)
    (h : ∀ (P : Ideal A) [P.IsPrime], a ∈ fracSub A P) : a ∈ A := by
  by_contra ha
  have hJ : mulMemIdeal A a ≠ ⊤ := by
    intro hJ
    apply ha
    have h1 : (1 : A) ∈ mulMemIdeal A a := hJ ▸ Submodule.mem_top
    change ((1 : A) : Ω) * a ∈ A at h1
    rwa [OneMemClass.coe_one, one_mul] at h1
  obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ hJ
  have := hP.isPrime
  obtain ⟨u, v, hv, huv⟩ : ∃ u v : A, v ∉ P ∧ a = (u : Ω) / v := h P
  apply hv (hJP _)
  change (v : Ω) * a ∈ A
  rw [huv, mul_div_cancel₀ _ (coe_ne_zero_of_not_mem hv)]
  exact u.2
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
