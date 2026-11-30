-- Prove2me | solution 1 for LateralTheory.E.LeafRoofEtPPf.diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:36:46.043379+00:00
-- url     : https://prove2.me/submissions/9cfef12e-13b1-4077-8e29-63b886236355

import Definitions.hex_cf.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPf
import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E6Cut TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofEtPPf
namespace LateralTheory.E.LeafRoofEtPPf
theorem _root_.solution {C D : Type} [CommRing C] [CommRing D] [Algebra C D] [Algebra.Etale C D] :
    ∃ e : D ⊗[C] D, IsIdempotentElem e ∧ Algebra.TensorProduct.lmul' C e = 0 ∧
      ∀ x, Algebra.TensorProduct.lmul' C x = 0 → x ∈ Ideal.span {e} := by
  obtain ⟨e, he, hsp⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg C D)).mp <|
      (Ideal.cotangent_subsingleton_iff _).mp <| inferInstanceAs <| Subsingleton Ω[D⁄C]
  refine ⟨e, he, ?_, fun x hx => ?_⟩
  · have : e ∈ KaehlerDifferential.ideal C D := hsp ▸ Submodule.mem_span_singleton_self e
    simpa [RingHom.mem_ker] using this
  · have : x ∈ KaehlerDifferential.ideal C D := by simpa [RingHom.mem_ker] using hx
    rw [hsp] at this
    exact this
end LateralTheory.E.LeafRoofEtPPf
