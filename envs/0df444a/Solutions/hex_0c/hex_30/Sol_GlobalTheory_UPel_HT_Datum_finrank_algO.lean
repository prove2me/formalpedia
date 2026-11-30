-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.finrank_algO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T23:08:13.064932+00:00
-- url     : https://prove2.me/submissions/bdaf8691-ef9f-4d8b-a649-caeda9f6218c

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Theorems.hex_36.hex_05.Thm_GlobalTheory_UPel_HT_Datum_actQ_injective
import Theorems.hex_4d.hex_14.Thm_GlobalTheory_UPel_HT_Datum_exists_of_mem_algO
import Theorems.hex_e6.hex_ae.Thm_GlobalTheory_UPel_HT_Datum_actQ_mem_algO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (D : Datum p) : Module.finrank ℚ D.algO = D.m ^ 2 * Module.finrank ℚ D.F := by
  haveI := D.freeO; haveI := D.finO
  let b := Module.Free.chooseBasis ℤ D.O
  let v : Module.Free.ChooseBasisIndex ℤ D.O → Module.End ℚ D.VQ := fun i => D.actQ (b i)
  let f : D.O →ₗ[ℤ] Module.End ℚ D.VQ := D.actQ.toAddMonoidHom.toIntLinearMap
  have hf : Function.Injective f := D.actQ_injective
  have hZ : LinearIndependent ℤ v := b.linearIndependent.map' f (LinearMap.ker_eq_bot.2 hf)
  have hQ : LinearIndependent ℚ v := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hZ
  have hspan : Submodule.span ℚ (Set.range v) = Subalgebra.toSubmodule D.algO := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact D.actQ_mem_algO _
    · intro g hg
      obtain ⟨q, x, rfl⟩ := D.exists_of_mem_algO hg
      refine Submodule.smul_mem _ q ?_
      have hx : D.actQ x = f x := rfl
      rw [hx, ← b.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← Subalgebra.finrank_toSubmodule, ← hspan, finrank_span_eq_card hQ, ← Module.finrank_eq_card_chooseBasisIndex,
    D.rankO]
end Datum
end GlobalTheory.UPel.HT
