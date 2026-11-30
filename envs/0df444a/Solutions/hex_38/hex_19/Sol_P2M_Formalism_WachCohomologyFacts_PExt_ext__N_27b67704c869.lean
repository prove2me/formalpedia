-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_PExt_ext__N_27b67704c869
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:25.143219+00:00
-- url     : https://prove2.me/submissions/223e30eb-d8b3-4e1e-b3c4-e40536ef9d00

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_b8.hex_1d.Thm_Formalism_WachCohomologyFacts_PExt_mem_NN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply

set_option autoImplicit false
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.PExt
open Formalism.WachCohomologyFacts
variable {O A AA : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing AA] [Algebra O AA]
  [Algebra A AA] [IsScalarTower O A AA]
variable {V : Type} [AddCommGroup V] [Module AA V] [Module A V] [IsScalarTower A AA V]
  [Module O V] [IsScalarTower O AA V]
variable {B : Base O A} {E : Amb B AA} {n : ℕ} (W : WachDatum E n V)
variable {W}
namespace Formalism.WachCohomologyFacts.PExt
theorem _root_.solution {y : ZMod n → V} {k0 : ℕ} (hk0 : ∀ j, B.q ^ k0 • y j ∈ W.N j) (i : ZMod n) :
    ∀ p ∈ NN W i, ∃ k : ℕ, B.q ^ k • extMap (W.φ i) E.φ (y (i + 1)) p ∈ NN W (i + 1) := by
  rintro ⟨v, a⟩ hp
  obtain ⟨hv, a0, rfl⟩ := (mem_NN W i _).1 hp
  obtain ⟨k1, hk1⟩ := W.φ_N i v hv
  refine ⟨k1 + k0, (mem_NN W _ _).2 ⟨?_, B.q ^ (k1 + k0) * B.φ a0, ?_⟩⟩
  · simp only [extMap_apply, E.φ_ext, algebraMap_smul, smul_add, Prod.smul_fst]
    refine add_mem ?_ ?_
    · rw [pow_add, mul_comm, mul_smul]; exact (W.N _).smul_mem _ hk1
    · rw [smul_comm, pow_add, mul_smul]
      exact (W.N _).smul_mem _ ((W.N _).smul_mem _ (hk0 _))
  · simp [extMap_apply, E.φ_ext, Algebra.smul_def]
end Formalism.WachCohomologyFacts.PExt
