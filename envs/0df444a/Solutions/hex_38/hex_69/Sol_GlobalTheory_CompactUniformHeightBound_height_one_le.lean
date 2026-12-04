-- Prove2me | solution 1 for GlobalTheory.CompactUniformHeightBound.height_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:05:20.690949+00:00
-- url     : https://prove2.me/submissions/4a7413bb-7ffd-4f5b-9227-7839d6bad995

import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_06.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerInfIntegrableOfMemRspan
import Definitions.hex_09.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUniformBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompactUniformHeightBound
open Filter Topology
namespace GlobalTheory.CompactUniformHeightBound
theorem _root_.solution {E : Type} [Field E] [NumberField E] {a : ℕ}
    (y : GL (Fin a) (GlobalTheory.CuspRep.Cinf E)) : 1 ≤ GlobalTheory.CuspRep.height y := by
  unfold GlobalTheory.CuspRep.height
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
end GlobalTheory.CompactUniformHeightBound
