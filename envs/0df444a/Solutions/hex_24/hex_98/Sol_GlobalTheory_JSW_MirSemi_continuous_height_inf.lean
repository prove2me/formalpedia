-- Prove2me | solution 1 for GlobalTheory.JSW.MirSemi.continuous_height_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:28:42.379247+00:00
-- url     : https://prove2.me/submissions/66ea7f11-ff9f-4853-b93d-0b484312096b

import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_06.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerInfIntegrableOfMemRspan
import Definitions.hex_09.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUniformBound
import Definitions.hex_ed.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormModerateGrowthCompact
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Matrix
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirSemi
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW.MirSemi
theorem _root_.solution : Continuous (height : GL (Fin a) (Cinf E) → ℝ) := by
  have ht : Continuous fun x : Matrix (Fin a) (Fin a) (Cinf E) => toL x := continuous_id
  show Continuous fun y : GL (Fin a) (Cinf E) => 1 + ‖toL y.val‖ + ‖toL (y⁻¹).val‖
  exact (continuous_const.add (ht.comp Units.continuous_val).norm).add (ht.comp Units.continuous_coe_inv).norm
end GlobalTheory.JSW.MirSemi
