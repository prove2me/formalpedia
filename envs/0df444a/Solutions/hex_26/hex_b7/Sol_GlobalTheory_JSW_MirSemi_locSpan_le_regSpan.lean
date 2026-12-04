-- Prove2me | solution 1 for GlobalTheory.JSW.MirSemi.locSpan_le_regSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:00:42.547293+00:00
-- url     : https://prove2.me/submissions/258ff125-8150-400c-9ca0-c561b0282409

import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_06.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerInfIntegrableOfMemRspan
import Definitions.hex_09.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUniformBound
import Definitions.hex_ed.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormModerateGrowthCompact
import Theorems.hex_92.hex_0f.Thm_GlobalTheory_JSW_MirSemi_isAutForm_continuous_locModerate
import Theorems.hex_b4.hex_f9.Thm_GlobalTheory_JSW_MirSemi_mem_regSpan
import Theorems.hex_e5.hex_e1.Thm_GlobalTheory_JSW_MirSemi_rt_mem_regSpan
import Theorems.hex_c2.hex_e2.Thm_GlobalTheory_JSW_MirSemi_kerInf_mem_regSpan
import Theorems.hex_35.hex_28.Thm_GlobalTheory_JSW_MirSemi_locSpan_le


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
theorem _root_.solution {π : CuspSub E a} {φ : Sm E a} (hφ : φ ∈ π.V) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    locSpan S φ.1 ≤ regSpan π :=
  locSpan_le (mem_regSpan.2 ⟨mem_rspan hφ, isAutForm_continuous_locModerate (π.cusp φ hφ).1⟩)
    (fun _ hF h _ => rt_mem_regSpan hF h) fun _ hF _ _ ν _ _ _ hk => kerInf_mem_regSpan hF ν hk
end GlobalTheory.JSW.MirSemi
