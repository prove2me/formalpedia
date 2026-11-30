-- Prove2me | solution 1 for GlobalTheory.IntSepElement.discr_mul_dualB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:56:18.139134+00:00
-- url     : https://prove2.me/submissions/708c6fa7-0d24-4a6b-8aa9-44e931887afe

import Mathlib
import Definitions.hex_1b.hex_c5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeIntCut
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_2e.hex_e3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanDirAlg
import Definitions.hex_51.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSepDiscr
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_IntSepElement_trace_dualB_int
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open GlobalTheory GlobalTheory.IntSepElement
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.IntSepElement
theorem _root_.solution (i : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    ∃ y : 𝓞 E, (y : E) = ((discr E : ℤ) : E) * dualB E i := by
  classical
  have hmem : dualB E i ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 E) E) := by
    rw [Submodule.mem_traceDual]
    intro a ha
    rw [Submodule.mem_one] at ha
    obtain ⟨a, rfl⟩ := ha
    refine ⟨(RingOfIntegers.basis E).repr a i, ?_⟩
    rw [Algebra.traceForm_apply]
    exact (trace_dualB_int E a i).symm
  have := isIntegral_discr_mul_of_mem_traceDual (A := ℤ) (K := ℚ)
    (1 : Submodule (𝓞 E) E) (b := integralBasis E) (fun i => by
      rw [integralBasis_apply]; exact (RingOfIntegers.isIntegral_coe _)) (Submodule.one_le.mp le_rfl) hmem
  rw [← coe_discr, Algebra.smul_def, mul_one, map_intCast] at this
  exact ⟨⟨_, this⟩, rfl⟩
end GlobalTheory.IntSepElement
