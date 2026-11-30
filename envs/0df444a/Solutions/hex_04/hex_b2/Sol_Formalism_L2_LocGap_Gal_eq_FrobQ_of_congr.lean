-- Prove2me | solution 1 for Formalism.L2.LocGap.Gal.eq_FrobQ_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:12:46.512373+00:00
-- url     : https://prove2.me/submissions/66e14c3e-d96d-4f97-bd63-960861b01703

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Theorems.hex_fe.hex_c2.Thm_Formalism_L2_LocGap_Gal_finiteDimensional_Q0_alt
import Theorems.hex_64.hex_96.Thm_Formalism_L2_LocGap_Gal_qK_bot
import Theorems.hex_86.hex_98.Thm_Formalism_L2_LocGap_Gal_eq_Kn
import Theorems.hex_41.hex_2a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsFrobOn_eqOn
import Theorems.hex_8b.hex_f3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsFrob_eqOn
import Theorems.hex_e7.hex_09.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsFrob_isFrobOn
import Theorems.hex_3d.hex_c5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isFrob_frobK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]
variable {F : IntermediateField ℚ_[l] (Om l)}
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (hF : FiniteDimensional ℚ_[l] F) (hle : F ≤ MaximalUnramifiedExtension l) (g : GQ l)
    (hg : ∀ x ∈ F, ‖x‖ ≤ 1 → ‖g x - x ^ l‖ < 1) {x : Om l} (hx : x ∈ F) : g x = FrobQ l x := by
  have h1 : LocalClassField.IsFrobOn l (Q0 l) (Module.finrank ℚ_[l] F) (ofGQ g) := by
    intro y hy hy1
    rw [← eq_Kn hF hle] at hy
    rw [qK_bot]
    exact hg y hy hy1
  exact LocalClassField.IsFrobOn.eqOn l (Q0 l) finiteDimensional_Q0_alt (Module.finrank_pos (R := ℚ_[l]) (M := F)) h1
    ((LocalClassField.isFrob_frobK (finiteDimensional_Q0_alt (l := l))).isFrobOn _) (by rwa [← eq_Kn hF hle])
end Formalism.L2.LocGap.Gal
