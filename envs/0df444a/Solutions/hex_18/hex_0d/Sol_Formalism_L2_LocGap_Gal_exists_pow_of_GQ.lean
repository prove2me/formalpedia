-- Prove2me | solution 1 for Formalism.L2.LocGap.Gal.exists_pow_of_GQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:13:01.343292+00:00
-- url     : https://prove2.me/submissions/1c79f80a-bf38-4d24-8661-e2fdfffdafb5

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Theorems.hex_fe.hex_c2.Thm_Formalism_L2_LocGap_Gal_finiteDimensional_Q0_alt
import Theorems.hex_0a.hex_43.Thm_Formalism_L2_LocGap_Gal_FrobQ_pow_apply
import Theorems.hex_86.hex_98.Thm_Formalism_L2_LocGap_Gal_eq_Kn
import Theorems.hex_e8.hex_59.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsFrobOn_exists_pow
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
theorem _root_.solution (hF : FiniteDimensional ℚ_[l] F) (hle : F ≤ MaximalUnramifiedExtension l) (g : GQ l) :
    ∃ i < Module.finrank ℚ_[l] F, ∀ x ∈ F, g x = (FrobQ l ^ i) x := by
  obtain ⟨i, hi, h⟩ := LocalClassField.IsFrobOn.exists_pow l (Q0 l) finiteDimensional_Q0_alt (Module.finrank_pos (R := ℚ_[l]) (M := F))
    ((LocalClassField.isFrob_frobK (finiteDimensional_Q0_alt (l := l))).isFrobOn _) (ofGQ g)
  refine ⟨i, hi, fun x hx => ?_⟩
  rw [FrobQ_pow_apply, ← h x (by rwa [← eq_Kn hF hle])]
  rfl
end Formalism.L2.LocGap.Gal
