-- Prove2me | solution 1 for GlobalTheory.LKRes.isOpen_intKQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:41:46.768341+00:00
-- url     : https://prove2.me/submissions/9ff933f0-3a3e-4daf-938b-02d2d11b5036

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulNormLeOne
import Theorems.hex_b7.hex_70.Thm_GlobalTheory_LKRes_isOpen_of_padicLattice
import Theorems.hex_e8.hex_36.Thm_GlobalTheory_LKRes_smul_mem_intKQ
import Theorems.hex_3f.hex_f7.Thm_GlobalTheory_LKRes_exists_pow_smul_mem_intKQ
import Theorems.hex_04.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_Kn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKRes
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace GlobalTheory.LKRes
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (r : ℕ) (hr : 0 < r) :
    IsOpen (intKQ p K r : Set (KQ p K r)) := by
  haveI : FiniteDimensional ℚ_[p] (Qr p r) := finiteDimensional_Kn p (Q0 p) inferInstance hr
  haveI : FiniteDimensional ℚ_[p] (KQ p K r) :=
    inferInstanceAs (Module.Finite ℚ_[p] (K ⊗[ℚ_[p]] Qr p r))
  haveI : IsModuleTopology ℚ_[p] (KQ p K r) := ⟨rfl⟩
  exact isOpen_of_padicLattice (intKQ p K r).toAddSubgroup
    (fun c hc v hv => smul_mem_intKQ p K r c hc v hv) (exists_pow_smul_mem_intKQ p K r)
end GlobalTheory.LKRes
