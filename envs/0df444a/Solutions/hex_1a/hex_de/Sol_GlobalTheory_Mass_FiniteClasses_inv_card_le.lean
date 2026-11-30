-- Prove2me | solution 1 for GlobalTheory.Mass.FiniteClasses.inv_card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:34:37.294069+00:00
-- url     : https://prove2.me/submissions/9edf0bd7-8409-4a75-aff3-21997637ec4d

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
variable {G : Type} [Group G]
variable {Γ K K' : Subgroup G}
namespace GlobalTheory.Mass
namespace FiniteClasses
theorem _root_.solution (h : FiniteClasses Γ K) (g : G) :
    ((Nat.card (stabAt Γ K g) : ℝ))⁻¹ ≤ classMass Γ K := by
  haveI := h.1
  haveI := Fintype.ofFinite (ClassSet Γ K)
  rw [classMass_eq_sum, ← stabOrder_mk]
  exact Finset.single_le_sum (f := fun c => ((stabOrder Γ K c : ℝ))⁻¹) (fun _ _ => by positivity)
    (Finset.mem_univ _)
end FiniteClasses
end GlobalTheory.Mass
