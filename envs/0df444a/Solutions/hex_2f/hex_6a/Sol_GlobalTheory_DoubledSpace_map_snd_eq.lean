-- Prove2me | solution 1 for GlobalTheory.DoubledSpace.map_snd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T13:42:44.778386+00:00
-- url     : https://prove2.me/submissions/8b364f4f-6ec5-4c6b-8653-14b955cd3d49

import Mathlib
import Definitions.hex_87.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianPairingAlgebra
import Definitions.hex_45.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemIffForallMemLocalizeRingOfIntegers
import Definitions.hex_14.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_DifferentiableToContinuousLinearMap
import Definitions.hex_42.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledIsotropicStructureGeneral
import Theorems.hex_45.hex_2d.Thm_GlobalTheory_DoubledSpace_finrank_add_finrank_orthogonal
import Theorems.hex_f7.hex_0e.Thm_GlobalTheory_DoubledSpace_finrank_map_snd_add
import Theorems.hex_25.hex_47.Thm_GlobalTheory_DoubledSpace_map_snd_le
import Theorems.hex_6a.hex_6b.Thm_GlobalTheory_DoubledSpace_finrank_left_eq_finrank_right
import Theorems.hex_bd.hex_01.Thm_GlobalTheory_IsSaturatedSubmodule_eq_of_le_of_finrank_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module
open GlobalTheory.DoubledSpace
variable {E W : Type*} [Field E] [AddCommGroup W] [Module E W] {σ : E →+* E}
variable {h : W →ₗ[E] W →ₛₗ[σ] E} {I : Submodule E (W × W)}
variable [FiniteDimensional E W] (hσ : Function.Involutive σ) (hh : ∀ x y, σ (h x y) = h y x)
  (hn : ∀ x, (∀ y, h x y = 0) → x = 0) (hI : ∀ p ∈ I, ∀ q ∈ I, form h p q = 0)
  (hd : finrank E I = finrank E W)
include hσ hh hn hI hd
namespace GlobalTheory.DoubledSpace
theorem _root_.solution : I.map (LinearMap.snd E W W) = (right I).orthogonalBilin h := by
  refine Submodule.eq_of_le_of_finrank_eq (map_snd_le hI) ?_
  have a := finrank_map_snd_add I
  have e := finrank_add_finrank_orthogonal hσ hh hn (right I)
  have f := finrank_left_eq_finrank_right hσ hh hn hI hd
  omega
end GlobalTheory.DoubledSpace
