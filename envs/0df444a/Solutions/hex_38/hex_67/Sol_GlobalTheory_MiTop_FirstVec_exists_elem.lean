-- Prove2me | solution 1 for GlobalTheory.MiTop.FirstVec.exists_elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:02:35.759857+00:00
-- url     : https://prove2.me/submissions/b97bf603-6c33-4f50-bf63-87c2d788ee76

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
import Theorems.hex_4b.hex_58.Thm_Formalism_HC_D7_exists_unit
import Theorems.hex_04.hex_1e.Thm_GlobalTheory_MixPer_Decomp_exists_unit
import Theorems.hex_3a.hex_4d.Thm_GlobalTheory_MixPer_Decomp_flag_unipotent_product_anisotropic_action
import Theorems.hex_ee.hex_67.Thm_GlobalTheory_MixPer_Decomp_mem_flag_iff
import Theorems.hex_96.hex_bc.Thm_GlobalTheory_MixPer_Decomp_mt_flag_jX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {D : D7} {S S₀ S₁ : HSp D} {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.MiTop.FirstVec
theorem _root_.solution (d : HypDec S S₀ ρ) (y : Fin S₀.rank → AE D) {i j : Fin ρ} (hij : i < j) (s : AE D) :
    ∃ n ∈ flagN d, mt S n ⬝ d.jX = d.jX ⬝ (1 + Matrix.single i j s) ∧ mt S n *ᵥ (d.j0 *ᵥ y) = d.j0 *ᵥ y := by
  obtain ⟨u, hu, hu1⟩ := Decomp.exists_unit (D := D) (T := Matrix.single i j s) (fun p q hpq => by
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact absurd hij (not_lt.2 hpq))
  refine ⟨d.levi u * (d.nB 0 * d.nC 0), (Decomp.mem_flag_iff d).2 ⟨u, hu, 0, 0, rfl⟩, ?_, ?_⟩
  · rw [Decomp.mt_flag_jX, hu1]
  · rw [Matrix.mulVec_mulVec, Decomp.flag_unipotent_product_anisotropic_action, Matrix.mul_zero, Matrix.mul_zero, add_zero]
end GlobalTheory.MiTop.FirstVec
