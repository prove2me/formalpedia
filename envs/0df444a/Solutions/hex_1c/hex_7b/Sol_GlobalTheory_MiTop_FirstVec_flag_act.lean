-- Prove2me | solution 1 for GlobalTheory.MiTop.FirstVec.flag_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:35:38.553831+00:00
-- url     : https://prove2.me/submissions/d124d740-a5d8-4c73-842d-d48d662ae989

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_MixPer_Decomp_flag_decomp
import Theorems.hex_3a.hex_4d.Thm_GlobalTheory_MixPer_Decomp_flag_unipotent_product_anisotropic_action
import Theorems.hex_96.hex_bc.Thm_GlobalTheory_MixPer_Decomp_mt_flag_jX
import Theorems.hex_bc.hex_2e.Thm_GlobalTheory_UniIndexPrime_mem_uniSub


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
theorem _root_.solution (d : HypDec S S₀ ρ) (y : Fin S₀.rank → AE D) {n : GA D S} (hn : n ∈ flagN d) :
    (∀ p q : Fin ρ, q ≤ p → (d.pX ⬝ (mt S n ⬝ d.jX)) p q = (1 : Mx D ρ ρ) p q) ∧
      ∃ β, mt S n *ᵥ (d.j0 *ᵥ y) = d.j0 *ᵥ y + d.jX *ᵥ β := by
  obtain ⟨u, hu, b, c, rfl⟩ := Decomp.flag_decomp d hn
  refine ⟨fun p q hpq => ?_, (u.1 ⬝ b) *ᵥ y, ?_⟩
  · rw [Decomp.mt_flag_jX, ← Matrix.mul_assoc, d.pX_jX, Matrix.one_mul]
    obtain ⟨h1, h2⟩ := (GlobalTheory.UniIndexPrime.mem_uniSub u).1 hu
    rcases hpq.eq_or_lt with e | e
    · subst e; rw [h2, Matrix.one_apply_eq]
    · rw [h1 p q e, Matrix.one_apply_ne e.ne']
  · rw [Matrix.mulVec_mulVec, Decomp.flag_unipotent_product_anisotropic_action, Matrix.add_mulVec, Matrix.mulVec_mulVec]
end GlobalTheory.MiTop.FirstVec
