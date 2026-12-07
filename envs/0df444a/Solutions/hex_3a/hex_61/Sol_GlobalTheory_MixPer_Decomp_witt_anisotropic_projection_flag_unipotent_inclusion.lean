-- Prove2me | solution 1 for GlobalTheory.MixPer.Decomp.witt_anisotropic_projection_flag_unipotent_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:35:41.471143+00:00
-- url     : https://prove2.me/submissions/5355c336-2c42-4822-8010-cc4f79df559d

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_MixPer_Decomp_flag_decomp
import Theorems.hex_3a.hex_4d.Thm_GlobalTheory_MixPer_Decomp_flag_unipotent_product_anisotropic_action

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
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Decomp
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.MixPer.Decomp
theorem _root_.solution {n : GA D S} (hn : n ∈ flagN d) {k : ℕ} (X : Mx D S₀.rank k) :
    d.p0 ⬝ (mt S n ⬝ (d.j0 ⬝ X)) = X := by
  obtain ⟨u, -, b, c, rfl⟩ := flag_decomp d hn
  rw [← Matrix.mul_assoc (mt S _), flag_unipotent_product_anisotropic_action, ← Matrix.mul_assoc, Matrix.mul_add, d.p0_j0, cancel₂ d.p0_jX,
    Matrix.zero_mul, add_zero, Matrix.one_mul]
end GlobalTheory.MixPer.Decomp
