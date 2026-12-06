-- Prove2me | solution 1 for GlobalTheory.PositionPeel.eq_of_pow_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:15:07.110471+00:00
-- url     : https://prove2.me/submissions/4803e138-2458-40b7-9090-c4fe2d5abf02

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_9b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToIdeleESymm
import Definitions.hex_ad.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSplitTorusSectionStatement
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementUniqueStatement
import Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMulStatement
import Definitions.hex_3d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusInLeviParabolicStatement
import Definitions.hex_5c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPointsStatement
import Definitions.hex_cc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElementStatement
import Definitions.hex_61.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegmentStatement
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExpCharacterSingleStatement
import Definitions.hex_a9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicFrameTorusElementMatrixEqStatement
import Definitions.hex_b2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PositionPeel
open Matrix GlobalTheory.StdPar GlobalTheory.IdTorus
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE conjUnit)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.PositionPeel
theorem _root_.solution {a ρ b M : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hb : 0 < b)
    (h1 : ∀ k : ℕ, a ^ k * b ≤ ρ ^ k * M) (h2 : ∀ k : ℕ, a⁻¹ ^ k * b ≤ ρ⁻¹ ^ k * M) : a = ρ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  ·
    have hq : 1 < ρ / a := (one_lt_div ha).2 hlt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M / b) hq
    have := h2 k
    rw [inv_pow, inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul, div_le_div_iff₀ (pow_pos ha k) (pow_pos hρ k)] at this
    have h3 : (ρ / a) ^ k * b ≤ M := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos ha k)]; linarith
    have := (div_lt_iff₀ hb).1 hk
    linarith
  · have hq : 1 < a / ρ := (one_lt_div hρ).2 hlt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M / b) hq
    have := h1 k
    have h3 : (a / ρ) ^ k * b ≤ M := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hρ k)]; linarith
    have := (div_lt_iff₀ hb).1 hk
    linarith
end GlobalTheory.PositionPeel
