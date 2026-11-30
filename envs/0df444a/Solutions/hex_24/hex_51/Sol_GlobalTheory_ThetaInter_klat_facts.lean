-- Prove2me | solution 1 for GlobalTheory.ThetaInter.klat_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:20:31.473044+00:00
-- url     : https://prove2.me/submissions/e0c15790-b498-4981-9d96-086b032d357c

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_8d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceDualFamilyInverseHalfDifferent
import Definitions.hex_a0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceDualFamilyHomLattice
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Theorems.hex_a1.hex_a1.Thm_GlobalTheory_ThetaInter_isHerm_sesqOf
import Theorems.hex_8b.hex_3f.Thm_GlobalTheory_ThetaInter_klat_smul_mem
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_f0.hex_92.Thm_GlobalTheory_NormSum_exists_integer_map_eq_w0
import Theorems.hex_f0.hex_69.Thm_GlobalTheory_ThetaInter_isSemiChar_round
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_ThetaLine_theta_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaInter
open Formalism.L2.Th1.H
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
namespace GlobalTheory.ThetaInter
theorem _root_.solution (hc : Crv D cc δ) {A : AddSubgroup (VC D N N')} (hA : KLat D (tor0 D cc δ) A) :
    A.FG ∧ Submodule.span ℝ (A : Set (VC D N N')) = ⊤ ∧ IsSelfDual (sesqOf D (tor0 D cc δ) N N') A ∧
      IsSemiChar (sesqOf D (tor0 D cc δ) N N') A (al D (tor0 D cc δ)) := by
  obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := GlobalTheory.ThetaLine.theta_line D (GlobalTheory.InducedType.induced_type D).1 cc δ hc N N' A hA
  refine ⟨h3, h4, le_antisymm h2 h1, ?_⟩
  obtain ⟨a, ha⟩ := GlobalTheory.NormSum.exists_integer_map_eq_w0 D
  refine isSemiChar_round (isHerm_sesqOf D _ N N') (Real.sqrt D.host.d) h1 (fun x hx => ?_) h5
  have := klat_smul_mem hA a hx
  rwa [ha] at this
end GlobalTheory.ThetaInter
