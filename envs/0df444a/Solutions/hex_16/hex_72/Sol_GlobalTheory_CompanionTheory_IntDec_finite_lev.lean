-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IntDec.finite_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:48.222483+00:00
-- url     : https://prove2.me/submissions/4cecff8b-7e98-4752-bbd3-cb73dbf8cbbd

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_a3.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousBlkOneVal
import Definitions.hex_7a.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComapUNAndMapSM
import Definitions.hex_7e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintEqOfLe
import Definitions.hex_b7.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlocksOfUpper
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumParabolicQuotientFubini
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviProjectionMaximalCompact
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedIntegralMatricesTwoSidedMu
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_e4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonal
import Definitions.hex_1f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompact
import Theorems.hex_d5.hex_18.Thm_GlobalTheory_CompanionTheory_IntDec_lev_coset
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IntDec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace GlobalTheory.CompanionTheory.IntDec
theorem _root_.solution (h : a + b = n) (w : Pl E) (Z : Set (GLw n w ⧸ GlobalTheory.LFun.KGL w n)) (hZ : Z.Finite)
    (B : Set ((GLw a w × GLw b w) ⧸ (GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)))
    (hB : ∀ c ∈ B, ∃ (m : GLw a w × GLw b w) (Y : Matrix (Fin a) (Fin b) (w.adicCompletion E)),
      (QuotientGroup.mk m : (GLw a w × GLw b w) ⧸ (GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) = c ∧
        (QuotientGroup.mk (blk h w m Y) : GLw n w ⧸ GlobalTheory.LFun.KGL w n) ∈ Z) : B.Finite := by
  have hex : ∀ c : B, ∃ (m : GLw a w × GLw b w) (Y : Matrix (Fin a) (Fin b) (w.adicCompletion E)),
      (QuotientGroup.mk m : (GLw a w × GLw b w) ⧸ (GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) = c.1 ∧
        (QuotientGroup.mk (blk h w m Y) : GLw n w ⧸ GlobalTheory.LFun.KGL w n) ∈ Z := fun c => hB c.1 c.2
  choose tm tY ht1 ht2 using hex
  haveI := hZ.to_subtype
  have hinj : Function.Injective fun c : B => (⟨_, ht2 c⟩ : Z) := by
    intro c c' hcc
    have hc := congrArg Subtype.val hcc
    have h1 := lev_coset h w (tm c') (tm c) (tY c') (tY c) (QuotientGroup.eq.1 hc)
    apply Subtype.ext
    rw [← ht1 c, ← ht1 c']
    exact QuotientGroup.eq.2 h1
  haveI : Finite B := Finite.of_injective _ hinj
  exact Set.toFinite B
end GlobalTheory.CompanionTheory.IntDec
