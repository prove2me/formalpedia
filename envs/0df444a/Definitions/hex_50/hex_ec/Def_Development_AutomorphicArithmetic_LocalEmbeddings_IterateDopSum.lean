-- Prove2me | Definitions.hex_50.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_IterateDopSum
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_IterateDopSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:36:25.94698+00:00
-- url     : https://prove2.me/theorems/50ec58b0-f763-55e0-9f0c-1bb30cef5d16
-- title:
--   Iterate Dop Sum
-- statement:
--   Definitions and structural lemmas for Iterate Dop Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/IterateDopSum.lean

import Mathlib
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZfinOfThetaSub
import Definitions.hex_a3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivativeStatement
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_e1.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaVanishing
import Definitions.hex_e1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaLinearStatement
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_21.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCountableRankStatement
import Definitions.hex_37.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmooth
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecompositionStatement
import Definitions.hex_23.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineW
import Definitions.hex_8b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineV
import Definitions.hex_2f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralKInvariantStatement
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToGAdInfPointsStatement
import Definitions.hex_60.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivativeStatement
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.WeakHolFamily GlobalTheory.ThK.FiniteLevelDerivatives
noncomputable section
namespace GlobalTheory.ThKCentreSmall
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section General
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
def smSub (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) : Submodule ℂ (GAd σ J → ℂ) where
  carrier := {f | IsSm σ J f}
  zero_mem' := smoothLines_zero (J := J)
  add_mem' := fun ha hb => smoothLines_add (J := J) ha hb
  smul_mem' := fun c _ ha => smoothLines_smul (J := J) c ha
end General
variable {a a' : ℕ}
def FinD (B : Base F E) (G : Geo σ a a') : Set (∀ v : Pl F, (Fin a' × Fin (a + a') → Fv F v) → ℂ) :=
  {φ | (∀ v, φ v ∈ SB _) ∧ (∀ᶠ v in Filter.cofinite, φ v = G.M'.vac v) ∧ φ B.v₁ ∈ G.M'.SoLoc B.ψ B.τ₁}
end GlobalTheory.ThKCentreSmall
end


