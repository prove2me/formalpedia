-- Prove2me | Definitions.hex_bd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleConfigGlobalIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleConfigGlobalIdentity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:01:14.500064+00:00
-- url     : https://prove2.me/theorems/bd5d180f-d803-5b93-bde9-aa22b10b6f5a
-- title:
--   Seesaw Triple Config Global Identity
-- statement:
--   Definitions and structural lemmas for Seesaw Triple Config Global Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTripleConfigGlobalIdentity.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_78.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEval
import Definitions.hex_c6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTriple
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDenseArchimedeanSchwartzStatement
import Definitions.hex_0c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormConvergentThetaIntegral
import Definitions.hex_c7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpaceStatement
import Definitions.hex_14.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelAction
import Definitions.hex_ed.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleRingInfiniteFiniteSplitStatement
import Definitions.hex_2f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPlaceComponentAdeleConjugationEqComplexConj
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleWithArchimedeanComponents
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_6a.hex_03.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsConvolutionNonvanishingWeight
import Definitions.hex_9d.hex_fc.Def_Development_AutomorphicArithmetic_DivisorFrames_SchwartzIntegralDominated
import Definitions.hex_ce.hex_09.Def_Development_AutomorphicArithmetic_DivisorFrames_ModelEmbeddingGoodCompat
import Definitions.hex_b8.hex_a1.Def_Development_AutomorphicArithmetic_DivisorFrames_AdaptedPlaneHermitianRestrict
import Definitions.hex_da.hex_3f.Def_Development_AutomorphicArithmetic_DivisorFrames_ArchimedeanIdelesPlaneCompat
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicArithmetic_DivisorFrames_IdeleIntegralCharacterNonzero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
namespace GlobalTheory.ConeBArch
open GlobalTheory.ConeArchB GlobalTheory.ConeSoB GlobalTheory.XTermDecay GlobalTheory.HeisSchA GlobalTheory.DiffDecay GlobalTheory.EvZeroInf GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
  {M : Model σ X W} {M₁ : Model σ X₁ W₁} {χX χW : Chr F E} {om : Rep σ X W}
variable {H : Plane E n n₁} {H' : Plane E d d₁} {r s i₀ i₁ j₀ j₁ : ℕ} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁}
  {ei : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)}
  {ev : ∀ v : Pl F, ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Fin n₁ × Fin d₁ → Fv F v) → ℂ}
open FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
def eta (B : Base F E) (H : Plane E n n₁) (k : UA σ X.J) : Fin n × InfinitePlace F → ℂ :=
  fun p => piInf (B.emb p.2) ((mat k⁻¹ *ᵥ incV F H.x) p.1)
def phi (B : Base F E) (M : Model σ X W) (om : Rep σ X W) (H : Plane E n n₁) (H' : Plane E d d₁)
    (L : SInf F (Fin n × Fin d) →L[ℂ] ℂ) (f : SInf F (Fin n × Fin d)) (k : UA σ X.J) (z : AE F E) : ℂ :=
  L (locOpInf (M.co.rho B.ψ (partInf F (cA σ z • Matrix.vecMulVec (incV F H.y) (incV F H'.x)))) (locOpInf (om (k, 1)) f))
end GlobalTheory.ConeBArch
end


