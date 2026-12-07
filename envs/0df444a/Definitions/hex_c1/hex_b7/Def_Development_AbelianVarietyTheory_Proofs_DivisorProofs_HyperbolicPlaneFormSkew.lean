-- Prove2me | Definitions.hex_c1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormSkew
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormSkew
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:54.940417+00:00
-- url     : https://prove2.me/theorems/c1b74fe7-a34a-55c4-a159-260ea6ed5590
-- title:
--   Hyperbolic Plane Form Skew
-- statement:
--   Definitions and structural lemmas for Hyperbolic Plane Form Skew, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneFormSkew.lean

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivative
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_f8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommutingAlgebrasFiniteSpan
import Definitions.hex_a8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeAdditiveStatement
import Definitions.hex_27.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraRepDerivationMatrixStatement
import Definitions.hex_82.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationsCommuteDistinctPlacesStatement
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineIsLineOfPlaceStatement
import Definitions.hex_ea.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalEnvelopingLineDerivativesStatement
import Definitions.hex_59.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementCommutesTranslatesStatement
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandGeneratorMemQuantumDetStatement
import Definitions.hex_56.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteStatement
import Definitions.hex_a3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeCentreStatement
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreGeneratedByGelfandStatement
import Definitions.hex_55.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicFirstStatement
import Definitions.hex_a4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicSecondStatement
import Definitions.hex_d5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicThird
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
import Definitions.hex_8e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBlockTriangularNilpotentStatement
import Definitions.hex_35.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedUnip
import Definitions.hex_72.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentBisStatement
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteMod
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_0d.hex_2a.Thm_GlobalTheory_UAut_isSm_lineDer
import Theorems.hex_25.hex_e2.Thm_GlobalTheory_UAut_lineDer_add
import Theorems.hex_30.hex_d4.Thm_GlobalTheory_UAut_lineDer_smul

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
namespace GlobalTheory.LeviHC
open GlobalTheory.SmoothForms (gelfA)
open Formalism.REAL (GlRel qdet)
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
def derEnd {γ : ℝ → GAd σ J} (hγ : IsRealLine σ J γ) : Module.End ℂ (SmG σ J) where
  toFun f := ⟨lineDer γ f.1, isSm_lineDer f.2 hγ⟩
  map_add' f f' := Subtype.ext (lineDer_add f.2 f'.2 hγ)
  map_smul' a f := Subtype.ext (lineDer_smul a f.1 γ)
end General
end GlobalTheory.LeviHC
end


