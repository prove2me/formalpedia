-- Prove2me | Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:14:20.571602+00:00
-- url     : https://prove2.me/theorems/ef77790a-ac09-5d85-aa2c-431a49b3413a
-- title:
--   Unitary Lie Elements Generate One Param Lines
-- statement:
--   Definitions and structural lemmas for Unitary Lie Elements Generate One Param Lines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieElementsGenerateOneParamLines.lean

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.RealLift.OneParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def liftR [IsTotallyReal F] (r : InfinitePlace F → ℝ) : AF F :=
  LinearMap.inl F (Ainf F) (Af F)
    (fun w => (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w)).symm (r w))
end GlobalTheory.RealLift.OneParam
namespace GlobalTheory.RealLift.OneParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def liftC [IsTotallyReal F] (τ : ∀ w : InfinitePlace F, EmbOver E w) (ξ : E) (c : InfinitePlace F → ℂ) : AE F E :=
  liftR (fun w => (c w).re - (c w).im / ((τ w).1 ξ).im * ((τ w).1 ξ).re) ⊗ₜ[F] (1 : E) +
    liftR (fun w => (c w).im / ((τ w).1 ξ).im) ⊗ₜ[F] ξ
end GlobalTheory.RealLift.OneParam
namespace GlobalTheory.RealLift.OneParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.RealLift.OneParam
namespace GlobalTheory.RealLift.OneParam
open scoped Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {β : Type} [Fintype β] [DecidableEq β]
def liftM [IsTotallyReal F] (τ : ∀ w : InfinitePlace F, EmbOver E w) (ξ : E) (M : InfinitePlace F → Matrix β β ℂ) :
    Matrix β β (AE F E) :=
  Matrix.of fun i j => liftC τ ξ fun w => M w i j
end GlobalTheory.RealLift.OneParam
namespace GlobalTheory.RealLift.OneParam
open scoped Matrix
variable {β : Type} [Fintype β] [DecidableEq β] {R S : ℕ}
end GlobalTheory.RealLift.OneParam
namespace GlobalTheory.RealLift.OneParam
open scoped Matrix
variable {β : Type} [Fintype β] [DecidableEq β] {R S : ℕ}
end GlobalTheory.RealLift.OneParam
namespace GlobalTheory.RealLift.OneParam
open scoped Matrix
end GlobalTheory.RealLift.OneParam
namespace GlobalTheory.RealLift
open scoped Matrix
open GlobalTheory.RealLift.OneParam
end GlobalTheory.RealLift


