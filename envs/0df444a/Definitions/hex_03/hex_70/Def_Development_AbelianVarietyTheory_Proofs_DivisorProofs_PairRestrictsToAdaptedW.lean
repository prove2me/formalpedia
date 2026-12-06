-- Prove2me | Definitions.hex_03.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsToAdaptedW
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsToAdaptedW
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:53:41.486406+00:00
-- url     : https://prove2.me/theorems/03709f3e-5391-5c83-8c14-11855791a01e
-- title:
--   Pair Restricts To Adapted W
-- statement:
--   Definitions and structural lemmas for Pair Restricts To Adapted W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictsToAdaptedW.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
import Definitions.hex_48.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicPlaneVanishesAdelic
import Definitions.hex_b8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlane
import Definitions.hex_51.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpace
import Theorems.hex_f4.hex_c9.Thm_GlobalTheory_MixedLagrGram_hTens_eq_trace
import Theorems.hex_80.hex_27.Thm_GlobalTheory_MixedLagrGram_incM_map_cA
import Theorems.hex_95.hex_e2.Thm_GlobalTheory_MixedLagr_hTens_vecMulVec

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
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.DblLagr
open GlobalTheory.MixedLagr (hat hat_add hat_smul hTens_vecMulVec)
open GlobalTheory.MixedLagrGram (hTens_eq_trace incM_map_cA)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Forms
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A)
  {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
end Forms
end GlobalTheory.DblLagr
end


