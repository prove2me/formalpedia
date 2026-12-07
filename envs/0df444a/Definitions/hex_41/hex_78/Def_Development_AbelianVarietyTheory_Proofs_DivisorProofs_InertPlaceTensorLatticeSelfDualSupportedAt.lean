-- Prove2me | Definitions.hex_41.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceTensorLatticeSelfDualSupportedAt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceTensorLatticeSelfDualSupportedAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:56:12.88139+00:00
-- url     : https://prove2.me/theorems/41786097-33c5-5167-8b17-367cf05edad7
-- title:
--   Inert Place Tensor Lattice Self Dual Supported At
-- statement:
--   Definitions and structural lemmas for Inert Place Tensor Lattice Self Dual Supported At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceTensorLatticeSelfDualSupportedAt.lean

import Mathlib
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_c5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAdeleSupportedAtFinitePlaceOfSupportedAt
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_26.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixAdelicDecompositionAtFinitePlaceStatement
import Definitions.hex_84.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceHermitianTensorIntegralOfCharTrivialStatement
import Definitions.hex_2d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeToPlaceDenominatorUnramifiedTraceStatement
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewSelfDualLatticeLocalisedAtPlaceStatement
import Definitions.hex_ad.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisWithDualBasisInHermitianLatticeAwayPlStatement
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrAt
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.InertDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def contr (σ : E →ₐ[F] E) {n d : ℕ} (J : Matrix (Fin n) (Fin n) E) (X : Matrix (Fin n) (Fin d) E) (x : Fin n → E) :
    Fin d → E := fun j => ∑ i, X i j * (J *ᵥ fun m => σ (x m)) i
end GlobalTheory.InertDual


