-- Prove2me | Definitions.hex_7c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleImplicitUnfolding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleImplicitUnfolding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:25:03.589522+00:00
-- url     : https://prove2.me/theorems/7cd14483-462b-542b-8beb-74c8ab03aa9d
-- title:
--   Seesaw Triple Implicit Unfolding
-- statement:
--   Definitions and structural lemmas for Seesaw Triple Implicit Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTripleImplicitUnfolding.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprime
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprime
import Definitions.hex_73.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationInfinitePart
import Definitions.hex_86.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalZetaIntegralUnramified
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorNeZero
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
namespace GlobalTheory.ThK.UnrVacB
open GlobalTheory.LocIdeal GlobalTheory.TateUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Classical in

def tateInt (ν : Chr F E) (𝔞 : FractionalIdeal (𝓞 E)⁰ E) (s : ℕ) (v : Pl F) (l : (AE F E)ˣ) : ℂ :=
  if compFin F E v (l : AE F E) ∈ locId v 𝔞 then (ν l : ℂ) * ((absE F E l : ℝ) : ℂ) ^ s else 0
end GlobalTheory.ThK.UnrVacB
namespace GlobalTheory.ThK.UnrVacB
end GlobalTheory.ThK.UnrVacB
end


