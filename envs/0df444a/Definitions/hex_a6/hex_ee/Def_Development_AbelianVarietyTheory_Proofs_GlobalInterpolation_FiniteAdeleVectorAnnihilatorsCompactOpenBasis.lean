-- Prove2me | Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:11:20.008813+00:00
-- url     : https://prove2.me/theorems/a6ee083a-2464-510a-99d2-df82e0993b1b
-- title:
--   Finite Adele Vector Annihilators Compact Open Basis
-- statement:
--   Definitions and structural lemmas for Finite Adele Vector Annihilators Compact Open Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteAdeleVectorAnnihilatorsCompactOpenBasis.lean

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.SWQ.FinAnnih
namespace GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
def scaled (n : ℕ) : AddSubgroup (Af F) :=
  (Formalism.UG.intAd F).toAddSubgroup.comap (AddMonoidHom.mulLeft (algebraMap F (Af F) ((n : F)⁻¹)))
end GlobalTheory.SWQ.FinAnnih
namespace GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
def chiF (ψ : AddChar (AF F) ℂ) (z : Af F) : ℂ := ψ (pairA F 0 z)
end GlobalTheory.SWQ.FinAnnih
namespace GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.SWQ.FinAnnih
namespace GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.SWQ.FinAnnih
namespace GlobalTheory.SWQ
end GlobalTheory.SWQ


