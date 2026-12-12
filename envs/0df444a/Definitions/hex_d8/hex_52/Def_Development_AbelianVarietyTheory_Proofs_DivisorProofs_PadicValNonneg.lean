-- Prove2me | Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicValNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicValNonneg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:23:11.105664+00:00
-- url     : https://prove2.me/theorems/d8526585-92e0-54da-9dac-d086a85b22a3
-- title:
--   Padic Val Nonneg
-- statement:
--   Definitions and structural lemmas for Padic Val Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicValNonneg.lean

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodConstantEqOfCardCmType
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD)
namespace GlobalTheory.JetIntegral
section Size
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}
end Size
end GlobalTheory.JetIntegral
namespace GlobalTheory.JetIntegral
end GlobalTheory.JetIntegral


