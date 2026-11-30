-- Prove2me | Definitions.hex_23.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBounds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBounds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:29:51.404367+00:00
-- url     : https://prove2.me/theorems/2370ff23-f0a8-5fb0-8725-5558d845fc85
-- title:
--   Ray Class Number Bounds
-- statement:
--   Definitions and structural lemmas for Ray Class Number Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayClassNumberBounds.lean

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b5.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormOneSevenOneTwo
import Definitions.hex_eb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralOfMemRayI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.Mem.RayNo
open GlobalTheory.Mem.An GlobalTheory.Mem.RayData
section General
variable {R : Type} [CommRing R] [IsDedekindDomain R] (m : Ideal R)
def Rel (I J : Ideal R) : Prop :=
  ∃ a b : R, a - 1 ∈ m ∧ b - 1 ∈ m ∧ Ideal.span {a} * I = Ideal.span {b} * J
variable {m}
end General
variable {K : Type} [Field K] [NumberField K] {𝔮 : Ideal (𝓞 K)}
end GlobalTheory.Mem.RayNo
end


