-- Prove2me | Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T20:48:28.339377+00:00
-- url     : https://prove2.me/theorems/ce01fd06-7c2f-5c47-8405-53dae21ee362
-- title:
--   Flag Unipotent Bessel Character Laws
-- statement:
--   Definitions and structural lemmas for Flag Unipotent Bessel Character Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlagUnipotentBesselCharacterLaws.lean

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CharLaws
variable {D : D7}
section Conj
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
end Conj
section Cont
variable (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
end Cont
end GlobalTheory.CharLaws
namespace GlobalTheory.CharLaws
variable {D : D7}
section Rat
variable (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
end Rat
end GlobalTheory.CharLaws
namespace GlobalTheory.CharLaws
variable {D : D7}
section Bes
variable (ψ : AddChar (AF D.host.F) ℂ) {S S₀ A L : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (o : OrthDec S₀ A L)
end Bes
end GlobalTheory.CharLaws
namespace GlobalTheory.MixPer
end GlobalTheory.MixPer
end


