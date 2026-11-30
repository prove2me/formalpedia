-- Prove2me | solution 1 for GlobalTheory.NT.Model.isFrob_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:58:24.204938+00:00
-- url     : https://prove2.me/submissions/e1a97265-170a-4fc7-bb83-346e01595225

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_4b.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PowEqPowIffModEqOfIsPrimitiveRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NT GlobalTheory.NT.Model
open NumberField IsDedekindDomain GlobalTheory.NT
namespace GlobalTheory.NT.Model
theorem _root_.solution {K : Type} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) : IsFrob K p 1 := by
  refine ⟨p.asIdeal, p.isPrime, ⟨(Ideal.comap_id p.asIdeal).symm⟩, fun x => ?_⟩
  rw [one_smul, ← Ideal.Quotient.eq, map_pow]
  have := p.isMaximal
  have : Finite (𝓞 K ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  letI := Fintype.ofFinite (𝓞 K ⧸ p.asIdeal)
  letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field _
  have hN : Ideal.absNorm p.asIdeal = Fintype.card (𝓞 K ⧸ p.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [hN, FiniteField.pow_card]
end GlobalTheory.NT.Model
