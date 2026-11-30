-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TypedLoc.tower_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:00:38.731471+00:00
-- url     : https://prove2.me/submissions/a31e6cd3-5bfc-49c7-8882-ac8cd83f67b0

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d8.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLoc
import Definitions.hex_1a.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ModuliIntegralCharts
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.TypedLoc
open Formalism.MainNotions.S
open NumberField IsDedekindDomain
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace Formalism.L2.SG.Pf.TypedLoc
theorem _root_.solution {p : ℕ} (hp : p.Prime)
    (h : ({v : HeightOneSpectrum (𝓞 L) | ((p : ℕ) : 𝓞 L) ∈ v.asIdeal}).ncard = Module.finrank ℚ L)
    (v : HeightOneSpectrum (𝓞 K)) (hv : ((p : ℕ) : 𝓞 K) ∈ v.asIdeal) :
    Nat.card (𝓞 K ⧸ v.asIdeal) = p := by
  have hvq : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
    rw [primesOver_eq K hp]; exact ⟨v, hv, rfl⟩
  have hvlo : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hvq.2
  have h1 := Ideal.absNorm_eq_pow_inertiaDeg (R := 𝓞 K) (p := (p : ℤ)) v.asIdeal (Nat.prime_iff_prime_int.1 hp)
  rw [(tower_ef K L hp h v hv).2, pow_one, Int.natAbs_natCast, Ideal.absNorm_apply, Submodule.cardQuot_apply] at h1
  exact h1
end Formalism.L2.SG.Pf.TypedLoc
