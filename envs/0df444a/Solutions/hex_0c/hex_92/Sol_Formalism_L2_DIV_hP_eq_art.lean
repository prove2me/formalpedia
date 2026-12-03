-- Prove2me | solution 1 for Formalism.L2.DIV.hP_eq_art
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:07:19.650159+00:00
-- url     : https://prove2.me/submissions/ab59e659-28c8-438f-b0e3-faf9ea43d65f

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_9c.hex_3d.Thm_Formalism_HC_D7_frob_iff
import Theorems.hex_0e.hex_7e.Thm_Formalism_HC_HostAx_frob_iff
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
namespace Formalism.L2.DIV
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hc : Nat.Coprime p D.host.condN) :
    Formalism.MainNotions.G.hP D p = D.R.iotaInv (D.host.art (ZMod.unitOfCoprime p hc)).2 := by
  have := Fact.mk hp
  have hpr : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
  obtain ⟨P, hP1, hP2⟩ := Ideal.nonempty_primesOver (P := Ideal.span {(p : ℤ)}) (S := 𝓞 D.host.E)
  have hne : ∃ g, g ∈ frobSet D p := by
    obtain ⟨σ, hσ⟩ := (D.host.der.frob p (hp.coprime_iff_not_dvd.1 hc) P).1
    exact ⟨_, P, hP1, hP2, σ, hσ, rfl⟩
  obtain ⟨P', i1, i2, σ, hσ, hg⟩ := Classical.epsilon_spec hne
  have h3 := (D.host.toHostAx.frob_iff p hc P' σ).1 hσ
  unfold Formalism.MainNotions.G.hP
  rw [← hg, h3]
end Formalism.L2.DIV
