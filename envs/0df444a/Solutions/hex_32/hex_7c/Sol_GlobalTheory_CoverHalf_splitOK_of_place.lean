-- Prove2me | solution 1 for GlobalTheory.CoverHalf.splitOK_of_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:18:02.583988+00:00
-- url     : https://prove2.me/submissions/898e69cc-27c0-4385-9bb4-c84c940f2fb7

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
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
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.FWT Formalism.L2.Pj Formalism.L2.Pj.LPb ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open GlobalTheory GlobalTheory.CoverHalf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.CoverHalf
theorem _root_.solution (PP : Pl D.host.E) {q : ℕ} (hq : q.Prime) (hc : Nat.card (kP PP) = q)
    (hu : (q : 𝓞 D.host.E) ∉ PP.asIdeal ^ 2) (h2 : (2 : 𝓞 D.host.E) ∉ PP.asIdeal) :
    (q : 𝓞 D.host.E) ∈ PP.asIdeal ∧ SplitOK D q := by
  have := Fact.mk hq
  have : Finite (kP PP) := Nat.finite_of_card_ne_zero (hc ▸ hq.ne_zero)
  let _ : Fintype (kP PP) := Fintype.ofFinite _
  have hc' : Fintype.card (kP PP) = q := by rw [← Nat.card_eq_fintype_card, hc]
  let φ : ZMod q ≃+* kP PP := ZMod.ringEquivOfPrime (kP PP) hq hc'
  have hint : ∀ n : ℤ, (n : 𝓞 D.host.E) ∈ PP.asIdeal ↔ (q : ℤ) ∣ n := fun n => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast φ,
      map_eq_zero_iff φ φ.injective]
  have hqm : (q : 𝓞 D.host.E) ∈ PP.asIdeal := by exact_mod_cast (hint q).2 dvd_rfl
  obtain ⟨e, he⟩ := ZMod.intCast_surjective (φ.symm (Ideal.Quotient.mk _ (w0E D)))
  have hw : w0E D - (e : 𝓞 D.host.E) ∈ PP.asIdeal := by
    rw [← Ideal.Quotient.eq, map_intCast, ← map_intCast φ, he, RingEquiv.apply_symm_apply]
  have hsq := w0E_sq D
  have e4 : (4 : ℤ) * (mE D : ℤ) = (D.host.d : ℤ) + 1 := by exact_mod_cast mE_spec D
  have hdv : (q : ℤ) ∣ e ^ 2 - e + mE D := by
    rw [← hint]
    have : ((e ^ 2 - e + mE D : ℤ) : 𝓞 D.host.E) = (w0E D - (e : 𝓞 D.host.E)) * (1 - w0E D - e) := by
      push_cast
      linear_combination hsq
    rw [this]
    exact Ideal.mul_mem_right _ _ hw
  have hnd : ¬ (q : ℤ) ∣ 1 - 2 * e := by
    intro hdiv
    have hd : (D.host.d : ℤ) = 4 * (e ^ 2 - e + mE D) - (1 - 2 * e) ^ 2 := by linear_combination (-1 : ℤ) * e4
    have hpd : (q : ℤ) ∣ D.host.d := by
      rw [hd]; exact dvd_sub (hdv.mul_left 4) (dvd_pow hdiv two_ne_zero)
    have hpeq : q = D.host.d := (Nat.prime_dvd_prime_iff_eq hq D.host.hyp.2.1).1 (Int.natCast_dvd_natCast.1 hpd)
    have hr : rtE D ∈ PP.asIdeal := by
      have h1 := (hint _).2 hdiv
      have : rtE D = 2 * (w0E D - (e : 𝓞 D.host.E)) - ((1 - 2 * e : ℤ) : 𝓞 D.host.E) := by
        push_cast
        linear_combination (-1 : 𝓞 D.host.E) * two_w0E D
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hw) h1
    apply hu
    have : (q : 𝓞 D.host.E) = -(rtE D ^ 2) := by rw [rtE_sq, hpeq, neg_neg]
    rw [this]
    exact neg_mem (Ideal.pow_mem_pow hr 2)
  refine ⟨hqm, hq, ?_, ?_⟩
  · rintro rfl
    exact h2 (by exact_mod_cast hqm)
  · have hmod : (-(D.host.d : ℤ)) % (q : ℤ) = (1 - 2 * e) ^ 2 % (q : ℤ) := by
      refine (Int.modEq_iff_dvd.2 ?_ : Int.ModEq (q : ℤ) _ _)
      have : (1 - 2 * e) ^ 2 - (-(D.host.d : ℤ)) = 4 * (e ^ 2 - e + mE D) := by linear_combination (-1 : ℤ) * e4
      rw [this]
      exact hdv.mul_left 4
    rw [jacobiSym.mod_left' hmod]
    refine jacobiSym.sq_one' ?_
    exact Int.isCoprime_iff_gcd_eq_one.1
      ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hq)).2 hnd).symm
end GlobalTheory.CoverHalf
