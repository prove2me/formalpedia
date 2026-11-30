-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PhPowP.frobPowMv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:13:24.284131+00:00
-- url     : https://prove2.me/submissions/1ee27669-3d06-43a9-8769-4608bba0395d

import Definitions.hex_8f.hex_ca.Def_Formalism_LocalToGlobal_CharacterGerms_CanonicalGaugeFirstPartialLawEq
import Definitions.hex_7e.hex_8a.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffPowCharFrobenius
import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Theorems.hex_21.hex_48.Thm_Formalism_L2_FormalSeriesBounds_PhPowP_frob_sum
import Theorems.hex_11.hex_95.Thm_P2M_Formalism_L2_FormalSeriesBounds_PhPowP_monomial_pow__a8a236245be6
import Theorems.hex_04.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_PhPowP_divL_apply
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_76.hex_84.Thm_Formalism_L2_FormalSeriesBounds_ValuationNonnegativity_frob_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PhPowP
open PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.PhPowP
theorem _root_.solution {σ : Type} (F : MvPowerSeries σ C) (hF : IntS V F) (α : σ →₀ ℕ) :
    V.MM (coeff α (F ^ V.l) - if ∀ t, V.l ∣ α t then coeff (divL V.l α) F ^ V.l else 0) := by
  have hl0 : 0 < V.l := V.l_prime.pos
  obtain ⟨P, hPdef⟩ : ∃ P : MvPowerSeries σ C, P = ∑ β ∈ Finset.Iic α, monomial β (coeff β F) := ⟨_, rfl⟩
  have hmon : ∀ β, IntS V (monomial β (coeff β F)) := fun β μ => by
    rw [coeff_monomial]
    split_ifs
    · exact hF β
    · exact VF.Ge.zero 0
  have e1 : coeff α (F ^ V.l) = coeff α (P ^ V.l) := by
    obtain ⟨R, hR⟩ := sub_dvd_pow_sub_pow F P V.l
    have h0 : coeff α (F ^ V.l - P ^ V.l) = 0 := by
      rw [hR, coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx1 : x.1 ≤ α := by
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
        exact le_self_add
      have hc : coeff x.1 (F - P) = 0 := by
        rw [map_sub, sub_eq_zero, hPdef, map_sum]
        simp only [coeff_monomial]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_Iic.2 hx1)]
      rw [hc, zero_mul]
    rwa [map_sub, sub_eq_zero] at h0
  have e2 := frob_sum (Finset.Iic α) (fun β => monomial β (coeff β F)) hmon α
  have e3 : coeff α (∑ β ∈ Finset.Iic α, (monomial β (coeff β F)) ^ V.l) =
      if ∀ t, V.l ∣ α t then coeff (divL V.l α) F ^ V.l else 0 := by
    rw [map_sum]
    simp only [monomial_pow', coeff_monomial]
    split_ifs with hdiv
    · have hβ : α = V.l • divL V.l α := by
        ext t
        rw [Finsupp.smul_apply, smul_eq_mul, divL_apply, Nat.mul_div_cancel' (hdiv t)]
      rw [Finset.sum_eq_single (divL V.l α)]
      · rw [if_pos hβ]
      · intro b _ hb
        rw [if_neg]
        intro h
        apply hb
        ext t
        have := congrArg (fun f : σ →₀ ℕ => f t) (h.symm.trans hβ)
        simp only [Finsupp.smul_apply, smul_eq_mul] at this
        exact Nat.eq_of_mul_eq_mul_left hl0 this
      · intro h
        exfalso
        apply h
        rw [Finset.mem_Iic, Finsupp.le_def]
        intro t
        rw [divL_apply]
        exact Nat.div_le_self _ _
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]
      intro h
      apply hdiv
      intro t
      rw [h, Finsupp.smul_apply, smul_eq_mul]
      exact Nat.dvd_mul_right _ _
  rw [e1, ← e3, ← map_sub, hPdef]
  exact e2
end Formalism.L2.FormalSeriesBounds.PhPowP
