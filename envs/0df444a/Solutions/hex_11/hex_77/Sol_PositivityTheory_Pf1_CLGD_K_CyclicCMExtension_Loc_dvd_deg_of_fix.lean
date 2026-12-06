-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc.dvd_deg_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:19:45.771548+00:00
-- url     : https://prove2.me/submissions/ae713f80-8db1-43f9-ad70-7bb5dac1b047

import Mathlib
import Definitions.hex_1a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOneStatement
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroupStatement
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_02.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CyclicCMExtension
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Theorems.hex_0a.hex_12.Thm_GlobalTheory_WeilDeligne_mem_Weil
import Theorems.hex_e7.hex_6a.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_dvd_of_pow_sub_one_dvd
import Theorems.hex_f9.hex_78.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_eq_one_of_val_sub_one_lt
import Theorems.hex_8a.hex_ac.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_natCast_normV_mem
import Theorems.hex_d0.hex_10.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_val_eq_one_of_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CyclicCMExtension PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable [IsAlgClosure E Ω]
theorem solution {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) {m : ℕ}
    (hm : 0 < m) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (normV w ^ m - 1)) (σ : Weil h) (hσ : (σ : G E Ω) ζ = ζ) :
    (m : ℤ) ∣ deg σ := by
  have hq : 1 < normV w := one_lt_normV w
  set q := normV w with hq_def
  set N := q ^ m - 1 with hN_def
  have hqm : 1 < q ^ m := Nat.one_lt_pow hm.ne' hq
  have hN0 : 0 < N := by omega
  have hqv : A.valuation (q : Ω) < 1 := by
    have := (h ((normV w : ℕ) : 𝓞 E)).2 (natCast_normV_mem w)
    simpa using this
  have hNv : A.valuation (N : Ω) = 1 := by
    rw [hN_def, Nat.cast_sub hqm.le, Nat.cast_pow, Nat.cast_one, Valuation.map_sub_eq_of_lt_right, map_one]
    rw [map_pow, map_one]; exact pow_lt_one₀ zero_le hqv hm.ne'
  have hζN : ζ ^ N = 1 := hζ.pow_eq_one
  have hζv : A.valuation ζ = 1 := val_eq_one_of_pow hN0 hζN
  have hcop : Nat.Coprime N q := by
    have hc : Nat.Coprime N (N + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right N)
    have e : N + 1 = q ^ m := by omega
    rw [e] at hc
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self q hm.ne') hc
  have key : ∀ s t : ℕ, s ≤ t → A.valuation (ζ ^ (q ^ s) - ζ ^ (q ^ t)) < 1 → m ∣ t - s := by
    intro s t hst hv
    have hqst : q ^ s ≤ q ^ t := Nat.pow_le_pow_right (by omega) hst
    have hr : (ζ ^ (q ^ t - q ^ s)) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]
    have e : ζ ^ (q ^ s) - ζ ^ (q ^ t) = -(ζ ^ (q ^ s) * (ζ ^ (q ^ t - q ^ s) - 1)) := by
      have : ζ ^ (q ^ t) = ζ ^ (q ^ s) * ζ ^ (q ^ t - q ^ s) := by rw [← pow_add, Nat.add_sub_cancel' hqst]
      rw [this]; ring
    have hr1 : A.valuation (ζ ^ (q ^ t - q ^ s) - 1) < 1 := by
      rw [e, Valuation.map_neg, map_mul, map_pow, hζv, one_pow, one_mul] at hv; exact hv
    have hr' := eq_one_of_val_sub_one_lt hNv hr hr1
    have hdvd : N ∣ q ^ t - q ^ s := (hζ.pow_eq_one_iff_dvd _).1 hr'
    have hsplit : q ^ t - q ^ s = q ^ s * (q ^ (t - s) - 1) := by
      rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hst]
    rw [hsplit] at hdvd
    exact dvd_of_pow_sub_one_dvd hq hm _ ((hcop.pow_right s).dvd_of_dvd_mul_left hdvd)
  obtain ⟨a, b, hab⟩ := (mem_Weil h).1 σ.2
  rw [deg_eq hab]
  have hc := hab.2 ζ (le_of_eq hζv)
  rw [hσ] at hc
  rcases le_total b a with hba | hab'
  · obtain ⟨k, hk⟩ := key b a hba hc
    refine ⟨k, ?_⟩
    have : a = b + m * k := by omega
    rw [this]; push_cast; ring
  · have hc' : A.valuation (ζ ^ (q ^ a) - ζ ^ (q ^ b)) < 1 := by rwa [Valuation.map_sub_swap] at hc
    obtain ⟨k, hk⟩ := key a b hab' hc'
    refine ⟨-k, ?_⟩
    have : b = a + m * k := by omega
    rw [this]; push_cast; ring
