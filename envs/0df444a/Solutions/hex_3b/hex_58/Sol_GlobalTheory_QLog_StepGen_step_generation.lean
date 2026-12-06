-- Prove2me | solution 1 for GlobalTheory.QLog.StepGen.step_generation
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:45:16.278672+00:00
-- url     : https://prove2.me/submissions/8ffc5932-0ce8-4ed6-97cf-9d30683d3601

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_2d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPartStatement
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageGenerationStep
import Theorems.hex_e8.hex_42.Thm_GlobalTheory_QLog_StepGen_at2_lin
import Theorems.hex_bb.hex_44.Thm_GlobalTheory_QLog_StepGen_cc_map
import Theorems.hex_0e.hex_30.Thm_GlobalTheory_QLog_StepGen_cc_up
import Theorems.hex_d7.hex_ea.Thm_GlobalTheory_QLog_StepGen_coeff_formalGroupLawCoboundaryTwo_mem_ideal
import Theorems.hex_c3.hex_4c.Thm_GlobalTheory_QLog_StepGen_constantCoeff_formalGroupLawCoboundaryOne
import Theorems.hex_93.hex_63.Thm_GlobalTheory_QLog_StepGen_formalGroupLawCoboundaryTwo_smul_add
import Theorems.hex_86.hex_e2.Thm_GlobalTheory_QLog_StepGen_map_formalGroupLawCoboundaryOne_eq
import Theorems.hex_bd.hex_ab.Thm_GlobalTheory_QLog_StepGen_map_formalGroupLawCoboundaryTwo
import Theorems.hex_23.hex_79.Thm_GlobalTheory_QLog_StepGen_map_swap
import Theorems.hex_88.hex_10.Thm_GlobalTheory_QLog_StepGen_ql_add
import Theorems.hex_3a.hex_42.Thm_GlobalTheory_QLog_StepGen_ql_comb
import Theorems.hex_26.hex_0e.Thm_GlobalTheory_QLog_StepGen_ql_map
import Theorems.hex_ed.hex_6d.Thm_GlobalTheory_QLog_StepGen_swap_mem
import Theorems.hex_60.hex_91.Thm_GlobalTheory_T_divided_in_of_quasi_logarithm
import Theorems.hex_7e.hex_86.Thm_GlobalTheory_T_exists_formalGroupLaw_log_with_linearPart
import Theorems.hex_6a.hex_0c.Thm_GlobalTheory_T_formalGroupLawCoboundary_symmCocycle_mod
import Theorems.hex_42.hex_e3.Thm_GlobalTheory_T_symmetricCocycle_modIdeal_eq_coboundary_quasiLog
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
namespace GlobalTheory
namespace Katz
section Law
variable {R : Type} [CommRing R] {d e : ℕ} {τ : Type}
variable {R : Type} [CommRing R] {d e : ℕ} {τ : Type}
end Law
end Katz
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
namespace GlobalTheory
namespace Katz
section Law
variable {R : Type} [CommRing R] {d e : ℕ} {τ : Type}
variable {R : Type} [CommRing R] {d e : ℕ} {τ : Type}
end Law
end Katz
end GlobalTheory
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.StepGen
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (C : Type) [CommRing C] [Algebra O C], IsFrame p C (RingHom.id O) → ∀ Θ : Q →+* C, (∀ b, Θ (algebraMap B Q b) = algebraMap O C (θ b)) → ∀ (ι : Type) [Fintype ι] (e : ι → MvPowerSeries (Fin d) Q), (∀ i, QL μ ⊤ (e i)) → IsBasis (fun i => map θ (μ i)) (fun i => map Θ (e i)) → ∀ N' N : Ideal B, IsStep p θ N' N → ∀ f, QL μ N f → ∃ (b : ι → B) (s : MvPowerSeries (Fin d) Q), (∀ i, b i ∈ N) ∧ In N s ∧ QL μ N' (f - comb b e - s) := by
  intro p _ B O Q _ _ _ _ θ hF d μ hμ C _ _ hC Θ hΘ ι _ e he hb N' N hS f hf
  obtain ⟨n, a, hap, hN, hna⟩ := hS
  have hc := hμ.const
  have hnN : n ∈ N := hN ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self n)
  have dec : ∀ b ∈ N, ∃ c r, r ∈ N' ∧ b = n * c + r := by
    intro b hb
    rw [hN] at hb
    obtain ⟨r, hr, t, ht, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    exact ⟨c, r, hr, by ring⟩
  have hker : ∀ b, θ b = 0 → b * n ∈ N' := fun b h => (hna b).2 (h ▸ dvd_zero a)
  have hIN : RingHom.ker θ * N ≤ N' := by
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    obtain ⟨c, r, hr, rfl⟩ := dec y hy
    have : x * (n * c + r) = (x * n) * c + x * r := by ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ (hker x hx)) (Ideal.mul_mem_left _ _ hr)

  have h1 : ∀ α, ∃ c r : B, (α = 0 → c = 0) ∧ r ∈ N' ∧
      coeff α (cob1 (up Q μ) f) = algebraMap B Q (n * c + r) := by
    intro α
    by_cases h : α = 0
    · refine ⟨0, 0, fun _ => rfl, zero_mem _, ?_⟩
      rw [h, coeff_zero_eq_constantCoeff_apply, constantCoeff_formalGroupLawCoboundaryOne (cc_up hc) hf.1]
      simp
    · obtain ⟨b, hb, hb'⟩ := hf.2.2 α
      obtain ⟨c, r, hr, rfl⟩ := dec b hb
      exact ⟨c, r, fun h' => (h h').elim, hr, hb'⟩
  choose c₁ r₁ hc0 hr₁ hcr using h1
  let c : MvPowerSeries (Fin d ⊕ Fin d) B := c₁
  let r : MvPowerSeries (Fin d ⊕ Fin d) B := r₁
  have hr : ∀ α, coeff α r ∈ N' := hr₁
  have hcc : constantCoeff c = 0 := hc0 0 rfl
  have hcob : cob1 (up Q μ) f = map (algebraMap B Q) (n • c + r) := by
    ext α
    rw [hcr, coeff_map, map_add (coeff α), coeff_smul]
    rfl
  have h2 : ∀ i, ∃ w t : B, t ∈ N' ∧ lin f i = algebraMap B Q (n * w + t) := by
    intro i
    obtain ⟨b, hb, hb'⟩ := hf.2.1 i
    obtain ⟨c, r, hr, rfl⟩ := dec b hb
    exact ⟨c, r, hr, hb'⟩
  choose w t ht hwt using h2
  obtain ⟨k1, k2⟩ := GlobalTheory.T.formalGroupLawCoboundary_symmCocycle_mod p B O Q θ hF d μ hμ N f (GlobalTheory.T.divided_in_of_quasi_logarithm p B O Q θ hF d μ hμ N f hf)
  have hco : ∀ α, a ∣ coeff α (cob2 (fun i => map θ (μ i)) (map θ c)) := by
    intro α
    rw [← map_formalGroupLawCoboundaryTwo θ hc, coeff_map, ← hna]
    obtain ⟨b, hb, hb'⟩ := k1 α
    rw [hcob] at hb'
    have e1 := map_formalGroupLawCoboundaryTwo (algebraMap B Q) hc (n • c + r)
    change _ = cob2 (up Q μ) _ at e1
    rw [← e1, coeff_map, formalGroupLawCoboundaryTwo_smul_add hc, map_add (coeff α), coeff_smul] at hb'
    have := hF.inj hb'
    have e2 : coeff α (cob2 μ c) * n = b - coeff α (cob2 μ r) := by rw [← this]; ring
    rw [e2]
    exact sub_mem (hIN hb) (coeff_formalGroupLawCoboundaryTwo_mem_ideal hc N' hr α)
  have hsw : ∀ α, a ∣ coeff α (swap (map θ c) - map θ c) := by
    intro α
    rw [← map_swap, ← map_sub, coeff_map, ← hna]
    rw [hcob, ← map_swap] at k2
    have k3 := congrArg (coeff α) k2
    rw [coeff_map, coeff_map] at k3
    have k4 := hF.inj k3
    have e3 : swap (n • c + r) = n • swap c + swap r :=
      at2_lin (fun _ => constantCoeff_X _) (fun _ => constantCoeff_X _) n c r
    rw [e3, map_add, map_add, coeff_smul, coeff_smul] at k4
    have e2 : coeff α (swap c - c) * n = coeff α r - coeff α (swap r) := by
      rw [map_sub]; linear_combination k4
    rw [e2]
    exact sub_mem (hr α) (swap_mem N' hr α)
  have hc' : ∀ i, constantCoeff (map θ (μ i)) = 0 := hμ.law.const
  obtain ⟨g₀, g1, g2, g3⟩ := GlobalTheory.T.symmetricCocycle_modIdeal_eq_coboundary_quasiLog p O C hC d _ hμ.law a hap (map θ c) (cc_map θ hcc) hco hsw
  obtain ⟨l, l1, l2, l3⟩ := GlobalTheory.T.exists_formalGroupLaw_log_with_linearPart p O C hC d _ hμ.law (fun i => θ (w i))
  have hl : QL (fun i => map θ (μ i)) ⊤ l :=
    ⟨l1, fun i => ⟨_, trivial, l2 i⟩, fun α => ⟨0, trivial, by rw [l3]; simp⟩⟩
  have hg := ql_add hc' g1 hl
  obtain ⟨β, hβ, -⟩ := hb.2 _ hg
  have h3 : ∀ α, ∃ s : B, (α = 0 → s = 0) ∧
      coeff α (g₀ + l - comb β fun i => map Θ (e i)) = algebraMap O C (θ s) := by
    intro α
    by_cases h : α = 0
    · refine ⟨0, fun _ => rfl, ?_⟩
      rw [h, coeff_zero_eq_constantCoeff_apply, map_sub, hg.1, (ql_comb hc' β hb.1).1]
      simp
    · obtain ⟨b, -, hb'⟩ := hβ α
      obtain ⟨s, rfl⟩ := hF.surj b
      exact ⟨s, fun h' => (h h').elim, hb'⟩
  choose s₁ hs0 hs₁ using h3
  let s : MvPowerSeries (Fin d) B := s₁
  have hsc : constantCoeff s = 0 := hs0 0 rfl
  choose γ hγ using fun i => hF.surj (β i)
  have hh : QL μ ⊤ (comb γ e + map (algebraMap B Q) s) :=
    ql_add hc (ql_comb hc γ he) (ql_map hc hsc)
  have hΘh : map Θ (comb γ e + map (algebraMap B Q) s) = g₀ + l := by
    ext α
    have := hs₁ α
    rw [map_sub, sub_eq_iff_eq_add] at this
    rw [this, coeff_map, map_add (coeff α), map_add Θ, coeff_map, hΘ, add_comm]
    congr 1
    unfold comb
    simp only [map_sum, coeff_smul, map_mul, hΘ, hγ, coeff_map]
  have hup : (fun i => map Θ (up Q μ i)) = up C fun i => map θ (μ i) := by
    funext i
    ext α
    simp only [up, coeff_map, hΘ]
  have hdiff : f - comb (fun i => n * γ i) e - map (algebraMap B Q) (n • s) =
      f + (-algebraMap B Q n) • (comb γ e + map (algebraMap B Q) s) := by
    ext α
    unfold comb
    simp only [map_sub, map_add, map_sum, coeff_smul, coeff_map, map_mul, mul_add, Finset.mul_sum,
      neg_mul, mul_assoc, Finset.sum_neg_distrib]
    ring
  refine ⟨fun i => n * γ i, map (algebraMap B Q) (n • s), fun i => Ideal.mul_mem_right _ _ hnN,
    fun α => ⟨n * coeff α s, Ideal.mul_mem_right _ _ hnN, by rw [coeff_map, coeff_smul]⟩, ?_⟩
  rw [hdiff]
  generalize comb γ e + map (algebraMap B Q) s = h at hh hΘh
  refine ⟨by rw [map_add, constantCoeff_smul, hf.1, hh.1]; simp, fun i => ?_, fun α => ?_⟩
  · obtain ⟨u, -, hu⟩ := hh.2.1 i
    have e1 : algebraMap O C (θ u) = algebraMap O C (θ (w i)) := by
      rw [← hΘ, ← hu, ← l2]
      have e2 : Θ (lin h i) = lin (map Θ h) i := (coeff_map _ _ _).symm
      have e3 : lin (g₀ + l) i = lin g₀ i + lin l i := map_add _ _ _
      rw [e2, hΘh, e3, g2]
      simp
    have e4 : θ (w i - u) = 0 := by rw [map_sub, hC.inj e1, sub_self]
    refine ⟨(w i - u) * n + t i, add_mem (hker _ e4) (ht i), ?_⟩
    have e5 : lin (f + (-algebraMap B Q n) • h) i = lin f i + (-algebraMap B Q n) * lin h i := by
      unfold lin
      rw [map_add, coeff_smul]
    rw [e5, hwt, hu]
    simp only [map_add, map_mul, map_sub]
    ring
  · obtain ⟨u, -, hu⟩ := hh.2.2 α
    obtain ⟨v, hv, hv'⟩ := g3 α
    rw [map_sub, coeff_map, coeff_map, sub_eq_iff_eq_add] at hv'
    have e1 : algebraMap O C (θ u) = algebraMap O C (v + θ (coeff α c)) := by
      rw [← hΘ, ← hu, ← coeff_map, map_formalGroupLawCoboundaryOne_eq Θ (cc_up hc), hup, hΘh, formalCoboundary_add (cc_up hc'), l3,
        add_zero, hv', map_add]
    have e4 : a ∣ θ (coeff α c - u) := by
      rw [map_sub, hC.inj e1]
      simpa using Ideal.mem_span_singleton.1 hv
    refine ⟨(coeff α c - u) * n + coeff α r, add_mem ((hna _).2 e4) (hr α), ?_⟩
    rw [formalCoboundary_add (cc_up hc), formalCoboundary_smul (cc_up hc), map_add, coeff_smul, hu, hcob, coeff_map,
      map_add (coeff α), coeff_smul]
    simp only [map_add, map_mul, map_sub]
    ring
