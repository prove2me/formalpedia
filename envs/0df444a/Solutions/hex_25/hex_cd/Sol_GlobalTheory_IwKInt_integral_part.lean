-- Prove2me | solution 1 for GlobalTheory.IwKInt.integral_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:16:59.107524+00:00
-- url     : https://prove2.me/submissions/7132832b-c766-460b-8a74-0d1e1c8d3b10

import Mathlib
import Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecomp
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulRight
import Theorems.hex_5f.hex_5b.Thm_GlobalTheory_IwKInt_continuous_modular
import Theorems.hex_65.hex_82.Thm_GlobalTheory_IwKInt_exists_height
import Theorems.hex_40.hex_85.Thm_GlobalTheory_IwKInt_integral_K

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwKInt
open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.IwKInt
theorem _root_.solution (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Q K : Subgroup G}
    (hQ : IsClosed (Q : Set G)) (hK : IsCompact (K : Set G)) (hQK : ∀ g, ∃ q ∈ Q, ∃ k ∈ K, g = q * k)
    [LocallyCompactSpace Q] (π : G →* G) (hπ : Continuous π) (hπQ : ∀ q ∈ Q, π q ∈ Q) (hπK : ∀ k ∈ K, π k ∈ K)
    (hcomm : ∀ x y, Commute ((π x)⁻¹ * x) (π y)) (K' : Subgroup G) (hK' : ∀ k, k ∈ K' ↔ k ∈ K ∧ π k = k)
    (hidem : ∀ x, π (π x) = π x) (κ : Measure K') [κ.IsHaarMeasure] {f : G → ℂ} (hf : Continuous fun x => f (π x))
    (law : ∀ (q : Q) x, f (π q * π x) = ((modularCharacterFun (⟨π q, hπQ q q.2⟩ : Q) : ℝ) : ℂ) * f (π x))
    {g : G} (hg : π g = g) : ∫ k, f (k.1 * g) ∂κ = ∫ k, f k.1 ∂κ := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨h, hc, h0, hq, hk⟩ := exists_height hQ hK hQK modularCharacter continuous_modular
  have h0' : ∀ x, ((h x : ℝ) : ℂ) ≠ 0 := fun x => by exact_mod_cast h0 x
  let F : G → ℂ := fun x => f (π x) * ((h x : ℝ) : ℂ) / ((h (π x) : ℝ) : ℂ)
  have hcc : Continuous fun x => ((h x : ℝ) : ℂ) := Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp hc)
  have hF : Continuous F := (hf.mul hcc).div (hcc.comp hπ) fun x => h0' _
  let κ₀ : Measure K := haar
  have h1 := integral_K μ hQ hK hQK κ₀ hF (fun q x => by
    have e1 := hq q x
    have e2 := hq ⟨π q, hπQ q q.2⟩ (π x)
    have e3 : ((modularCharacterFun (⟨π q, hπQ q q.2⟩ : Q) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (modularCharacterFun_pos _).ne'
    have e4 := h0' (π x)
    simp only [F, map_mul, law, e1, e2, NNReal.coe_mul, Complex.ofReal_mul]
    change _ * _ * (((modularCharacterFun q : ℝ) : ℂ) * _) / (((modularCharacterFun _ : ℝ) : ℂ) * _) = _
    field_simp)
  have hFK : ∀ g, π g = g → ∀ k : K, F (k.1 * g) = f (π k * g) := fun g hg k => by
    have e : k.1 * g = π k * g * ((π k)⁻¹ * k) := by
      conv_rhs => rw [← hg, mul_assoc, ← (hcomm k g).eq, hg]
      group
    have e2 : h (k.1 * g) = h (π (k.1 * g)) := by
      rw [map_mul, hg, e, hk _ _ (mul_mem (inv_mem (hπK _ k.2)) k.2)]
    simp only [F]
    rw [e2, mul_div_assoc, div_self (h0' _), mul_one, map_mul, hg]
  let p : K →* K' := (π.comp K.subtype).codRestrict K' fun k => (hK' _).2 ⟨hπK _ k.2, hidem _⟩
  have hpc : Continuous p := (hπ.comp continuous_subtype_val).subtype_mk _
  have hps : Function.Surjective p := fun k => ⟨⟨k.1, ((hK' _).1 k.2).1⟩, Subtype.ext ((hK' _).1 k.2).2⟩
  haveI : CompactSpace K' := ⟨by rw [← hps.range_eq]; exact isCompact_range hpc⟩
  haveI : SecondCountableTopology K' := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : (map p κ₀).IsHaarMeasure := isHaarMeasure_map_of_isFiniteMeasure κ₀ p hpc hps
  have h2 : ∀ g, π g = g → ∫ k, f (k.1 * g) ∂κ = haarScalarFactor κ (map p κ₀) • ∫ k, F (k.1 * g) ∂κ₀ := fun g hg => by
    conv_lhs => rw [isMulLeftInvariant_eq_smul κ (map p κ₀)]
    rw [integral_smul_nnreal_measure, integral_map hpc.measurable.aemeasurable]
    · simp only [hFK g hg]; rfl
    · refine Continuous.aestronglyMeasurable ?_
      refine (hf.comp (continuous_subtype_val.mul (continuous_const (y := g)))).congr fun k => ?_
      show f (π (k.1 * g)) = f (k.1 * g)
      rw [map_mul, hg, ((hK' _).1 k.2).2]
  have h3 := h2 1 (map_one π)
  simp only [mul_one] at h3
  rw [h2 g hg, h3, h1 g]
end GlobalTheory.IwKInt
