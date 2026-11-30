-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.absMain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:38:01.389281+00:00
-- url     : https://prove2.me/submissions/463c3b08-f19d-4c62-9d22-97a9b6df0d08

import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine
import Definitions.hex_6d.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_AbsMain
import Theorems.hex_78.hex_18.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_avg_cpt
import Theorems.hex_67.hex_c6.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_cont_cpt
import Theorems.hex_31.hex_8f.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_swap_sec
import Theorems.hex_2c.hex_0a.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_zero_cpt
import Theorems.hex_0f.hex_ff.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_zero_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
theorem _root_.solution {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [IsFiniteMeasure ν] (Kc U : Subgroup G) [CompactSpace Kc] [CompactSpace U]
    (hUK : U ≤ Kc) (κ : Measure Kc) [κ.IsHaarMeasure] (lam : Measure U) [IsProbabilityMeasure lam]
    (l : M → G) (hl : Continuous l) (a : ℝ → G) (ha : Continuous a) (F : M → ℂ) (hF : Continuous F) (W : G → ℂ) (hW : Continuous W)
    (hb : ∀ C : Set G, IsCompact C → ∃ B : ℝ, ∀ m, ∀ g ∈ C, ‖F m‖ * ‖W (l m * g)‖ ≤ B) (x : U → M) (hx : Continuous x)
    (key : ∀ (u : U) m t k, W (l m * (a t * k)) = W (l (m * x u) * (a t * ((u : G)⁻¹ * k))))
    (I : G → ℂ) (hI : ∀ g, I g = ∫ m, conj (F m) * W (l m * g) ∂ν) (hIc : Continuous I)
    (htr : ∀ g y, ∫ m, conj (F (m * y)) * W (l (m * y) * g) ∂ν = I g) (t₀ : ℝ) (f : G → ℂ)
    (hv : ∀ m (k : Kc), f (l m * k) = ∫ u : U, F (m * x u) * I (a t₀ * ((u : G)⁻¹ * k)) ∂lam)
    (h0 : ∀ β : ℝ → ℂ, Continuous β → HasCompactSupport β →
      ∫ t, ∫ k : Kc, ∫ m, conj (β t * Complex.exp ((2 * t : ℝ) : ℂ) * f (l m * k)) * W (l m * (a t * k)) ∂ν ∂κ
        ∂(volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (Real.exp (-4 * t))) = 0) (k₀ : Kc) : I (a t₀ * k₀) = 0 := by
  haveI : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : SecondCountableTopology Kc := TopologicalSpace.Subtype.secondCountableTopology _
  have hK : IsCompact (Kc : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have inner : ∀ (t : ℝ) (k : Kc), ∫ m, conj (f (l m * k)) * W (l m * (a t * k)) ∂ν =
      ∫ u : U, conj (I (a t₀ * ((u : G)⁻¹ * k))) * I (a t * ((u : G)⁻¹ * k)) ∂lam := by
    intro t k
    obtain ⟨B, hB⟩ := hb _ (hK.image (continuous_const_mul (a t)))
    simp only [hv]
    rw [swap_sec ν lam (fun z : M × U => F (z.1 * x z.2)) (fun u => I (a t₀ * ((u : G)⁻¹ * k))) (fun m => W (l m * (a t * k)))
      (by fun_prop) (by fun_prop) (by fun_prop) B fun m u => by
        rw [key u]
        exact hB _ _ ⟨_, mul_mem (inv_mem (hUK u.2)) k.2, rfl⟩]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only
    rw [← htr (a t * ((u : G)⁻¹ * k)) (x u)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun m => by simp only [← key u])
  refine zero_cpt κ (h := fun k : Kc => I (a t₀ * k)) (by fun_prop) (zero_line (fun t => ∫ k : Kc, conj (I (a t₀ * k)) * I (a t * k) ∂κ)
    (cont_cpt κ (h := fun z : ℝ × Kc => conj (I (a t₀ * z.2)) * I (a z.1 * z.2)) (by fun_prop)) (fun β hβ hβc => ?_) t₀) k₀
  rw [← h0 β hβ hβc]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [← avg_cpt U _ hUK lam κ (fun g => conj (I (a t₀ * g)) * I (a t * g)) (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only
  rw [← inner t k, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  simp only [map_mul, mul_assoc]
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
