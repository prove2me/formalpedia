-- Prove2me | solution 1 for GlobalTheory.IwaIdeals.principal_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:02:55.600044+00:00
-- url     : https://prove2.me/submissions/d1c500ce-b71c-43e8-b09d-9a146520ae00

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Theorems.hex_34.hex_c2.Thm_GlobalTheory_IwaIdeals_exists_gen_mod
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IwaIdeals
variable {D : D7}
namespace GlobalTheory.IwaIdeals
theorem _root_.solution {E : Type} [Field E] [NumberField E] {A : Type} [CommRing A] (inc : E →+* A) (O : Set A) (ε : A)
    (hεε : ε * ε = ε) (hfix : ∀ a ∈ O, ε * a = a) (hadd : ∀ a ∈ O, ∀ b ∈ O, a + b ∈ O) (hmul : ∀ a ∈ O, ∀ b ∈ O, a * b ∈ O)
    (hint : ∀ o : 𝓞 E, inc (o : E) * ε ∈ O) (p : ℤ) (hp : p ≠ 0)
    (hinv : ∀ n : ℤ, p ∣ n - 1 → n ≠ 0 ∧ ∀ a ∈ O, inc (n : E)⁻¹ * a ∈ O)
    (happ : ∀ M : ℕ, 0 < M → ∀ a ∈ O, ∃ (o : 𝓞 E), ∃ t ∈ O, a = inc (o : E) * ε + (M : A) * t)
    (I : AddSubgroup A) (N : ℕ) (hN : 0 < N) (hmod : ∀ o ∈ O, ∀ a ∈ I, o * a ∈ I) (hlow : (N : A) * ε ∈ I)
    (hup : ∀ a ∈ I, (N : A) * a ∈ O) :
    ∃ α β : A, α ∈ I ∧ ε * β = β ∧ α * β = ε ∧ ∀ a, ε * a = a → (a ∈ I ↔ a * β ∈ O) := by
  have hNE : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hi : (N : A) * inc (N : E)⁻¹ = 1 := by
    rw [← map_natCast inc, ← map_mul, mul_inv_cancel₀ hNE, map_one]
  let ι : 𝓞 E →+* A := inc.comp (algebraMap (𝓞 E) E)
  have hι : ∀ o : 𝓞 E, ι o = inc (o : E) := fun _ => rfl
  generalize inc (N : E)⁻¹ = ν at hi
  let J : Ideal (𝓞 E) :=
    { carrier := {o | ι o * (ν * ε) ∈ I}
      zero_mem' := by
        change ι 0 * (ν * ε) ∈ I
        rw [RingHom.map_zero, zero_mul]; exact zero_mem _
      add_mem' := fun {a b} ha hb => by
        change ι (a + b) * (ν * ε) ∈ I
        rw [RingHom.map_add, add_mul]; exact add_mem ha hb
      smul_mem' := fun r o ho => by
        change ι (r * o) * (ν * ε) ∈ I
        have h := hmod _ (hint r) _ ho
        have e : ι (r * o) * (ν * ε) = inc (r : E) * ε * (ι o * (ν * ε)) := by
          rw [RingHom.map_mul, ← hι]
          linear_combination (-(ι r * ι o * ν)) * hεε
        rw [e]; exact h }
  have hJ : ∀ o, o ∈ J ↔ ι o * (ν * ε) ∈ I := fun _ => Iff.rfl
  have hNN : ((N : 𝓞 E) * N) ∈ J := by
    rw [hJ, RingHom.map_mul, map_natCast]
    have e : (N : A) * N * (ν * ε) = N * ε := by linear_combination ((N : A) * ε) * hi
    rw [e]; exact hlow
  have hN' : (N : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hJ0 : J ≠ ⊥ := fun h => mul_ne_zero hN' hN' ((Submodule.mem_bot _).1 (h ▸ hNN))
  obtain ⟨x, hxJ, n, hn, hgen⟩ := exists_gen_mod J hJ0 p hp
  obtain ⟨hn0, hninv⟩ := hinv n hn
  have hx0 : x ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := hgen _ hNN
    rw [mul_zero] at hz
    exact mul_ne_zero (Int.cast_ne_zero.2 hn0) (mul_ne_zero hN' hN') hz
  have hxE : (x : E) ≠ 0 := fun h => hx0 (RingOfIntegers.coe_eq_zero_iff.1 h)
  have hx : ι x * inc (x : E)⁻¹ = 1 := by
    rw [hι, ← map_mul, mul_inv_cancel₀ hxE, map_one]
  have hni : (n : A) * inc (n : E)⁻¹ = 1 := by
    rw [← map_intCast inc, ← map_mul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hn0), map_one]
  generalize inc (x : E)⁻¹ = ξ at hx
  have key : ∀ y ∈ J, ι y * ξ * ε ∈ O := by
    intro y hy
    obtain ⟨z, hz⟩ := hgen y hy
    have h1 := congrArg ι hz
    rw [RingHom.map_mul, RingHom.map_mul, map_intCast] at h1
    have h2 := hninv _ (hint z)
    rw [← hι] at h2
    generalize inc (n : E)⁻¹ = μ at hni h2
    have e : ι y * ξ * ε = μ * (ι z * ε) := by
      linear_combination (-(ι y * ξ * ε)) * hni + (μ * ξ * ε) * h1 + (μ * ι z * ε) * hx
    rw [e]; exact h2
  have hα : ι x * (ν * ε) ∈ I := hxJ
  have hαβ : ι x * (ν * ε) * ((N : A) * ξ * ε) = ε := by
    linear_combination (ι x * ν * N * ξ) * hεε + (ι x * ξ * ε) * hi + ε * hx
  refine ⟨ι x * (ν * ε), (N : A) * ξ * ε, hα, by linear_combination ((N : A) * ξ) * hεε, hαβ, fun a ha => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨o, t, ht, e⟩ := happ (N * N) (Nat.mul_pos hN hN) _ (hup a h)
    rw [← hι, Nat.cast_mul] at e
    have ht' := hfix t ht
    have e1 : a = ι o * (ν * ε) + t * ((N : A) * ε) := by
      linear_combination ν * e - a * hi + ((N : A) * t) * hi - (N : A) * ht'
    have ho : o ∈ J := by
      rw [hJ, eq_sub_of_add_eq e1.symm]
      exact sub_mem h (hmod t ht _ hlow)
    have e2 : a * ((N : A) * ξ * ε) = ι o * ξ * ε + t * (ι ((N : 𝓞 E) * N) * ξ * ε) := by
      rw [RingHom.map_mul, map_natCast]
      linear_combination (ξ * ε) * e + (ι o * ξ) * hεε
    rw [e2]
    exact hadd _ (key o ho) _ (hmul _ ht _ (key _ hNN))
  · have e : a = a * ((N : A) * ξ * ε) * (ι x * (ν * ε)) := by
      linear_combination (-1 : A) * ha - a * hαβ
    rw [e]
    exact hmod _ h _ hα
end GlobalTheory.IwaIdeals
