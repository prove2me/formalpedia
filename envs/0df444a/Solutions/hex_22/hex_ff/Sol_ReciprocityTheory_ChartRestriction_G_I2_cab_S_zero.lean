-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_S_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:35:32.327152+00:00
-- url     : https://prove2.me/submissions/d18ec116-b912-4731-8857-018f57b3e651

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
import Theorems.hex_2d.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_emb_sep
import Theorems.hex_3c.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_conjugate_ne
import Theorems.hex_58.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_actE_inPart
import Theorems.hex_e4.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_Hf_K
import Theorems.hex_ab.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_smul_l
import Theorems.hex_ba.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_swap
import Theorems.hex_6a.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_e_mem
import Theorems.hex_93.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_actE
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (K : Submodule ℝ (Vsp X.dim)) (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
    (hst : ∀ (α : 𝓞 E) a, a ∈ K → act α a ∈ K) (σ : E →+* ℂ) (v : Vsp X.dim) (hv : InPart σ v) :
    Col.S K v = 0 := by
  obtain ⟨α, hα⟩ := cab_emb_sep (σ := σ) (τ := ComplexEmbedding.conjugate σ) (cab_conjugate_ne σ).symm
  set a : E := (α : E) with ha
  set b : E := IsCMField.complexConj E a with hb
  have hba : IsCMField.complexConj E b = a := by simp [hb]
  have hKa : ∀ u ∈ K, actE a u ∈ K := fun u hu => hst α u hu
  have hKb : ∀ u ∈ K, actE b u ∈ K := fun u hu =>
    hst (IsCMField.ringOfIntegersComplexConj E α) u hu
  have hσb : σ b = (starRingEnd ℂ) (σ a) := by
    simp [hb, IsCMField.complexEmbedding_complexConj]

  have hent : ∀ j k, Col.z K j (actE b (Col.e K k)) = Col.z K k (actE a (Col.e K j)) := by
    intro j k
    simp only [Col.z]
    rw [Hf_actE, hba, Col.Hf_swap (actE a (Col.e K j))]
    apply Complex.conj_eq_iff_im.mpr
    exact hK _ (hKa _ (Col.e_mem K j)) _ (Col.e_mem K k)
  have h1 : σ a * Col.S K v =
      ∑ k, ∑ j, Col.z K j (actE b (Col.e K k)) * Col.z K j v * Col.z K k v := by
    have : ∀ k, Col.z K k (actE a v) = ∑ j, Col.z K j (actE b (Col.e K k)) * Col.z K j v := by
      intro k
      simp only [Col.z]
      rw [Hf_actE, ← hb]
      exact cab_Hf_K K hK v _ (hKb _ (Col.e_mem K k))
    have h2 : ∀ k, Col.z K k (actE a v) = σ a * Col.z K k v := by
      intro k; simp only [Col.z]; rw [cab_actE_inPart hv, Col.Hf_smul_l]
    simp only [Col.S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← this k, h2 k]; ring
  have h3 : (starRingEnd ℂ) (σ a) * Col.S K v =
      ∑ j, ∑ k, Col.z K k (actE a (Col.e K j)) * Col.z K k v * Col.z K j v := by
    have : ∀ j, Col.z K j (actE b v) = ∑ k, Col.z K k (actE a (Col.e K j)) * Col.z K k v := by
      intro j
      simp only [Col.z]
      rw [Hf_actE, hba]
      exact cab_Hf_K K hK v _ (hKa _ (Col.e_mem K j))
    have h2 : ∀ j, Col.z K j (actE b v) = (starRingEnd ℂ) (σ a) * Col.z K j v := by
      intro j; simp only [Col.z]; rw [cab_actE_inPart hv, Col.Hf_smul_l, hσb]
    simp only [Col.S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← this j, h2 j]; ring
  have h4 : σ a * Col.S K v = (starRingEnd ℂ) (σ a) * Col.S K v := by
    rw [h1, h3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hent]; ring
  have hne : σ a - (starRingEnd ℂ) (σ a) ≠ 0 := by
    rw [sub_ne_zero]
    simpa [ComplexEmbedding.conjugate_coe_eq] using hα
  have h5 : (σ a - (starRingEnd ℂ) (σ a)) * Col.S K v = 0 := by rw [sub_mul, h4, sub_self]
  exact (mul_eq_zero.mp h5).resolve_left hne
end ReciprocityTheory.ChartRestriction.G.I2
