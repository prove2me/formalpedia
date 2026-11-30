-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.parthasarathy_tensor_matrix_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:23:33.892414+00:00
-- url     : https://prove2.me/submissions/2a88c202-e951-4c34-b0d9-7bf2994b3f6a

import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
import Definitions.hex_7f.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_ParthasarathyTensorMatrix
import Theorems.hex_62.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_HW_product_action_apply
import Theorems.hex_bd.hex_cf.Thm_ReciprocityTheory_ChartRestriction_DS_HW_highest_weight_graph_submodule
import Theorems.hex_90.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kHighest_w
import Theorems.hex_b3.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kRel
import Theorems.hex_be.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kUnit
import Theorems.hex_2d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_w_ne_zero
import Theorems.hex_0d.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_block_weights_integral
import Theorems.hex_d2.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_HW_ext1Dual_conjT
import Theorems.hex_eb.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_HW_ext1Dual_kRel
import Theorems.hex_dc.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_HW_ext1Dual_mulVec_star
import Theorems.hex_98.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_HW_ext1Shift_kHighest
import Theorems.hex_8a.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_HW_ext1Shift_kRel
import Theorems.hex_65.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_HW_ext1Shift_kUnit
import Theorems.hex_97.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists_of_dom
import Theorems.hex_b3.hex_b1.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensor_action_lie_relations
import Theorems.hex_28.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensor_action_single
import Theorems.hex_af.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensor_action_unitary
import Theorems.hex_52.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensor_pure_highest_weight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 Formalism.REAL
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (ε : Fin n → Bool) {M : Type*} [AddCommGroup M] [Module ℂ M]
    {F : Fin n → Fin n → Module.End ℂ M} (hF : Formalism.REAL.KRel ε F)
    {Λ : Fin n → ℝ} {V : Submodule ℂ M} (hV : IsKIrrHW ε F Λ V)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Fin n → Fin n → Matrix ι ι ℂ} (hG : Formalism.REAL.KRel ε G)
    (hGu : ∀ a b, ε a = ε b → G b a = (G a b)ᴴ)
    {ν : Fin n → ℝ} {f : ι → ℂ} (hf0 : f ≠ 0) (hfw : ∀ a, G a a *ᵥ f = ((ν a : ℝ) : ℂ) • f)
    (hfl : ∀ a b, b < a → ε a = ε b → G a b *ᵥ f = 0)
    (hdom : ∀ a b, a < b → ε a = ε b → (Λ + ν) b ≤ (Λ + ν) a) :
    ∃ x : ι → M, (∀ i, x i ∈ V) ∧ x ≠ 0 ∧
      (∀ a i, F a a (x i) + ∑ j, G a a i j • x j = (((Λ + ν) a : ℝ) : ℂ) • x i) ∧
      ∀ a b, a < b → ε a = ε b → ∀ i, F a b (x i) + ∑ j, G a b i j • x j = 0 := by
  classical
  obtain ⟨w, hwV, hw0, hw⟩ := hV.2.2.2
  have : FiniteDimensional ℂ V := hV.1
  have hint := block_weights_integral hF V hV.2.1 hwV hw0 hw hG hf0 hfw hfl
  set μ : Fin n → ℝ := Λ + ν with hμ
  set t : Fin n → ℝ := fun a => Int.fract (μ a) with htdef
  have ht : ∀ a b, ε a = ε b → t a = t b := fun a b h => Int.fract_eq_fract.2 (hint a b h)
  obtain ⟨T⟩ := kType_exists_of_dom ε (fun a => ((⌊μ a⌋ : ℤ) : ℝ)) (fun a => ⟨⌊μ a⌋, rfl⟩)
    (fun a b hab he => by exact_mod_cast Int.floor_le_floor (hdom a b hab he))
  set A := endomorphismFamilyShift (kunits T) t with hAdef
  have hA : KRel ε A := ext1Shift_kRel (KType.kRel T) ht
  have hAu : KUnit ε A := ext1Shift_kUnit (KType.kUnit T) t
  have hp : KHighest ε A μ T.w := by
    have h := ext1Shift_kHighest (t := t) (KType.kHighest_w T)
    have e : (fun a => ((⌊μ a⌋ : ℤ) : ℝ)) + t = μ := by
      funext a
      simp [htdef, Int.floor_add_fract]
    rwa [e] at h
  set D := matrixFamilyDual G with hDdef
  set g : ι → ℂ := star f with hgdef
  have hgw : ∀ a, D a a *ᵥ g = (((-ν) a : ℝ) : ℂ) • g := by
    intro a
    rw [hDdef, hgdef, ext1Dual_mulVec_star hGu rfl, hfw a]
    ext i
    simp
  have hgh : ∀ a b, a < b → ε a = ε b → D a b *ᵥ g = 0 := by
    intro a b hab he
    rw [hDdef, hgdef, ext1Dual_mulVec_star hGu he, hfl b a hab he.symm]
    simp
  set x0 : PiLp 2 (fun _ : ι => T.V) := WithLp.toLp 2 (fun i => g i • T.w) with hx0def
  have hx0 : KHighest ε (tensAct A D) Λ x0 := by
    have h := tensor_pure_highest_weight (ε := ε) (A := A) (D := D) hp hgw hgh
    have e : μ + -ν = Λ := by rw [hμ]; abel
    rwa [e] at h
  have hx00 : x0 ≠ 0 := by
    have hg0 : g ≠ 0 := by
      intro h
      apply hf0
      have : star g = star (0 : ι → ℂ) := by rw [h]
      simpa [hgdef] using this
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hg0
    intro h
    have h1 : x0 i = (0 : PiLp 2 (fun _ : ι => T.V)) i := by rw [h]
    simp only [hx0def, PiLp.toLp_apply, PiLp.zero_apply] at h1
    exact hi ((smul_eq_zero.1 h1).resolve_right (KType.w_ne_zero T))
  have hE : KRel ε (tensAct A D) := tensor_action_lie_relations hA (ext1Dual_kRel hG)
  have hEu : KUnit ε (tensAct A D) := tensor_action_unitary hAu (ext1Dual_conjT hGu)
  obtain ⟨Γ, hΓst, hΓex, hΓ0, hΓV, hx0w⟩ := highest_weight_graph_submodule hE hEu hF hV hx0 hx00 hwV hw0 hw
  have huniq : ∀ y v v', (y, v) ∈ Γ → (y, v') ∈ Γ → v = v' := by
    intro y v v' h1 h2
    have h3 := Γ.sub_mem h1 h2
    have e : (y, v) - (y, v') = ((0 : PiLp 2 (fun _ : ι => T.V)), v - v') := by simp
    rw [e] at h3
    exact sub_eq_zero.1 (hΓ0 _ h3)
  choose xv hxv using hΓex
  set si : ι → PiLp 2 (fun _ : ι => T.V) := fun i => WithLp.toLp 2 (Pi.single i T.w) with hsidef

  have key : ∀ a b, ε a = ε b → ∀ c : ℂ, A a b T.w = c • T.w → ∀ i,
      F a b (xv (si i)) = c • xv (si i) - ∑ j, G a b i j • xv (si j) := by
    intro a b hab c hc i
    have h1 : prodEndomorphismFamily (tensAct A D) F a b (si i, xv (si i)) ∈ Γ := hΓst a b hab _ (hxv _)
    rw [product_action_apply] at h1
    have h2 : c • (si i, xv (si i)) - ∑ j, G a b i j • (si j, xv (si j)) ∈ Γ :=
      Γ.sub_mem (Γ.smul_mem c (hxv _)) (Γ.sum_mem fun j _ => Γ.smul_mem _ (hxv _))
    have e : c • (si i, xv (si i)) - ∑ j, G a b i j • (si j, xv (si j)) =
        (c • si i - ∑ j, G a b i j • si j, c • xv (si i) - ∑ j, G a b i j • xv (si j)) := by
      refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [e] at h2
    have hsi : tensAct A D a b (si i) = c • si i - ∑ j, G a b i j • si j :=
      tensor_action_single A G a b hc i
    rw [hsi] at h1
    exact huniq _ _ _ h1 h2
  refine ⟨fun i => xv (si i), fun i => hΓV _ (hxv _), ?_, ?_, ?_⟩
  · intro h0
    have hs : (x0, ∑ i, g i • xv (si i)) ∈ Γ := by
      have h1 : ∑ i, g i • (si i, xv (si i)) ∈ Γ := Γ.sum_mem fun i _ => Γ.smul_mem _ (hxv _)
      have e : ∑ i, g i • (si i, xv (si i)) = (x0, ∑ i, g i • xv (si i)) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          refine PiLp.ext fun k => ?_
          simp [hsidef, hx0def, Pi.single_apply]
        · rw [Prod.snd_sum]
          rfl
      rwa [e] at h1
    have h2 := huniq _ _ _ hs hx0w
    apply hw0
    rw [← h2]
    have h3 : ∀ i, xv (si i) = 0 := fun i => congrFun h0 i
    simp [h3]
  · intro a i
    have h := key a a rfl (μ a) (hp.1 a) i
    rw [h]
    simp [hμ]
  · intro a b hab he i
    have h := key a b he 0 (by rw [hp.2 a b hab he, zero_smul]) i
    rw [h, zero_smul, zero_sub, neg_add_cancel]
end ReciprocityTheory.ChartRestriction.DS.HW
