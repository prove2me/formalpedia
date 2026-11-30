-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.psiM_casimir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:13:24.889961+00:00
-- url     : https://prove2.me/submissions/7a2380c9-641c-452f-8302-860bcb5e44a8

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_db.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiMLocal
import Definitions.hex_04.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasLPsM
import Definitions.hex_32.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChain
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Theorems.hex_d9.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CasG_lhol_clm
import Theorems.hex_97.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CasG_lhol_neg
import Theorems.hex_49.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_S7_casL_psM
import Theorems.hex_15.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_S7_eabV_of_local
import Theorems.hex_ea.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution (T : KType ε (lowK ε lam)) (μ : Fin n → ℤ) (hμ : IsMu lam μ) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : inUJ ε g) : casimirV ε (PsiM T μ) g = ((casVal lam : ℝ) : ℂ) • PsiM T μ g := by
  obtain ⟨U, hUo, hpU, hd, hdL, hcas⟩ := casL_psM T μ lam hμ
  obtain ⟨W, k₀, hWo, hgW, hWU, hloc⟩ := psiM_local T μ hμ U hUo hpU hg
  set Lk := ContinuousLinearMap.mul ℂ (T.V →L[ℂ] T.V) (T.op k₀) with hLk
  have hf : ∀ g' ∈ W, inUJ ε g' → PsiM T μ g' = (Lk ∘ psM T μ) (g'⁻¹ * toMK k₀) :=
    fun g' hg' hgu' => by rw [hloc g' hg' hgu']; rfl
  have hd0 : DifferentiableOn ℂ (Lk ∘ psM T μ) U := Lk.differentiable.comp_differentiableOn hd
  have hinner : ∀ a b : Fin n, ∀ g' ∈ W, inUJ ε g' →
      EabV ε b a (PsiM T μ) g' =
        (fun z => -(Lk (Lhol (Matrix.single b a 1) (psM T μ) z))) (g'⁻¹ * toMK k₀) := by
    intro a b g' hg' hgu'
    rw [eabV_of_local ε hUo hd0 hWo hWU hf b a hg' hgu']
    have hz := (hWU g' hg').2
    rw [show (⇑Lk ∘ psM T μ) = fun w => Lk (psM T μ w) from rfl,
      CasG.lhol_clm Lk (Matrix.single b a 1) (G := psM T μ) (hd.differentiableAt (hUo.mem_nhds hz))]
  have hdi : ∀ a b : Fin n,
      DifferentiableOn ℂ (fun z => -(Lk (Lhol (Matrix.single b a 1) (psM T μ) z))) U :=
    fun a b => (Lk.differentiable.comp_differentiableOn (hdL _)).neg
  have hm := (hWU g hgW).2
  have hterm : ∀ a b : Fin n, EabV ε a b (EabV ε b a (PsiM T μ)) g =
      Lk (Lhol (Matrix.single a b 1) (Lhol (Matrix.single b a 1) (psM T μ)) (g⁻¹ * toMK k₀)) := by
    intro a b
    rw [eabV_of_local ε hUo (hdi a b) hWo hWU (hinner a b) a b hgW hg, CasG.lhol_neg, neg_neg,
      CasG.lhol_clm Lk (Matrix.single a b 1) (G := Lhol (Matrix.single b a 1) (psM T μ))
        ((hdL _).differentiableAt (hUo.mem_nhds hm))]
  unfold casimirV
  simp only [hterm]
  calc ∑ a, ∑ b, Lk (Lhol (Matrix.single a b 1) (Lhol (Matrix.single b a 1) (psM T μ)) (g⁻¹ * toMK k₀))
      = Lk (casL (psM T μ) (g⁻¹ * toMK k₀)) := by simp only [casL, map_sum]
    _ = ((casVal lam : ℝ) : ℂ) • PsiM T μ g := by
      rw [hcas _ hm, map_smul, hf g hgW hg]
      rfl
end ReciprocityTheory.ChartRestriction.DS.S7
