-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.kt_mul_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:21:20.120301+00:00
-- url     : https://prove2.me/submissions/a4b69a73-5d22-4284-aa1a-714e5bacea8a

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_43.hex_82.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_smul_center
import Theorems.hex_01.hex_7e.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_act_mul_center
import Theorems.hex_b8.hex_c3.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_J_center
import Theorems.hex_17.hex_1b.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_Te_mul_center

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (hB : B1b) (k : I → ℕ) (a : ι → Gf) (hC : D.Compat k) (γ c : GL (Fin 2) F)
    (hc : c ∈ Subgroup.center (GL (Fin 2) F)) (z : X I) (x : Gf) :
    D.kt k a (γ * c) z x = D.kt k a γ z x := by
  have hJ : D.J k (γ * c) z = D.J k γ z * (D.χ ⟨D.j c, D.cenH c hc⟩ : ℂ) := by
    rw [hC c hc]
    unfold Dat.J
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_mul, hB.1, smul_center D v c hc, J_center D k c hc (z v) v]
  have hne : (D.χ ⟨D.j c, D.cenH c hc⟩ : ℂ) ≠ 0 := Units.ne_zero _
  unfold Dat.kt
  rw [act_mul_center D γ c hc z, Te_mul_center D a γ c hc x, hJ]
  calc (D.χ ⟨D.j c, D.cenH c hc⟩ : ℂ)⁻¹ * D.Te a γ x * (qq k z (D.act γ z) * (D.J k γ z * (D.χ ⟨D.j c, D.cenH c hc⟩ : ℂ)))
      = ((D.χ ⟨D.j c, D.cenH c hc⟩ : ℂ)⁻¹ * (D.χ ⟨D.j c, D.cenH c hc⟩ : ℂ)) * (D.Te a γ x * (qq k z (D.act γ z) * D.J k γ z)) := by
        ring
    _ = D.Te a γ x * (qq k z (D.act γ z) * D.J k γ z) := by rw [inv_mul_cancel₀ hne, one_mul]
end UpperTheory.Esk.KernelTermsInvariantLemmas
