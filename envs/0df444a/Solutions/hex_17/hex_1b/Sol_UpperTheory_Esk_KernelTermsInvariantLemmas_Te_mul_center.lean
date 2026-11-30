-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.Te_mul_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:58:06.75321+00:00
-- url     : https://prove2.me/submissions/38a48030-5bee-473f-b53d-316c6421e69a

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_95.hex_72.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_ee_inv_mul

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
theorem _root_.solution (a : ι → Gf) (γ c : GL (Fin 2) F) (hc : c ∈ Subgroup.center (GL (Fin 2) F)) (x : Gf) :
    D.Te a (γ * c) x = (D.χ ⟨D.j c, D.cenH c hc⟩ : ℂ)⁻¹ * D.Te a γ x := by
  unfold Dat.Te
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc' : (D.j c)⁻¹ ∈ Subgroup.center Gf := Subgroup.inv_mem _ (D.cenC c hc)
  rw [Subgroup.mem_center_iff] at hc'
  have e : x⁻¹ * (D.j (γ * c))⁻¹ * x * a i = (D.j c)⁻¹ * (x⁻¹ * (D.j γ)⁻¹ * x * a i) := by
    rw [map_mul, _root_.mul_inv_rev]
    calc x⁻¹ * ((D.j c)⁻¹ * (D.j γ)⁻¹) * x * a i = (x⁻¹ * (D.j c)⁻¹) * ((D.j γ)⁻¹ * x * a i) := by
          simp only [mul_assoc]
      _ = ((D.j c)⁻¹ * x⁻¹) * ((D.j γ)⁻¹ * x * a i) := by rw [hc' x⁻¹]
      _ = (D.j c)⁻¹ * (x⁻¹ * (D.j γ)⁻¹ * x * a i) := by simp only [mul_assoc]
  rw [e]
  exact ee_inv_mul D ⟨D.j c, D.cenH c hc⟩ _
end UpperTheory.Esk.KernelTermsInvariantLemmas
