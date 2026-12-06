-- Prove2me | solution 1 for GlobalTheory.HermPlaneCompl.dual_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:46:43.866264+00:00
-- url     : https://prove2.me/submissions/240e5bad-5192-4227-a22a-9b9be37491a4

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_04.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeComapMulVecLinOfLeftInverseMatrix
import Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureComplementHyperbolicPlane
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementDualLattice
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
import Definitions.hex_12.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneCartanInvolution
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
import Theorems.hex_23.hex_ac.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_right
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_9a.hex_3c.Thm_GlobalTheory_AdaptedPlaneDual_form_add_right
import Theorems.hex_b8.hex_ce.Thm_GlobalTheory_AdaptedPlaneDual_form_gram
import Theorems.hex_c6.hex_25.Thm_GlobalTheory_AdaptedPlaneDual_form_smul_right
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SgSpan_form_add_right
import Theorems.hex_04.hex_27.Thm_GlobalTheory_SgSpan_form_smul_right
import Theorems.hex_cb.hex_69.Thm_GlobalTheory_SplitUnitary_form_add_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.HermPlaneCompl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {n n₁ : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
namespace GlobalTheory.HermPlaneCompl
theorem _root_.solution (hX : X.IsHerm σ B r s) (hH : H.IsAdapted σ B X X₁ i₀ i₁) :
    ∀ y, y ∈ X₁.L ↔ ∀ x ∈ X₁.L, IsIntegral ℤ (form σ X₁.J y x) := by
  intro y
  have hg : ∀ a b, form σ X₁.J a b = form σ X.J (H.ι *ᵥ a) (H.ι *ᵥ b) := by
    intro a b
    rw [← hH.gram]
    exact GlobalTheory.AdaptedPlaneDual.form_gram σ X.J H.ι a b
  constructor
  · intro hy x hx
    rw [hg]
    exact (hX.dual (H.ι *ᵥ y)).1 ((hH.low y).1 hy) _ ((hH.low x).1 hx)
  · intro h
    rw [hH.low, hX.dual]
    intro z hz
    obtain ⟨s', t, u, -, -, hu, rfl⟩ := hH.split z hz
    have h0 : form σ X.J (H.ι *ᵥ y) (s' • H.x + H.ι *ᵥ u + t • H.y) = form σ X₁.J y u := by
      rw [GlobalTheory.AdaptedPlaneDual.form_add_right, GlobalTheory.AdaptedPlaneDual.form_add_right,
        GlobalTheory.AdaptedPlaneDual.form_smul_right, GlobalTheory.AdaptedPlaneDual.form_smul_right, (hH.orth y).1, (hH.orth y).2, hg]
      ring
    rw [h0]
    exact h u hu
end GlobalTheory.HermPlaneCompl
