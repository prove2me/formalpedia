-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.pq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:37:17.554459+00:00
-- url     : https://prove2.me/submissions/1d9a5281-71e2-4f97-8485-a4269261deb2

import Definitions.hex_ef.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HalfRatioLeSegmentBaseOfStd
import Definitions.hex_c1.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_IsTestGTranslate
import Definitions.hex_69.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_DerivSmulConstAll
import Definitions.hex_f6.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CoefficientIntegralPointwise
import Definitions.hex_1a.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HsInnerSmulSmul
import Definitions.hex_b0.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut4
import Definitions.hex_bf.hex_cb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SepMinors
import Theorems.hex_52.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_one_mem_N
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ec.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_inv_inv
import Theorems.hex_e4.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_pi_adj
import Theorems.hex_a2.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_psiD_one
import Theorems.hex_02.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_uw_gv
import Theorems.hex_ab.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_uw_inv_mem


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
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (h0cut : StCut0) (hInv : StInvGroup) (hD1 : StBeEquiv)
    (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hD : IsDiag D) (hX : SqIntG D X)
    (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hγ : IsZFrame k r D.z γ) (C : X.Hs ≃ₗᵢ⋆[ℂ] X.Hs)
    (hC2 : ∀ h ∈ GV k r, ∀ v : X.Hs, C (X.σ h v) = X.σ (th k r γ h)⁻¹ (C v))
    (hI : ∀ a₁ ∈ DDinf D X, ∀ a₂ ∈ DDinf D X, Integrable (beInt D X a₁ a₂) (D.μW.prod D.μN))
    (hIC : ∀ a₁ ∈ DDinf D X, ∀ b₂ ∈ DDinf D X, Integrable (beInt D X (C a₁) b₂) (D.μW.prod D.μN))
    (gi : ∀ a₁ ∈ DDinf D X, ∀ a₂ ∈ DDinf D X, ∀ b₁ ∈ DDinf D X, ∀ b₂ ∈ DDinf D X,
      (ContinuousLinearMap.adjoint (beOp D X b₁ b₂)).comp (beOp D X a₁ a₂) =
        (ContinuousLinearMap.adjoint (beOp D X (C a₁) b₂)).comp (beOp D X (C b₁) a₂))
    {a₁ a₂ b₁ b₂ : X.Hs} (ha₁ : a₁ ∈ DDinf D X) (ha₂ : a₂ ∈ DDinf D X) (hb₁ : b₁ ∈ DDinf D X)
    (hb₂ : b₂ ∈ DDinf D X) {h : Mat k r} (hh : h ∈ UWset k r D.z) :
    (ContinuousLinearMap.adjoint (beOp D X b₁ b₂)).comp ((D.π h).comp (beOp D X a₁ a₂)) =
      (ContinuousLinearMap.adjoint (beOp D X (C a₁) b₂)).comp
        ((D.π (th k r γ h)).comp (beOp D X (C b₁) a₂)) := by
  have hUg : gbar k r γ h ∈ UWset k r D.z := (hInv k r Wp D X hD hX γ hγ).2.2.1 h hh
  have hthU : th k r γ h ∈ UWset k r D.z := uw_inv_mem hUg
  have hthi : (th k r γ h)⁻¹ ∈ UWset k r D.z := uw_inv_mem hthU
  have e1 : beOp D X (X.σ h a₁) a₂ = (D.π h).comp (beOp D X a₁ a₂) := by
    have := (hD1 k r Wp D X hD hX a₁ a₂ (hI a₁ ha₁ a₂ ha₂) h hh 1 one_mem_N).1
    rwa [one_mul, psiD_one, one_smul] at this
  have e4 : beOp D X (X.σ (th k r γ h)⁻¹ (C a₁)) b₂ =
      (D.π (th k r γ h)⁻¹).comp (beOp D X (C a₁) b₂) := by
    have := (hD1 k r Wp D X hD hX (C a₁) b₂ (hIC a₁ ha₁ b₂ hb₂) _ hthi 1 one_mem_N).1
    rwa [one_mul, psiD_one, one_smul] at this
  have hσa : X.σ h a₁ ∈ DDinf D X := h0cut k r Wp D X h (uw_gv hh) a₁ ha₁
  rw [← e1, gi _ hσa _ ha₂ _ hb₁ _ hb₂, hC2 h (uw_gv hh) a₁, e4, ContinuousLinearMap.adjoint_comp,
    pi_adj D hthi, gv_inv_inv (uw_gv hthU), ContinuousLinearMap.comp_assoc]
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
