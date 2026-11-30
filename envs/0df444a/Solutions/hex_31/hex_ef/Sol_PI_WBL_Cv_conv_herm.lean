-- Prove2me | solution 1 for PI.WBL.Cv.conv_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:58.909731+00:00
-- url     : https://prove2.me/submissions/a1a5c5f7-8d32-4c04-a6c6-dfeba7f42265

import Definitions.hex_a1.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_OpNormLeOneOfIso
import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Theorems.hex_44.hex_1d.Thm_PI_WBL_Cv_beF_tInv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_c3.hex_5c.Thm_PI_WBL_Cv_conv_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H))
    (hG : GrpF k r z) (hσ : SigU σ) (hπ : PiU z π) (hψ : PsiF k r z c) (hM : MeasF z π μW μN)
    (hD : DecayAt μW μN σ) :
    ∀ w ∈ smoothVecs (k := k) (r := r) σ, ∀ v ∈ smoothVecs (k := k) (r := r) σ,
      IsKFinHpk (k := k) (r := r) σ w → IsKFinHpk (k := k) (r := r) σ v →
      ContinuousLinearMap.adjoint (be z c π μW μN σ w v) = be z c π μW μN σ v w := by
  intro w hw v hv hwK hvK
  have hint := conv_int z c π μW μN σ hG hπ hM hD v hv w hwK
  obtain ⟨hae, -, hinvmp, -⟩ := hM
  have hchg : ∫ p, beF z c π σ v w (tInv p) ∂(μW.prod μN) = ∫ p, beF z c π σ v w p ∂(μW.prod μN) := by
    have e := integral_map (μ := μW.prod μN) (f := beF z c π σ v w) hinvmp.measurable.aemeasurable
      (by rw [hinvmp.map_eq]; exact hint.aestronglyMeasurable)
    rw [hinvmp.map_eq] at e
    exact e.symm
  have h1 : ContinuousLinearMap.adjoint (∫ p, beF z c π σ w v p ∂(μW.prod μN)) =
      ∫ p, ContinuousLinearMap.adjoint (beF z c π σ w v p) ∂(μW.prod μN) :=
    ((adjR Wp).integral_comp_comm _).symm
  unfold be
  rw [h1, ← hchg]
  apply integral_congr_ae
  filter_upwards [hae] with p hp
  exact (beF_tInv z c π σ hG hσ hπ hψ w v p hp).symm
end PI.WBL.Cv
