-- Prove2me | solution 1 for GlobalTheory.SgInfDD.Vinf_dsig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:16.80339+00:00
-- url     : https://prove2.me/submissions/e92d0af4-51cf-4df7-b7a0-ab6b68021dfb

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariant
import Theorems.hex_ae.hex_ef.Thm_GlobalTheory_SgInfDD_dsig_zero
import Theorems.hex_c8.hex_1b.Thm_GlobalTheory_SgInfDD_dsig_add
import Theorems.hex_65.hex_95.Thm_GlobalTheory_SgInfDD_dsig_smul
import Theorems.hex_5b.hex_ca.Thm_GlobalTheory_SgInfDD_Vinf_smooth
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SgInfDD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mat k r → (H →L[ℂ] H)}
namespace GlobalTheory.SgInfDD
theorem _root_.solution (hσ : IsURepOn (GG k r) σ) {w : H} (hw : IsSmoothVec (k := k) (r := r) σ w)
    {Y : Mat k r} (hY : InLieHpk k r Y) : ∀ v ∈ Vinf σ w, dsig σ Y v ∈ Vinf σ w := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Ys, g, hYs, hg, rfl⟩ := hx
    refine Submodule.subset_span ⟨Y :: Ys, g, ?_, hg, rfl⟩
    intro X hX
    rcases List.mem_cons.1 hX with rfl | hX
    · exact hY
    · exact hYs X hX
  | zero => rw [dsig_zero]; exact (Vinf σ w).zero_mem
  | add x y hx hy ihx ihy =>
    rw [dsig_add hσ (Vinf_smooth hσ hw x hx) (Vinf_smooth hσ hw y hy) hY]
    exact (Vinf σ w).add_mem ihx ihy
  | smul a x hx ihx =>
    rw [dsig_smul hσ (Vinf_smooth hσ hw x hx) a hY]
    exact (Vinf σ w).smul_mem a ihx
end GlobalTheory.SgInfDD
