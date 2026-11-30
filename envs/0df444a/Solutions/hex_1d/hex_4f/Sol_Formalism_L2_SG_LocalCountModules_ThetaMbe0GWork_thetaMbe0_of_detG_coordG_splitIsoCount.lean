-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thetaMbe0_of_detG_coordG_splitIsoCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:41:36.329177+00:00
-- url     : https://prove2.me/submissions/fcfdf0c8-9deb-473f-afad-df3e7a037208

import Definitions.hex_a6.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ZzplusDetUnit
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ThetaMbe0GOf
import Theorems.hex_61.hex_64.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_eq_det
import Theorems.hex_a6.hex_16.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_full
import Theorems.hex_7d.hex_6f.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_succ_unit
import Theorems.hex_2d.hex_1b.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_zero_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (h0 : DetG) (h1 : CoordG) (h2 : SplitIsometryCountIntegral) (M : Model F E) (r n : ℕ) :
    ThetaMbe0 M r n true := by
  intro hmode V _ _ H hn t₁ f₂ f₂' φ φ' hyp hD Z₁ Z₂ e₁ e₂
  obtain ⟨g, hs⟩ := Option.isSome_iff_exists.1 hmode
  have hD2 : H.Dl f₂ f₂' r = 0 := dl_zero_two hyp hD
  have hh1 : ((H.Zhat t₁.f t₁.f').submatrix Fin.castSucc Fin.castSucc).det = 0 := by
    rw [← dl_eq_det]; exact hD
  have hh2 : ((H.Zhat f₂ f₂').submatrix Fin.castSucc Fin.castSucc).det = 0 := by
    rw [← dl_eq_det]; exact hD2
  have hU1 : IsUnit (H.Zhat t₁.f t₁.f').det := by
    have := dl_succ_unit hyp
    rwa [dl_full] at this
  have hU2 : IsUnit (H.Zhat f₂ f₂').det := by
    refine h0 F E M g hs r _ t₁.T t₁.T' hh2 ?_
    rw [← e₂]; exact Z₂.unit
  have hR : ∀ a b, HermSp.ZZplusOf M (H.Zhat f₂ f₂') t₁.T t₁.T' a b ∈ M.R := by
    intro a b
    rw [← e₂]
    exact (Z₂.Z a b).2
  have hsp := hyp.1.1.2.2.2.2.2 g hs
  have hT0 : t₁.T ∈ 𝒪[F] := hyp.1.1.2.1.2.2.2.1
  rw [h1 F E M g hs r n V H hn t₁ f₂ f₂' φ φ' hyp hD (by rw [dl_full]; exact hU2) hR]
  exact h2 F E M g hs r t₁.T t₁.T' hT0 hsp.1 hsp.2.1 _ _ Z₁.Z Z₂.Z e₁ e₂ hU1 hU2 hh1 hh2
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
