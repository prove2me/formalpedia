-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thetaMbe0G_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:53:43.010135+00:00
-- url     : https://prove2.me/submissions/44ad9658-31bd-4022-a8ca-a0f1d61169b0

import Definitions.hex_8d.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ThetaGC
import Definitions.hex_e7.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_Development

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
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (h0 : DetG) (h1 : CoordG) (h2 : SplitIsometryCountVanishes) (M : Model F E) (r n : ℕ) :
    ThetaMbe0 M r n true := by
  intro hmode V _ _ H hn t₁ f₂ f₂' φ φ' hyp hDl Z₁ Z₂ hZ₁ hZ₂
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hmode
  have hminor : ∀ f f' : Fin (r + 1) → V,
      ((H.Zhat f f').submatrix Fin.castSucc Fin.castSucc).det = H.Dl f f' r := by
    intro f f'
    unfold HermSp.Dl
    rw [dif_pos (Nat.le_succ r)]
    rfl
  have hfull : ∀ f f' : Fin (r + 1) → V, H.Dl f f' (r + 1) = (H.Zhat f f').det := by
    intro f f'
    unfold HermSp.Dl
    rw [dif_pos le_rfl]
    rfl
  have hyp' := hyp
  obtain ⟨⟨hterm, _⟩, _, _, hid, _, _⟩ := hyp'
  obtain ⟨_, _, _, hD1, _, hsp⟩ := hterm
  obtain ⟨hTu, hTT, _⟩ := hsp g hg
  have hrel : H.Dl t₁.f t₁.f' r * H.Dl f₂ f₂' (r + 1) = H.Dl f₂ f₂' r * H.Dl t₁.f t₁.f' (r + 1) :=
    hid.2.2.2.2.2
  rw [hDl, zero_mul] at hrel
  have hD2r : H.Dl f₂ f₂' r = 0 := hD1.mul_left_eq_zero.mp hrel.symm
  have hZ₁' : Z₁.Z.map M.R.subtype = HermSp.ZZplusOf M (H.Zhat t₁.f t₁.f') t₁.T t₁.T' := hZ₁
  have hU₂ : IsUnit (HermSp.ZZplusOf M (H.Zhat f₂ f₂') t₁.T t₁.T').det := hZ₂ ▸ Z₂.unit
  have hm₁ : ((H.Zhat t₁.f t₁.f').submatrix Fin.castSucc Fin.castSucc).det = 0 := by
    rw [hminor]; exact hDl
  have hm₂ : ((H.Zhat f₂ f₂').submatrix Fin.castSucc Fin.castSucc).det = 0 := by
    rw [hminor]; exact hD2r
  have hd₁ : IsUnit (H.Zhat t₁.f t₁.f').det := by rw [← hfull]; exact hD1
  have hd₂ : IsUnit (H.Zhat f₂ f₂').det := h0 F E M g hg r _ t₁.T t₁.T' hm₂ hU₂
  have hR : ∀ a b, HermSp.ZZplusOf M (H.Zhat f₂ f₂') t₁.T t₁.T' a b ∈ M.R := by
    intro a b
    rw [← hZ₂]
    exact (Z₂.Z a b).2
  have hc := h1 F E M g hg r n V H hn t₁ f₂ f₂' φ φ' hyp hDl (by rw [hfull]; exact hd₂) hR
  rw [hc]
  exact h2 F E M g hg r t₁.T t₁.T' hTu hTT _ _ Z₁.Z Z₂.Z hZ₁' hZ₂ hd₁ hd₂ hm₁ hm₂
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
