-- Prove2me | solution 1 for GlobalTheory.ArcPull.isPullGtF_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:39.667407+00:00
-- url     : https://prove2.me/submissions/01cc5e70-2ecb-40a9-a01c-7d42751b29c6

import Mathlib
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable (hG : GlobalFnsSt) (hF : Compat φ F)
namespace GlobalTheory.ArcPull
theorem _root_.solution {F' : Type} [Field F'] [Algebra (FractionRing R) F'] [Algebra (FractionRing R') F']
    (hF' : Compat φ F') (f : F →+* F') (hf' : f.comp (algebraMap (FractionRing R') F) = algebraMap (FractionRing R') F')
    {k : ℕ} {p : QkPt D F k} {p' : QkPt D' F k} {q : QkPt D F' k} {q' : QkPt D' F' k} (h : IsPullGtF φ hD F p.g p'.g)
    (hq : QkExt f p q) (hq' : QkExt f p' q') : IsPullGtF φ hD F' q.g q'.g := by
  refine isPullGtF_of_val hD hF' ?_ fun χ y J J' hJ hJ' => ?_
  · rw [hq'.2.1, hq.2.1, Category.assoc]
    exact congrArg (_ ≫ ·) h.1
  · have e := pullGt_val hD h χ (spMap f) hJ hJ'
    have e₁ := (val_corr hJ (hq.2.2 (hD.xe χ)) (𝟙 _)).trans (val_pull hJ _ _ _)
    have e₂ := (val_corr hJ' (hq'.2.2 χ) (𝟙 _)).trans (val_pull hJ' _ _ _)
    rw [Category.id_comp] at e₁ e₂
    have b : q'.g.b = extMap f hf' ≫ p'.g.b := Over.OverMorphism.ext hq'.2.1
    have a₁ : (cP D' _ χ * q'.g.b).left = spMap f ≫ (cP D' _ χ * p'.g.b).left := by
      rw [b, ← comp_cP D' (extMap f hf'), ← MonObj.comp_mul]; rfl
    have a₂ : (cP D' (TF (R := R') F') χ).left = spMap f ≫ (cP D' (TF (R := R') F) χ).left := by
      rw [← comp_cP D' (extMap f hf')]; rfl
    have a₃ : (1 : TF (R := R') F' ⟶ D'.P.A).left = spMap f ≫ (1 : TF (R := R') F ⟶ D'.P.A).left := by
      rw [← MonObj.comp_one (extMap f hf')]; rfl
    refine e₁.trans (e.trans (congrArg₂ (· * ·) ?_ e₂.symm))
    rw [a₁, a₂, a₃, hq'.2.1]
end GlobalTheory.ArcPull
