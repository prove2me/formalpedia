-- Prove2me | solution 1 for GlobalTheory.FieldPull.exists_pushTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:13.126942+00:00
-- url     : https://prove2.me/submissions/ad14a4a1-7014-4805-ac68-b659bdd97f29

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_3a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableClosed
import Definitions.hex_bb.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompRel
import Definitions.hex_4b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValuesStatement
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOverSubfieldStatement
import Definitions.hex_d8.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPairDescentAlgClosedSubfieldStatement
import Definitions.hex_4a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesIsoFieldPullbackStatement
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAddInjective
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableModel
import Theorems.hex_6c.hex_ef.Thm_GlobalTheory_ArcPull_equiv_pullQk
import Theorems.hex_80.hex_6f.Thm_GlobalTheory_ArcPull_pullGt_injective
import Theorems.hex_71.hex_86.Thm_GlobalTheory_ArcPull_pullQk_surjective
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ab.hex_80.Thm_GlobalTheory_QkPullEquiv_qkAct_pullQk_iff
import Theorems.hex_d5.hex_2e.Thm_GlobalTheory_QkPullEquiv_qkAdd_pullQk_iff
import Theorems.hex_8b.hex_12.Thm_GlobalTheory_QkPullEquiv_weilQkIs_pullQk_iff
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.FieldPull
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull GlobalTheory.TorusExt GlobalTheory.QkPullEquiv
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {R K F : Type} [CommRing R] [IsDomain R] [Field K] [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing K) F] {φ : R →+* K}
namespace GlobalTheory.FieldPull
theorem _root_.solution (hG : GlobalFnsSt) {D₀ : DegPre R} {D' : DegPre K} (hD : IsPullDeg φ D₀ D')
    [Module (𝓞 E) D₀.X] [Module (𝓞 E) D'.X]
    {oa : letI := H.starRing; D₀.OAct (𝓞 E)} {oa' : letI := H.starRing; D'.OAct (𝓞 E)}
    (hx : ∀ (a : 𝓞 E) y, hD.xe (a • y) = a • hD.xe y)
    (ho : letI := H.starRing; ∀ a, (oa'.onB.act a).left ≫ proj hD = proj hD ≫ (oa.onB.act a).left)
    (hB : D₀.TauBimult) (hB' : D'.TauBimult) (hF : ArcPull.Compat φ F) (I' : TateIsoQ D D' oa' F) :
    ∃ I : TateIsoQ D D₀ oa F, I.ζ = I'.ζ ∧ ∀ n a, I'.ev n a = pullQk hD hG hF hB hB' (I.ev n a) := by
  let _ := H.starRing
  choose ev hev using fun n a => pullQk_surjective hD hG hF hB hB' (I'.ev n a)
  refine ⟨{ ζ := I'.ζ, ζ_prim := I'.ζ_prim, ζ_pow := I'.ζ_pow, ev := ev, add := fun n hn a b => ?_,
            lin := fun n hn x a => ?_, ker := fun n hn a b => ?_, onto := fun n hn p => ?_,
            tower := fun n m hn hm a => ?_, isom := fun n hn a b => ?_ }, rfl, fun n a => (hev n a).symm⟩
  · rw [qkAdd_pullQk_iff hD hG hF hB hB', hev, hev, hev]; exact I'.add n hn a b
  · rw [qkAct_pullQk_iff hD hG hF hB hB' hx ho, hev, hev]; exact I'.lin n hn x a
  · rw [← equiv_pullQk hD hG hF hB hB', hev, hev]; exact I'.ker n hn a b
  · obtain ⟨a, ha⟩ := I'.onto n hn (pullQk hD hG hF hB hB' p)
    exact ⟨a, by rw [← equiv_pullQk hD hG hF hB hB', hev]; exact ha⟩
  · obtain ⟨q', h₁, h₂, h₃⟩ := I'.tower n m hn hm a
    obtain ⟨q, rfl⟩ := pullQk_surjective hD hG hF hB hB' q'
    rw [← hev] at h₁ h₂ h₃
    refine ⟨q, hD.xe.symm.injective h₁, (isNsmul_iff_eq _ _ _).2 (pullGt_injective hD hG hF ?_),
      (equiv_pullQk hD hG hF hB hB' _ _).1 h₃⟩
    rw [map_nsmul]; exact (isNsmul_iff_eq _ _ _).1 h₂
  · rw [weilQkIs_pullQk_iff hD hG hF hB hB', hev, hev]; exact I'.isom n hn a b
end GlobalTheory.FieldPull
