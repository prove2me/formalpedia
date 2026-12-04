-- Prove2me | solution 1 for GlobalTheory.LevelTransport.hasVal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:08:14.808089+00:00
-- url     : https://prove2.me/submissions/dcb06dfd-7af2-43e6-a1ee-283dcd4f381a

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_d2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLevelPointTangentVectorTransportIff
import Theorems.hex_62.hex_8d.Thm_GlobalTheory_LevelTransport_isUnit_wv
import Theorems.hex_ae.hex_ac.Thm_GlobalTheory_LevelTransport_exists_chart_pt
import Theorems.hex_68.hex_9e.Thm_GlobalTheory_LevelTransport_sval_through
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.LevelTransport
variable {X X' Z Z' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {R : Type} [CommRing R]
variable [IsLocalRing R]
variable {w : LB.Iso L' (L.pull F)} {p : Z ⟶ X} {p' : Z' ⟶ X'} {h : Z' ⟶ Z} {k : ℕ} {a : SecP L' p' k} {t : SecP L p k}
namespace GlobalTheory.LevelTransport
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) (hψ : p' ≫ F = h ≫ p)
    (H : ConstFam.SecThrough w (fun _ : Fin 1 => p') (fun _ => p) (fun _ => (k : ℤ)) a t h) (r : Sp R ⟶ Z')
    {τ : L.ι → R} {τ' : L'.ι → R} (hτ : FrmRel w (r ≫ p') τ τ') (c : R) :
    ArcPts.HasVal a r τ' c ↔ ArcPts.HasVal t (r ≫ h) τ c := by
  have e : (r ≫ h) ≫ p = (r ≫ p') ≫ F := by rw [Category.assoc, ← hψ, Category.assoc]
  constructor
  · intro ha j hj
    rw [e] at hj
    obtain ⟨j', hj'⟩ := exists_chart_pt hL' (r ≫ p')
    rw [sval_through hψ H r hj hj', ha j' hj', hτ j j' hj hj']
    ring
  · intro ht j' hj'
    obtain ⟨j, hj⟩ := exists_chart_pt hL ((r ≫ p') ≫ F)
    refine ((isUnit_wv w hj hj').pow k).mul_left_cancel ?_
    rw [← sval_through hψ H r hj hj', ht j (e ▸ hj), hτ j j' hj hj']
    ring
end GlobalTheory.LevelTransport
