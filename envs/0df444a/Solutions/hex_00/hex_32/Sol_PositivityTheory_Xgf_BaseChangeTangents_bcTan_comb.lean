-- Prove2me | solution 1 for PositivityTheory.Xgf.BaseChangeTangents.bcTan_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:25:53.354736+00:00
-- url     : https://prove2.me/submissions/b7a724f7-0adf-4dee-84b7-35fbe1cd23bf

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_44.hex_f4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SpMapMonoOfFraction
import Theorems.hex_bf.hex_df.Thm_PositivityTheory_Xgf_BaseChangeTangents_bcTan_scale
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.BaseChangeTangents
variable {V K : Type} [CommRing V] [CommRing K] (VK : V →+* K) {G : Over (Sp V)} [GrpObj G] {G' : Over (Sp K)}
  [GrpObj G'] {φ' : G'.left ⟶ G.left} (h : IsGrpPullback G' G (spMap VK) φ')
namespace PositivityTheory.Xgf.BaseChangeTangents
theorem _root_.solution {n : ℕ} (c : Fin n → V) (w : Fin n → (epsAt (𝟙 (Sp V)) ⟶ G)) :
    bcTan VK h (List.ofFn fun i => LieTangent.epsScale _ (c i) ≫ w i).prod =
      (List.ofFn fun i => LieTangent.epsScale _ (VK (c i)) ≫ bcTan VK h (w i)).prod := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    exact bcTan_one VK h
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [bcTan_mul, bcTan_scale, ih (fun i => c i.succ) (fun i => w i.succ)]
end PositivityTheory.Xgf.BaseChangeTangents
