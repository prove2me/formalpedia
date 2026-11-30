-- Prove2me | solution 1 for PositivityTheory.Xgf.BaseChangeTangents.prod_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:24:52.743706+00:00
-- url     : https://prove2.me/submissions/6c28e4fe-a7e9-484b-a186-6dd5f111599a

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_44.hex_f4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SpMapMonoOfFraction
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_35.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_pt_smul
import Theorems.hex_2d.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_pt_zero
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
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {R : Type} [CommRing R] {x : Sp R ⟶ S}
namespace PositivityTheory.Xgf.BaseChangeTangents
theorem _root_.solution {E : Type} [AddCommGroup E] [Module R E] (M : LieModel G x E) :
    ∀ {n : ℕ} (c : Fin n → R) (z : Fin n → E),
      (List.ofFn fun i => LieTangent.epsScale x (c i) ≫ M.pt (z i)).prod = M.pt (∑ i, c i • z i)
  | 0, c, z => by simp [LieModel.pt_zero]
  | n + 1, c, z => by
    rw [List.ofFn_succ, List.prod_cons, solution M (fun i => c i.succ) (fun i => z i.succ), Fin.sum_univ_succ, M.add,
      LieModel.pt_smul]
end PositivityTheory.Xgf.BaseChangeTangents
