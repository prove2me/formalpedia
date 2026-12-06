-- Prove2me | solution 1 for GlobalTheory.SqZeroPt.CnSurj.Phi_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:59:21.867149+00:00
-- url     : https://prove2.me/submissions/1ab27014-391f-400f-a027-8df63dca1c5e

import Mathlib
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_75.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiInjectiveCriterion
import Theorems.hex_b3.hex_38.Thm_GlobalTheory_SqZeroPt_CnSurj_kappa_smul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqZeroPt GlobalTheory.SqZeroPt.CnSurj
namespace GlobalTheory.SqZeroPt.CnSurj
theorem _root_.solution {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
    [Module Oᵐᵒᵖ M] [IsCentralScalar O M] {A : Over (Sp O)} [GrpObj A]
    (z : TM O M ⟶ A) (h : zeroSec O M ≫ z = η[A]) (c : O) (w : Wmod A) :
    Phi z h (c • w) = c • Phi z h w := by
  have e : toO O (GlobalTheory.LieVB.cst O c) = c := Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of O)) c
  have h1 := map_smul (QCoh.appLinear (GlobalTheory.LieVB.cotMap z h) ⊤) (GlobalTheory.LieVB.cst O c)
    (show Γ(GlobalTheory.LieVB.omega A, ⊤) from w)
  refine (congrArg (kappa O M) h1).trans ((kappa_smul O M _ _).trans ?_)
  rw [e]
  rfl
end GlobalTheory.SqZeroPt.CnSurj
