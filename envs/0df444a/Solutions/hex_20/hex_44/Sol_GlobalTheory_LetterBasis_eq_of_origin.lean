-- Prove2me | solution 1 for GlobalTheory.LetterBasis.eq_of_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:34.520489+00:00
-- url     : https://prove2.me/submissions/99b88d09-d5b3-4a7f-9e6a-51739d260365

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_SqrtNegDiscMemCoeffField
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_8f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsPullOfIsSmulPt
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfPow
import Definitions.hex_7d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LeftEqOfIsLieCombSingle
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_15.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmLettersIsLieBasisAlongArc
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_2f.hex_e6.Thm_GlobalTheory_TorusModel_isPull_iff
import Theorems.hex_4b.hex_bc.Thm_GlobalTheory_TorusModel_pt_ext
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterBasis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.TorusExt GlobalTheory.FormalPoint GlobalTheory.TorusModel GlobalTheory.ArcQ GlobalTheory.ArcCM GlobalTheory.GrpTangent GlobalTheory.LieEigen
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' T'' : Over (Sp R)}
namespace GlobalTheory.LetterBasis
theorem _root_.solution (hG : GlobalFnsSt) {g g' : GtPt D D.P.A} (hb : g.b = g'.b) {o : GtPt D (𝟙_ _)}
    (h : GtPt.IsPull (1 : 𝟙_ _ ⟶ D.P.A).left g o) (h' : GtPt.IsPull (1 : 𝟙_ _ ⟶ D.P.A).left g' o) : g = g' :=
  pt_ext hb fun χ y J hJ => gen_unique' D.P.isLB (fun _ _ _ => by rw [hb]) D.P.A.hom (1 : 𝟙_ _ ⟶ D.P.A).left
    (Over.w (1 : 𝟙_ _ ⟶ D.P.A)) (hG _ _ D.P.isAb).2 (g.isGen χ) (g'.isGen χ)
    (fun z I hI => (((isPull_iff _ _ _).1 h).2 χ z I hI).symm.trans (((isPull_iff _ _ _).1 h').2 χ z I hI)) _ _ y J hJ
end GlobalTheory.LetterBasis
