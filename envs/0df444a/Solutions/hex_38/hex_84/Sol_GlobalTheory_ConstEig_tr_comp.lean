-- Prove2me | solution 1 for GlobalTheory.ConstEig.tr_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:53:14.367297+00:00
-- url     : https://prove2.me/submissions/90942140-3d73-472e-a817-019e2fb59f69

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentPoint
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_2c.hex_47.Thm_P2M_GlobalTheory_ConstTanRed_comp_gt_T_cc023716ebeb
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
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
open GlobalTheory GlobalTheory.ConstEig
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ConstLie
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {D : DegPre R} {D₀ : DegPre R₀}
  {φ : D.P.A.left ⟶ D₀.P.A.left} {w : LB.Iso D.P.L (D₀.P.L.pull φ)} {e : D₀.X → D.X}
namespace GlobalTheory.ConstEig
theorem _root_.solution {T : Over (Sp R)} {T₀ T₁ : Over (Sp R₀)} {h : T.left ⟶ T₁.left} {g : GtPt D T} {g₀ : GtPt D₀ T₀}
    {g₁ : GtPt D₀ T₁} (H : Tr w e h g g₁) (ρ : T₁ ⟶ T₀) (P : GtPt.IsPull ρ.left g₀ g₁) :
    Tr w e (h ≫ ρ.left) g g₀ := fun x => by
  have hb : ρ ≫ g₀.b = g₁.b := (Over.OverMorphism.ext P.1).symm
  refine ⟨fun k => ?_, fun Z r z J J' hJ hJ' => ?_⟩
  · rw [(H x).1, Category.assoc, ConstTanRed.comp_gtφT D₀ ρ g₀.b g₁.b hb]
  · refine Eq.trans ?_ ((H x).2 Z r z J J' hJ hJ')
    rw [← Category.assoc]
    exact (val_pull hJ _ _ _).symm.trans (val_corr hJ (P.2 x) (r ≫ h)).symm
end GlobalTheory.ConstEig
