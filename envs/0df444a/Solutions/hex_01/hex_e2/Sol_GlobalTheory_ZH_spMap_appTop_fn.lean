-- Prove2me | solution 1 for GlobalTheory.ZH.spMap_appTop_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:56:06.21652+00:00
-- url     : https://prove2.me/submissions/6ddf971b-cf24-466a-9963-b777a2004504

import Mathlib
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelLabelledTorsionPoints
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeilPairingLabelledTorsionUniformTestStatement
import Definitions.hex_03.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIsoStatement
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.UT
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ThetaPtMove GlobalTheory.ThetaGeom
namespace GlobalTheory.ZH
theorem _root_.solution {R F : Type} [CommRing R] [CommRing F] (y : R →+* F) (a : R) :
    (spMap y).appTop.hom (fn a) = (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (y a) :=
  (congrArg (fun q => q.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom y))).symm
end GlobalTheory.ZH
