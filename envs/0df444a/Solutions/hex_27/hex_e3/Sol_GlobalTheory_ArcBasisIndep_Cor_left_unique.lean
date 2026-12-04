-- Prove2me | solution 1 for GlobalTheory.ArcBasisIndep.Cor.left_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:40:53.901473+00:00
-- url     : https://prove2.me/submissions/cfadf35b-dbab-46e1-80da-002b5234d105

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitness
import Theorems.hex_39.hex_41.Thm_GlobalTheory_ConstLie_Tr_cancel
import Theorems.hex_cd.hex_0b.Thm_GlobalTheory_TorusModel_isPull_unique
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcBasisIndep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ConstLie GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel GlobalTheory.ConstFam Formalism.L2.Pj
variable {A : Type} [CommRing A] [IsDomain A] {D₀ D₁ : DegPre A} (p : IsPullDeg (RingHom.id A) D₀ D₁)
variable {p}
namespace GlobalTheory.ArcBasisIndep
namespace Cor
theorem _root_.solution {ν' ξ' : GtPt D₁ (epsR A)} {ν : GtPt D₀ (epsR A)} (h : Cor p ν' ν) (h' : Cor p ξ' ν) :
    ν' = ξ' :=
  (isPull_unique (k := 𝟙 (epsR A)) (Tr.cancel (grp p) p.xe.symm.surjective h h (𝟙 _) (Category.id_comp _))
    (Tr.cancel (grp p) p.xe.symm.surjective h h' (𝟙 _) (Category.id_comp _)))
end Cor
end GlobalTheory.ArcBasisIndep
