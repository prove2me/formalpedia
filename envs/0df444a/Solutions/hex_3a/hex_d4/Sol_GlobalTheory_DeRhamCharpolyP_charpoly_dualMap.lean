-- Prove2me | solution 1 for GlobalTheory.DeRhamCharpolyP.charpoly_dualMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T04:57:40.18827+00:00
-- url     : https://prove2.me/submissions/9c401c77-6d8f-46d8-86eb-b4a187e3695f

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_87.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_SemiAbelianSchemes
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_ed.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyMapEq
import Definitions.hex_d3.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTowerAndHeightEqTwoDim
import Definitions.hex_d3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankTheoryMu
import Definitions.hex_73.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamVectorExtension
import Definitions.hex_2d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDeRhamHomologyAbelianVarietyCharP
import Theorems.hex_53.hex_33.Thm_GlobalTheory_Diag_charpoly_transpose
import Theorems.hex_e1.hex_01.Thm_GlobalTheory_Diag_toMatrix_transpose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DeRhamCharpolyP
namespace GlobalTheory.DeRhamCharpolyP
theorem _root_.solution {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module.Finite K (Module.Dual K V)] (f : Module.End K V) : (f.dualMap).charpoly = f.charpoly := by
  classical
  rw [← LinearMap.charpoly_toMatrix f (Module.finBasis K V),
    ← LinearMap.charpoly_toMatrix f.dualMap (Module.finBasis K V).dualBasis, ← Matrix.charpoly_transpose,
    LinearMap.dualMap_def, LinearMap.toMatrix_transpose, Matrix.transpose_transpose]
end GlobalTheory.DeRhamCharpolyP
