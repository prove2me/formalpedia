-- Prove2me | solution 1 for GlobalTheory.RayHoriz.CubeNorm.SymMul.sumU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T06:24:12.881069+00:00
-- url     : https://prove2.me/submissions/54772811-70e9-4fbf-8d19-07c4d92e75f8

import Mathlib
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubeRatio
import Definitions.hex_07.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalFrameThetaRelation
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_09.hex_f4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdJet
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_82.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RigidFrameSymmetricRatioSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.RayHoriz.CubeNorm
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayHoriz GlobalTheory.RayHoriz.CubeNorm GlobalTheory.RayHoriz.CubeNorm.SymMul
variable {S : Type} [CommRing S] {ρ : Type}
variable (m : ℕ)
namespace GlobalTheory.RayHoriz.CubeNorm.SymMul
theorem _root_.solution : (jetSum (Finset.univ : Finset (Fin 2)) : Jet S ρ m →ₐ[S] Jet S (Fin 2 × ρ) m) = GlobalTheory.RayHoriz.jetW (wv 1 1) m := by ((
  refine jet_ext fun r => ?_
  simp only [AlgHom.comp_apply, jetSum, jetIn, jetScale, linK, dneg, GlobalTheory.RayHoriz.jetW, jetMap_mk', AlgHom.id_apply]
  refine congrArg _ ?_
  simp [Finset.sum_insert, Fin.sum_univ_two, Fin.sum_univ_three, wv, subA, subB]
  try ring))
end GlobalTheory.RayHoriz.CubeNorm.SymMul
