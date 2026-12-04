-- Prove2me | solution 1 for GlobalTheory.LamF.IsogSum.comp_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:13:45.36703+00:00
-- url     : https://prove2.me/submissions/b025826e-66c4-41b2-9a44-c285f6a7db08

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_78.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenyRingOfIntegersStatement
import Definitions.hex_3f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsProdPolAVStatement
import Definitions.hex_df.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemePowerStatement
import Definitions.hex_47.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PointsSumsEqProducts
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenySumOfCmHoms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF GlobalTheory.LamF.IsogSum
variable {S : Scheme.{0}}
namespace GlobalTheory.LamF.IsogSum
theorem _root_.solution {T G H : Over S} [GrpObj H] [IsCommMonObj H] {n : ℕ} (x : T ⟶ G)
    (a : Fin n → (G ⟶ H)) : x ≫ ∏ i, a i = ∏ i, x ≫ a i :=
  map_prod (MonoidHom.mk' (fun u : G ⟶ H => x ≫ u) fun _ _ => MonObj.comp_mul _ _ _) a Finset.univ
end GlobalTheory.LamF.IsogSum
