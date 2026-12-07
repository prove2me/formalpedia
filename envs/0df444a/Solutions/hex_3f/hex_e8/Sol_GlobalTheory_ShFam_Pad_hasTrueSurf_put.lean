-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.hasTrueSurf_put
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:47:34.287253+00:00
-- url     : https://prove2.me/submissions/214d8231-6ddf-4b96-9184-fa117fab595f

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_e1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegOfRankPullbackIso
import Definitions.hex_89.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverCompFinite
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Definitions.hex_ea.hex_18.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SecondChernDegreeVanishesTrueSurfaces
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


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
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Limits (pullback)
open GlobalTheory.VB Formalism.BasicNotions
open GlobalTheory.LieVB (omega omegaBase)
open GlobalTheory.Vert (SmallPic smallPicEquiv)
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol IsProjSurface degCh2)
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
variable {D : D7} {X : DivX D}
namespace GlobalTheory.ShFam.Pad
theorem _root_.solution (X : DivX D) : HasTrueSurf (surfSt.put X) := rfl
end GlobalTheory.ShFam.Pad
