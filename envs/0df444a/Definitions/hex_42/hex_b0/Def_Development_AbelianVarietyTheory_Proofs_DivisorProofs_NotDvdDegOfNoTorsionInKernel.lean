-- Prove2me | Definitions.hex_42.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdDegOfNoTorsionInKernel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdDegOfNoTorsionInKernel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:21:25.195224+00:00
-- url     : https://prove2.me/theorems/42b02d07-4aaf-5c46-9bb8-6b2498aaeb60
-- title:
--   Not Dvd Deg Of No Torsion In Kernel
-- statement:
--   Definitions and structural lemmas for Not Dvd Deg Of No Torsion In Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotDvdDegOfNoTorsionInKernel.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_29.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSurjectiveGeomFibre
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyCompIffAndDegreeMulStatement
import Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrank
import Definitions.hex_1e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyFiniteHomKernelKilledByNat
import Definitions.hex_db.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntCastSmulIsogenyDegree
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqOneOfPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AV.AbVar.DegPrime
end GlobalTheory.AV.AbVar.DegPrime


