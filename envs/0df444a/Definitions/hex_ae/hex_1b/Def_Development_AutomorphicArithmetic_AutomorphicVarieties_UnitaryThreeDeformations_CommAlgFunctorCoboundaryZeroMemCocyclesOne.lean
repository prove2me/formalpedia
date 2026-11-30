-- Prove2me | Definitions.hex_ae.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CommAlgFunctorCoboundaryZeroMemCocyclesOne
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CommAlgFunctorCoboundaryZeroMemCocyclesOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:17:09.650464+00:00
-- url     : https://prove2.me/theorems/ae1b8970-4e76-5327-ba31-7c1467da1259
-- title:
--   Comm Alg Functor Coboundary Zero Mem Cocycles One
-- statement:
--   Definitions and structural lemmas for Comm Alg Functor Coboundary Zero Mem Cocycles One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/CommAlgFunctorCoboundaryZeroMemCocyclesOne.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_21.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_MapDiagonalRepMatrixEq
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_0a.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_EntInMulRight
import Definitions.hex_f0.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefNorm
import Definitions.hex_6e.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ZetaReducibleRepEqSubInvAndIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia.Tan
section Main
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
  {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι]
  (F : Frame O G Γ ι)
end Main
end UpperTheory.V.UnitaryThreeInertia.Tan


