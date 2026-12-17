-- Prove2me | Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMulHodgeFilEqZeroOfDeRhamCoboundary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMulHodgeFilEqZeroOfDeRhamCoboundary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:29:36.20456+00:00
-- url     : https://prove2.me/theorems/9b305479-14ea-5036-888e-4642ea3b0a62
-- title:
--   Sum Mul Hodge Fil Eq Zero Of De Rham Coboundary
-- statement:
--   Definitions and structural lemmas for Sum Mul Hodge Fil Eq Zero Of De Rham Coboundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMulHodgeFilEqZeroOfDeRhamCoboundary.lean

import Mathlib
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_8e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointCochainPullbackBaseChangeCocycleCoboundaryW
import Definitions.hex_10.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeBaseChangeSpecAlgebraProd
import Definitions.hex_b9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangePullSumMulPointValueEq
import Definitions.hex_6e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeRhamFreeHodgeSequenceBaseChange
import Definitions.hex_6f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffPointwiseCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PtExt
end GlobalTheory.PtExt


