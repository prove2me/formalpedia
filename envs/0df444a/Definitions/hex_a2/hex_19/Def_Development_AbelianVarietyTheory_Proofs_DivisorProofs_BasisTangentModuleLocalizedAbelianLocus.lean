-- Prove2me | Definitions.hex_a2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisTangentModuleLocalizedAbelianLocus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisTangentModuleLocalizedAbelianLocus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:50:17.431598+00:00
-- url     : https://prove2.me/theorems/a219c97f-3fb0-5546-9256-4fac13782aa9
-- title:
--   Basis Tangent Module Localized Abelian Locus
-- statement:
--   Definitions and structural lemmas for Basis Tangent Module Localized Abelian Locus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BasisTangentModuleLocalizedAbelianLocus.lean

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerAbelianLocusChartRing
import Definitions.hex_d6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerAffineOpenAbelianPullback
import Definitions.hex_f6.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisMovesAlongSemiAbelianTripleMap
import Definitions.hex_0b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianTripleMapIsOpenImmersionOpensRange
import Definitions.hex_b1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentTranslateLiftsSemiAbelianTripleMap
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionEqBasePoint
import Definitions.hex_8b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPullbackLineBundleTransitionEqAppLE
import Definitions.hex_98.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTripleAbelianLocusProperRelAmple
import Definitions.hex_ad.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleEqCoboundaryAddLogDerivativesAffineStatement
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallField
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CechAff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.CechAff
namespace GlobalTheory.CechAff
end GlobalTheory.CechAff
namespace GlobalTheory.CechAff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.CechAff
namespace GlobalTheory.CechAff
end GlobalTheory.CechAff


