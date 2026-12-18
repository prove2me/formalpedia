-- Prove2me | Definitions.hex_9a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBundleDescendsAlongGaloisExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBundleDescendsAlongGaloisExtension
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T03:34:28.5586+00:00
-- url     : https://prove2.me/theorems/9af4796f-cd52-5357-8aa9-9ceba0c4b80d
-- title:
--   Uniformisation Bundle Descends Along Galois Extension
-- statement:
--   Definitions and structural lemmas for Uniformisation Bundle Descends Along Galois Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationBundleDescendsAlongGaloisExtension.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_5c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedGenericFibreDescendsGaloisStatement
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationLineBundleDescendsGaloisStatement
import Definitions.hex_87.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalStructureDescendedLineBundleStatement
import Definitions.hex_69.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricOfGaloisPullbackUniformisationBundleStatement
import Definitions.hex_5a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCubicalBundleOfSymmetricSemiAbelian
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.GaloisPackageDescent
end GlobalTheory.GaloisPackageDescent


