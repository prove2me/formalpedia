-- Prove2me | Definitions.hex_48.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSectionsLinearSimilitudeMemKernelPolarization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSectionsLinearSimilitudeMemKernelPolarization
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:14:21.129365+00:00
-- url     : https://prove2.me/theorems/486c9729-5b44-534c-85b0-c7e30ba6b6a0
-- title:
--   Hecke Sections Linear Similitude Mem Kernel Polarization
-- statement:
--   Definitions and structural lemmas for Hecke Sections Linear Similitude Mem Kernel Polarization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeSectionsLinearSimilitudeMemKernelPolarization.lean

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearIsIsoOfIsProperOfFinitePresentation
import Definitions.hex_32.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TheoremOfCubeAbelianSchemeOverArbitraryBase
import Definitions.hex_72.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeBundleTrivialGeometricFibreStatement
import Definitions.hex_16.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedLineBundleTrivialOfTorsionGeometricFibStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UPel.HT.Hecke.KerPol
open GlobalTheory.UPel.HT.Hecke
end GlobalTheory.UPel.HT.Hecke.KerPol


