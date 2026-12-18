-- Prove2me | Definitions.hex_b4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentBundlePowerHeckeQuotient
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentBundlePowerHeckeQuotient
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T02:40:22.767576+00:00
-- url     : https://prove2.me/theorems/b448dbd1-1b3c-58fa-9503-06476449c54c
-- title:
--   Exists Descent Bundle Power Hecke Quotient
-- statement:
--   Definitions and structural lemmas for Exists Descent Bundle Power Hecke Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentBundlePowerHeckeQuotient.lean

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_cc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentLinearisedLineBundleGaloisCover
import Definitions.hex_32.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGaloisCoverGrpSchemeSquareProductMapStatement
import Definitions.hex_86.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearisationBirigidifiedPowerIsotropicSecStatement
import Definitions.hex_df.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSectionsLinearSimilitudeMemKernelPolarisatiStatement
import Definitions.hex_c0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSectionsIsotropicCommutatorPairingLinearMapStatement
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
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


