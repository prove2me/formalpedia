-- Prove2me | Definitions.hex_b4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelKernelBoundedRepresentableOfCoprime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelKernelBoundedRepresentableOfCoprime
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T06:43:59.432467+00:00
-- url     : https://prove2.me/theorems/b49431c9-7481-5fde-95b2-832d4df92d6a
-- title:
--   Siegel Kernel Bounded Representable Of Coprime
-- statement:
--   Definitions and structural lemmas for Siegel Kernel Bounded Representable Of Coprime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelKernelBoundedRepresentableOfCoprime.lean

import Mathlib
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_8b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinTrickFamilySiegelKernelKilledStatement
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepPrincipalSiegelAdjointOrderActionStatement
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyIdempotentImageOpenLocusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.SiegelTor GlobalTheory.EndLoc
end GlobalTheory.UPel.HT


