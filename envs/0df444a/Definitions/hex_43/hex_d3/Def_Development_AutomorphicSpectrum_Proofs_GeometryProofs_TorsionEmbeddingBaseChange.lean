-- Prove2me | Definitions.hex_43.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingBaseChange
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingBaseChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:40:44.868054+00:00
-- url     : https://prove2.me/theorems/43d3cd96-6d38-5031-ac62-2a62f6c9b080
-- title:
--   Torsion Embedding Base Change
-- statement:
--   Definitions and structural lemmas for Torsion Embedding Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionEmbeddingBaseChange.lean

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi


