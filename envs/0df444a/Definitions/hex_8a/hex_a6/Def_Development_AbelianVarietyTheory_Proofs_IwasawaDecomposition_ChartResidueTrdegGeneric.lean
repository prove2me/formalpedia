-- Prove2me | Definitions.hex_8a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartResidueTrdegGeneric
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartResidueTrdegGeneric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:52.756195+00:00
-- url     : https://prove2.me/theorems/8aa67c25-8807-5773-8a78-5bfc0858ee48
-- title:
--   Chart Residue Trdeg Generic
-- statement:
--   Definitions and structural lemmas for Chart Residue Trdeg Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartResidueTrdegGeneric.lean

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
import Definitions.hex_15.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasLocalRingPoints
import Definitions.hex_07.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetUniEqOne
import Definitions.hex_f5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowEquivSigma
import Definitions.hex_68.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsValuationIndependentMaximalStatement
import Definitions.hex_64.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTrdegValuationBoundStatement
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameConjugateFieldsAgreeStatement
import Definitions.hex_b7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicallyIndependentLeTrdegStatement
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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.FlagGen
namespace GlobalTheory.FullFlagDim
end GlobalTheory.FullFlagDim


