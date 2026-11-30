-- Prove2me | Definitions.hex_43.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EmbeddingXiZeroNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EmbeddingXiZeroNeZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T21:32:14.058509+00:00
-- url     : https://prove2.me/theorems/436b9dbe-2042-5be6-8d99-af7e6074e628
-- title:
--   Embedding Xi Zero Ne Zero
-- statement:
--   Definitions and structural lemmas for Embedding Xi Zero Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EmbeddingXiZeroNeZero.lean

import Mathlib
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_57.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NegIndexTransposeOfHasSignature
import Definitions.hex_6c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ComponentAttainedAtBaseFrame
import Definitions.hex_72.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedPartsStatement
import Definitions.hex_70.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCompletedIsometryInducingHalfLevelAutomorp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct
namespace GlobalTheory.EmbChange
open scoped Matrix
open GlobalTheory.RecDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.EmbChange


