-- Prove2me | Definitions.hex_f8.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HtTrivAndNefIff
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HtTrivAndNefIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T18:46:01.803461+00:00
-- url     : https://prove2.me/theorems/f8ff9bed-6593-5878-815f-bafd0e6b3186
-- title:
--   Ht Triv And Nef Iff
-- statement:
--   Definitions and structural lemmas for Ht Triv And Nef Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HtTrivAndNefIff.lean

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_dc.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtEqOfResidueFieldHom
import Definitions.hex_25.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumLogEmbeddingAddFinsumLogAdicAbvEqZero
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
namespace GlobalTheory.TrueGeo.TrivNef
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.TrueGeo.TrivNef


