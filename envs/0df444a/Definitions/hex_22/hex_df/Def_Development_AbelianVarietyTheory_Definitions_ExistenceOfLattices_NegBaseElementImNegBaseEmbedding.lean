-- Prove2me | Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NegBaseElementImNegBaseEmbedding
-- name    : Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NegBaseElementImNegBaseEmbedding
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:34:31.721268+00:00
-- url     : https://prove2.me/theorems/22dfba8a-84c9-582e-bdc4-58374a0782e7
-- title:
--   Neg Base Element Im Neg Base Embedding
-- statement:
--   Definitions and structural lemmas for Neg Base Element Im Neg Base Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/NegBaseElementImNegBaseEmbedding.lean

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RecDictModel
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.RecDict
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {r : ℕ}
variable {σ' : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (D.host.E →+* ℂ)} {F : FamilyUnif Xo σ' ty}
end GlobalTheory.RecDictModel


