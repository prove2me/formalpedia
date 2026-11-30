-- Prove2me | Definitions.hex_b0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharacterEigenProduct
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharacterEigenProduct
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T05:39:25.257953+00:00
-- url     : https://prove2.me/theorems/b0e7ccd6-ba40-5cd3-91bc-dd90f4219a89
-- title:
--   Lp Character Eigen Product
-- statement:
--   Definitions and structural lemmas for Lp Character Eigen Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LpCharacterEigenProduct.lean

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.WeilDeligne.DetSp
open Polynomial TensorProduct Module
variable {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
end GlobalTheory.WeilDeligne.DetSp
namespace GlobalTheory.WeilDeligne
end GlobalTheory.WeilDeligne


