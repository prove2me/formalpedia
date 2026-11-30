-- Prove2me | Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMapInjectivity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMapInjectivity
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:45:30.829447+00:00
-- url     : https://prove2.me/theorems/21230afc-4647-5a97-b995-083f8a938750
-- title:
--   Local Map Injectivity
-- statement:
--   Definitions and structural lemmas for Local Map Injectivity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMapInjectivity.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_33.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSigmaLiftW
import Definitions.hex_cf.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicTensorNumberFieldIsReduced
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LKMid GlobalTheory.LKTrip GlobalTheory.LKRes
open scoped TensorProduct
namespace GlobalTheory.HTGroupLocInj
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
noncomputable def iotaZ : ℚ_[p] ⊗[ℚ] G.F →ₐ[ℚ_[p]] ℚ_[p] ⊗[ℚ] G.C :=
  Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) (IsScalarTower.toAlgHom ℚ G.F G.C)
end GlobalTheory.HTGroupLocInj


