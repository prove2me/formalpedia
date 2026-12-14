-- Prove2me | Definitions.hex_e6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorEqZeroOfRestrictAffineInf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorEqZeroOfRestrictAffineInf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:39:27.236225+00:00
-- url     : https://prove2.me/theorems/e67d3b2c-fc5a-59c4-b8bd-02753c36c40f
-- title:
--   RTensor Eq Zero Of Restrict Affine Inf
-- statement:
--   Definitions and structural lemmas for RTensor Eq Zero Of Restrict Affine Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RTensorEqZeroOfRestrictAffineInf.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_7e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRationalInjectivityStatement
import Definitions.hex_ed.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAffineOpenUnitsStatement
import Definitions.hex_5a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalFibresCharUnitStatement
import Definitions.hex_14.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalTensorVanishingLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RealMult
end GlobalTheory.RealMult


