-- Prove2me | Definitions.hex_85.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseFlagBundlePreimageModuli
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseFlagBundlePreimageModuli
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:50:41.668274+00:00
-- url     : https://prove2.me/theorems/85b7c29c-d632-55e0-ad16-5580f01b9e95
-- title:
--   Dense Flag Bundle Preimage Moduli
-- statement:
--   Definitions and structural lemmas for Dense Flag Bundle Preimage Moduli, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseFlagBundlePreimageModuli.lean

import Mathlib
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagMod.FieldFlag
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
end GlobalTheory.FlagMod.FieldFlag


