-- Prove2me | Definitions.hex_cc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundlePointCarryingOfLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundlePointCarryingOfLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:50:41.022601+00:00
-- url     : https://prove2.me/theorems/cc2544bb-411e-5be6-8eef-0a6417299556
-- title:
--   Exists Flag Bundle Point Carrying Of Local
-- statement:
--   Definitions and structural lemmas for Exists Flag Bundle Point Carrying Of Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagBundlePointCarryingOfLocal.lean

import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
noncomputable section
namespace GlobalTheory.FlagMod.FieldFlag.Glue
end GlobalTheory.FlagMod.FieldFlag.Glue
noncomputable section
namespace GlobalTheory.FlagMod.FieldFlag.Glue
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.FlagMod.FieldFlag.Glue
namespace GlobalTheory.FlagMod.FieldFlag
end GlobalTheory.FlagMod.FieldFlag


