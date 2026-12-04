-- Prove2me | Definitions.hex_5a.hex_58.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTied
-- name    : Formalism_LocalToGlobal_LatticeGeometry_GeoTied
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:11:37.008979+00:00
-- url     : https://prove2.me/theorems/5a585640-e644-5820-b3eb-db1a40c1fa9b
-- title:
--   Geo Tied
-- statement:
--   Definitions and structural lemmas for Geo Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTied.lean

import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField
namespace Formalism.L2.Geo
variable {D : D7}
def GeoTied (X : DivX D) : Prop :=
  ∃ (F : ShimFam D X.geo X.Lev) (ePl : ∀ (p : ℕ) [Fact p.Prime], X.PlP p ≃ PlL D p)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (F.U (datW D F.κg j)).Comp),
    TiedX (jC := F.jC) (ng := F.ng) X F.levPr F.levPr_prime F.κg ePl F.U eC
def GeoTiedM (X : DivX D) : Prop :=
  ∃ (F : ShimFam D X.geo X.Lev) (ePl : ∀ (p : ℕ) [Fact p.Prime], X.PlP p ≃ PlL D p)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (F.U (datW D F.κg j)).Comp),
    TiedX (jC := F.jC) (ng := F.ng) X F.levPr F.levPr_prime F.κg ePl F.U eC ∧
      (∀ w, MumfordU (F.U w)) ∧ (∀ w, CurveHTDom (F.U w))
end Formalism.L2.Geo


