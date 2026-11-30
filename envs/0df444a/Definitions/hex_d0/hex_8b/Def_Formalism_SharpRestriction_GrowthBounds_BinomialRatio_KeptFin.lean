-- Prove2me | Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:42:30.04531+00:00
-- url     : https://prove2.me/theorems/d08bd0ab-df1c-4acd-9cee-294e5e04cdc0
-- title:
--   Kept Fin
-- statement:
--   Definitions and structural lemmas for Kept Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KeptFin.lean

import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
def kfTuple {s r : ℕ} (b : SegBlock s r) :
    (Fin s → Fin (r + 1) → ℕ) × (Fin s → Fin (r + 1) → ℕ) × (Fin s → ℕ) × (Fin s → ℕ) × (Fin s → ℕ) × ℕ :=
  (b.rz, b.ry, b.o, b.w, b.sg, b.oPlus)
end Formalism.MainNotions.ColumnSystems.Pf


