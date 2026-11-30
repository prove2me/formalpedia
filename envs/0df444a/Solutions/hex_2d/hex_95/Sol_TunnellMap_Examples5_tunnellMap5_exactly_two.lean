-- Prove2me | solution 1 for TunnellMap.Examples5.tunnellMap5_exactly_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:12:14.282153+00:00
-- url     : https://prove2.me/submissions/def03190-c112-40ef-bc2c-988bcec94cfa

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5
import Theorems.hex_a9.hex_30.Thm_TunnellMap_paperTunnellMapTotal_exactly_two


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5
namespace TunnellMap.Examples5
theorem _root_.solution (a : ARep 5) :
    ∃ p₁ p₂,
      p₁ ≠ p₂ ∧
      tunnellMap5 p₁ = a ∧
      tunnellMap5 p₂ = a ∧
      ∀ p, tunnellMap5 p = a ↔ p = p₁ ∨ p = p₂ :=
  paperTunnellMapTotal_exactly_two odd5 pos5 squarefree5 balance5 a
end TunnellMap.Examples5
