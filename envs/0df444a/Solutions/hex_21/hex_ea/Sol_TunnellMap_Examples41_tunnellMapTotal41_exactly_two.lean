-- Prove2me | solution 1 for TunnellMap.Examples41.tunnellMapTotal41_exactly_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:40:44.100374+00:00
-- url     : https://prove2.me/submissions/1208e8c2-8051-45a2-99d8-62701f4745c2

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Theorems.hex_2e.hex_d6.Thm_TunnellMap_Examples41_odd41
import Theorems.hex_a9.hex_30.Thm_TunnellMap_paperTunnellMapTotal_exactly_two


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
namespace TunnellMap.Examples41
theorem _root_.solution (a : ARep 41) :
    ∃ p₁ p₂,
      p₁ ≠ p₂ ∧
      tunnellMapTotal41 p₁ = a ∧
      tunnellMapTotal41 p₂ = a ∧
      ∀ p, tunnellMapTotal41 p = a ↔ p = p₁ ∨ p = p₂ :=
  paperTunnellMapTotal_exactly_two odd41 pos41 squarefree41 natBalance_41 a
end TunnellMap.Examples41
