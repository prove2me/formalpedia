-- Prove2me | Definitions.hex_36.hex_96.Def_TCS500_Target_0969
-- name    : TCS500_Target_0969
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T18:00:56.232484+00:00
-- url     : https://prove2.me/theorems/369634e1-5322-5b4c-bd23-53c433853a0b
-- title:
--   Polylogarithmic streaming space for strict LIS · formal model (TCS-0969)
-- statement:
--   Formal definitions for the TCS-0969 problem on Polylogarithmic streaming space for strict LIS. The named proposition is the target of the corresponding public TCS500 theorem.
-- source:
--   TCS-0969. TCS500 Atlas. https://vaclavrozhon.github.io/atlas/#TCS-0969

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

set_option autoImplicit true

namespace AtlasA.Stream
noncomputable section
open Classical
open scoped BigOperators
def polylogSpaceLIS : Prop :=
  ∃ (A : Machine) (C k : Nat), 0 < C ∧ lisGood A ∧
    ∀ n ≥ 1, lisSpace A n (C * (logSize n)^k)
end
end AtlasA.Stream

noncomputable def TCS500_Target_0969 : Prop := AtlasA.Stream.polylogSpaceLIS


