-- Prove2me | solution 1 for TunnellMap.aResidual_exists_unique_sign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T17:29:33.215903+00:00
-- url     : https://prove2.me/submissions/b49ac8b8-1259-490c-aea1-cbce0fed6d19

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Theorems.hex_1f.hex_fe.Thm_TunnellMap_FreeInvolution_exists_unique_sign

set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
namespace TunnellMap
theorem _root_.solution {n : ℤ} (hnpos : 0 < n) (y : AResidual n) :
    ∃! σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      signActA hnpos σ
        (canonicalAResidualRepresentative hnpos
          ((aResidualInvolution n hnpos).orbit y)) = y :=
  (aResidualInvolution n hnpos).exists_unique_sign aResidualLexKey
    aResidualLexKey_injective y
end TunnellMap
