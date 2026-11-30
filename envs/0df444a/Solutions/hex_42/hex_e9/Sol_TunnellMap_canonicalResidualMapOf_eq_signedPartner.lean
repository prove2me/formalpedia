-- Prove2me | solution 1 for TunnellMap.canonicalResidualMapOf_eq_signedPartner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:30:12.416865+00:00
-- url     : https://prove2.me/submissions/07f8d295-eeea-4986-bb13-d5e53fd40891

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Theorems.hex_f0.hex_9a.Thm_TunnellMap_bResidualSign_mem
import Theorems.hex_b8.hex_6d.Thm_TunnellMap_bResidual_decomposition
import Theorems.hex_14.hex_33.Thm_TunnellMap_etaPoint_signActB

set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
namespace TunnellMap
theorem _root_.solution {n : ℤ} (hnpos : 0 < n)
    (M : (bResidualInvolution n).Orbit ≃ (aResidualInvolution n hnpos).Orbit)
    (x : BResidual n) :
    canonicalResidualMapOf hnpos M x =
      signedPartner hnpos x
        (canonicalAResidualRepresentative hnpos
          (M ((bResidualInvolution n).orbit x))) := by
  obtain ⟨q, hq⟩ : ∃ q, (bResidualInvolution n).orbit x = q := ⟨_, rfl⟩
  have hσ : bResidualSign x = 1 ∨ bResidualSign x = -1 := bResidualSign_mem x
  have hx : signActB (bResidualSign x) (canonicalBResidualRepresentative q) = x := by
    rw [← hq]; exact bResidual_decomposition x
  have hkey : etaPoint x
      (canonicalAResidualRepresentative hnpos (M q)) =
      bResidualSign x *
        etaPoint (canonicalBResidualRepresentative q)
          (canonicalAResidualRepresentative hnpos (M q)) := by
    conv_lhs => rw [← hx]
    rw [etaPoint_signActB hσ]
  unfold canonicalResidualMapOf signedPartner canonicalEta
  rw [hq, hkey]
end TunnellMap
