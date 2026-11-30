-- Prove2me | Definitions.hex_02.hex_e7.Def_CK_GeneralCK_Certificates_E8TAxisZero0053EndpointWitnesses_q02_q01_q01
-- name    : CK_GeneralCK_Certificates_E8TAxisZero0053EndpointWitnesses_q02_q01_q01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T00:52:14.536986+00:00
-- url     : https://prove2.me/theorems/02e78bb2-805a-4b52-9ec2-759fa8dded32
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses (piece 3 of 4) (piece 2 of 3) (piece 2 of 3)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses (piece 3 of 4) (piece 2 of 3) (piece 2 of 3)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses (piece 3 of 4) (piece 2 of 3) (piece 2 of 3)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses (piece 3 of 4) (piece 2 of 3) (piece 2 of 3) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisZero0053EndpointWitnesses (piece 3 of 4) (piece 2 of 3) (piece 2 of 3).lean)

import Definitions.hex_af.hex_59.Def_CK_GeneralCK_Certificates_E8TAxisZero0053EndpointWitnesses_q02_q01_q00

namespace GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses
open Set DyadicInterval E8TAxisStableInterval E8TAxisStableScalar
open E8TAxisFirstCellInverseCoverage E8TAxisZero0053Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem wholeDLower_yBox_eq : (yBox wholeDLowerInput).d0 = wholeDLowerYBox := by decide +kernel

theorem wholeDLower_contains :
    wholeDLowerYBox.Contains (Y (lower E8TAxisZero0053PaddedInputs.wholeDInput.alpha)) := by
  have e : lower E8TAxisZero0053PaddedInputs.wholeDInput.alpha = ((858384943750592238779991986336301839154799216100 : ℤ) : ℝ) / (scale precision : ℝ) := rfl
  have ha : wholeDLowerInput.alpha.Contains (lower E8TAxisZero0053PaddedInputs.wholeDInput.alpha) := by
    rw [e]; exact point_contains precision 858384943750592238779991986336301839154799216100
  have h := checked_yBox_d0_contains (i := wholeDLowerInput) (we := wholeDLowerExpWitness)
    (wl := fastLogWitness) (wL := fastLogWitness)
    wholeDLower_primitive_checks.1 wholeDLower_primitive_checks.2 endpointLogTwo_checked
    wholeDLower_denominators ha
  rw [wholeDLower_yBox_eq] at h
  exact h

def wholeDUpperAlpha : DyadicInterval precision := ⟨870712988176454679833831807012927217752939721235, 870712988176454679833831807012927217752939721235⟩
def wholeDUpperExp : DyadicInterval precision := ⟨443939237141351316813290285207320725578062025926, 443939237141351316813290285207320725578062156999⟩
def wholeDUpperLog : DyadicInterval precision := ⟨387661827478115861734404726101104696717270718768, 387661827478115861734404726101104696717270821359⟩
end GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses


