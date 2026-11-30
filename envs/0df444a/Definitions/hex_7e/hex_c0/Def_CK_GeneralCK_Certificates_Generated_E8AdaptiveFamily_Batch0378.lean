-- Prove2me | Definitions.hex_7e.hex_c0.Def_CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0378
-- name    : CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0378
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-29T17:34:56.924978+00:00
-- url     : https://prove2.me/theorems/7ec0d585-d8fe-4471-ba78-d921b0ac5c3c
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0378` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0378` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0378` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0378 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/E8AdaptiveFamily/Batch0378.lean)

import Definitions.hex_2d.hex_42.Def_CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0378_part00

/-! Deterministically generated E8 adaptive derivative certificates. -/

namespace GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0378

open E8GaussianRatBall E8RoundedRatBall E8ComplexLogBoxChecker
open E8CoupledTauCBox E8LocalContactBall E8RoundedDerivativeEvaluator
open E8QuadraticBallAcceptance E8QuadraticCellCertificateSchema

def work3030 : RoundedTauEval :=
  evalTau precision tau3030 contact3030 logTwoBall

theorem center_sq3030 : (center3030.re : ℝ)^2 +
    (center3030.im : ℝ)^2 ≤ (1/9 : ℝ) := by
  norm_num [center3030]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checks3030 : work3030.theta.ok = true ∧
    work3030.jac.invOK = true ∧ acceptsUnitSq work3030.out = true := by decide +kernel

def cell3030 : CellCertificate where
  tauBall := tau3030
  contactCenter := center3030
  contactBall := contact3030
  work := work3030
  center_sq := center_sq3030
  contact_eq := rfl
  work_eq := rfl
  theta_ok := checks3030.1
  jac_ok := checks3030.2.1
  accepted := checks3030.2.2

def tau3031 : RatBall :=
  ⟨⟨57/640, -247/640⟩, 3/1280⟩
def center3031 : GaussianRat :=
  ⟨72610227/1000000000, -34963383/125000000⟩
def contact3031 : RatBall := localContactBall tau3031 center3031
def work3031 : RoundedTauEval :=
  evalTau precision tau3031 contact3031 logTwoBall

theorem center_sq3031 : (center3031.re : ℝ)^2 +
    (center3031.im : ℝ)^2 ≤ (1/9 : ℝ) := by
  norm_num [center3031]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checks3031 : work3031.theta.ok = true ∧
    work3031.jac.invOK = true ∧ acceptsUnitSq work3031.out = true := by decide +kernel

def cell3031 : CellCertificate where
  tauBall := tau3031
  contactCenter := center3031
  contactBall := contact3031
  work := work3031
  center_sq := center_sq3031
  contact_eq := rfl
  work_eq := rfl
  theta_ok := checks3031.1
  jac_ok := checks3031.2.1
  accepted := checks3031.2.2

def cells : List CellCertificate := [cell3024, cell3025, cell3026, cell3027, cell3028, cell3029, cell3030, cell3031]

end GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0378


