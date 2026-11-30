-- Prove2me | Definitions.hex_7e.hex_f1.Def_CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0455
-- name    : CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0455
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-29T16:22:08.010845+00:00
-- url     : https://prove2.me/theorems/7ef1accd-9325-4fe6-81f7-b0071725d4e0
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0455` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0455` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0455` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0455 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/E8AdaptiveFamily/Batch0455.lean)

import Definitions.hex_c5.hex_86.Def_CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0455_part00

/-! Deterministically generated E8 adaptive derivative certificates. -/

namespace GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0455

open E8GaussianRatBall E8RoundedRatBall E8ComplexLogBoxChecker
open E8CoupledTauCBox E8LocalContactBall E8RoundedDerivativeEvaluator
open E8QuadraticBallAcceptance E8QuadraticCellCertificateSchema

def contact3646 : RatBall := localContactBall tau3646 center3646
def work3646 : RoundedTauEval :=
  evalTau precision tau3646 contact3646 logTwoBall

theorem center_sq3646 : (center3646.re : ℝ)^2 +
    (center3646.im : ℝ)^2 ≤ (1/9 : ℝ) := by
  norm_num [center3646]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checks3646 : work3646.theta.ok = true ∧
    work3646.jac.invOK = true ∧ acceptsUnitSq work3646.out = true := by decide +kernel

def cell3646 : CellCertificate where
  tauBall := tau3646
  contactCenter := center3646
  contactBall := contact3646
  work := work3646
  center_sq := center_sq3646
  contact_eq := rfl
  work_eq := rfl
  theta_ok := checks3646.1
  jac_ok := checks3646.2.1
  accepted := checks3646.2.2

def tau3647 : RatBall :=
  ⟨⟨53/640, 241/640⟩, 3/1280⟩
def center3647 : GaussianRat :=
  ⟨13397789/200000000, 54513591/200000000⟩
def contact3647 : RatBall := localContactBall tau3647 center3647
def work3647 : RoundedTauEval :=
  evalTau precision tau3647 contact3647 logTwoBall

theorem center_sq3647 : (center3647.re : ℝ)^2 +
    (center3647.im : ℝ)^2 ≤ (1/9 : ℝ) := by
  norm_num [center3647]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checks3647 : work3647.theta.ok = true ∧
    work3647.jac.invOK = true ∧ acceptsUnitSq work3647.out = true := by decide +kernel

def cell3647 : CellCertificate where
  tauBall := tau3647
  contactCenter := center3647
  contactBall := contact3647
  work := work3647
  center_sq := center_sq3647
  contact_eq := rfl
  work_eq := rfl
  theta_ok := checks3647.1
  jac_ok := checks3647.2.1
  accepted := checks3647.2.2

def cells : List CellCertificate := [cell3640, cell3641, cell3642, cell3643, cell3644, cell3645, cell3646, cell3647]

end GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0455


