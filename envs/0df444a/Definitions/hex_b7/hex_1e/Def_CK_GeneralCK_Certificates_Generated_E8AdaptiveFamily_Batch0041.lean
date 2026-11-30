-- Prove2me | Definitions.hex_b7.hex_1e.Def_CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0041
-- name    : CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0041
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-29T17:58:31.894087+00:00
-- url     : https://prove2.me/theorems/b71e281e-9260-452c-84d7-2a04c92668a8
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0041` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0041` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0041` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0041 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/E8AdaptiveFamily/Batch0041.lean)

import Definitions.hex_40.hex_d0.Def_CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0041_part01

/-! Deterministically generated E8 adaptive derivative certificates. -/

namespace GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0041

open E8GaussianRatBall E8RoundedRatBall E8ComplexLogBoxChecker
open E8CoupledTauCBox E8LocalContactBall E8RoundedDerivativeEvaluator
open E8QuadraticBallAcceptance E8QuadraticCellCertificateSchema

def cell0334 : CellCertificate where
  tauBall := tau0334
  contactCenter := center0334
  contactBall := contact0334
  work := work0334
  center_sq := center_sq0334
  contact_eq := rfl
  work_eq := rfl
  theta_ok := checks0334.1
  jac_ok := checks0334.2.1
  accepted := checks0334.2.2

def tau0335 : RatBall :=
  ⟨⟨3/80, 23/80⟩, 3/160⟩
def center0335 : GaussianRat :=
  ⟨14206169/500000000, 204949543/1000000000⟩
def contact0335 : RatBall := localContactBall tau0335 center0335
def work0335 : RoundedTauEval :=
  evalTau precision tau0335 contact0335 logTwoBall

theorem center_sq0335 : (center0335.re : ℝ)^2 +
    (center0335.im : ℝ)^2 ≤ (1/9 : ℝ) := by
  norm_num [center0335]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checks0335 : work0335.theta.ok = true ∧
    work0335.jac.invOK = true ∧ acceptsUnitSq work0335.out = true := by decide +kernel

def cell0335 : CellCertificate where
  tauBall := tau0335
  contactCenter := center0335
  contactBall := contact0335
  work := work0335
  center_sq := center_sq0335
  contact_eq := rfl
  work_eq := rfl
  theta_ok := checks0335.1
  jac_ok := checks0335.2.1
  accepted := checks0335.2.2

def cells : List CellCertificate := [cell0328, cell0329, cell0330, cell0331, cell0332, cell0333, cell0334, cell0335]

end GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0041


