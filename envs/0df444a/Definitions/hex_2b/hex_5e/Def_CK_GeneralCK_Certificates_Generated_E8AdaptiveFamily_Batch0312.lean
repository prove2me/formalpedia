-- Prove2me | Definitions.hex_2b.hex_5e.Def_CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0312
-- name    : CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0312
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-29T16:30:03.454402+00:00
-- url     : https://prove2.me/theorems/2b5e8e48-0f24-4e78-b775-315ef9143f6b
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0312` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0312` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0312` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0312 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/E8AdaptiveFamily/Batch0312.lean)

import Definitions.hex_8d.hex_65.Def_CK_GeneralCK_Certificates_Generated_E8AdaptiveFamily_Batch0312_part00

/-! Deterministically generated E8 adaptive derivative certificates. -/

namespace GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0312

open E8GaussianRatBall E8RoundedRatBall E8ComplexLogBoxChecker
open E8CoupledTauCBox E8LocalContactBall E8RoundedDerivativeEvaluator
open E8QuadraticBallAcceptance E8QuadraticCellCertificateSchema

def center2503 : GaussianRat :=
  ⟨5645929/25000000, 9009977/62500000⟩
def contact2503 : RatBall := localContactBall tau2503 center2503
def work2503 : RoundedTauEval :=
  evalTau precision tau2503 contact2503 logTwoBall

theorem center_sq2503 : (center2503.re : ℝ)^2 +
    (center2503.im : ℝ)^2 ≤ (1/9 : ℝ) := by
  norm_num [center2503]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checks2503 : work2503.theta.ok = true ∧
    work2503.jac.invOK = true ∧ acceptsUnitSq work2503.out = true := by decide +kernel

def cell2503 : CellCertificate where
  tauBall := tau2503
  contactCenter := center2503
  contactBall := contact2503
  work := work2503
  center_sq := center_sq2503
  contact_eq := rfl
  work_eq := rfl
  theta_ok := checks2503.1
  jac_ok := checks2503.2.1
  accepted := checks2503.2.2

def cells : List CellCertificate := [cell2496, cell2497, cell2498, cell2499, cell2500, cell2501, cell2502, cell2503]

end GeneralCK.Certificates.Generated.E8AdaptiveFamily.Batch0312


