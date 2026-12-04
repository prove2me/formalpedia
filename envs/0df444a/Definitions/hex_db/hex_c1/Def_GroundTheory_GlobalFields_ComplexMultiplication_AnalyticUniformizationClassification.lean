-- Prove2me | Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:31:33.559427+00:00
-- url     : https://prove2.me/theorems/dbc1b02f-a118-51b0-943e-17df0d5b042d
-- title:
--   Analytic Uniformization Classification
-- statement:
--   Definitions and structural lemmas for Analytic Uniformization Classification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
namespace GroundTheory.Global
namespace Elliptic
section Coordinates
variable {W : WeierstrassCurve ℂ}
def ptX : W.toAffine.Point → ℂ
  | .zero => 0
  | .some x _ _ => x
def ptY : W.toAffine.Point → ℂ
  | .zero => 0
  | .some _ y _ => y
end Coordinates
section Core
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
end Core
section Omega
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
def omegaFun (g : ℂ →+ (weierstrassCurve L').toAffine.Point) (z : ℂ) : ℂ :=
  deriv (fun w ↦ ptX (g w)) z / (2 * ptY (g z))
end Omega
section OmegaLattice
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
end OmegaLattice
section Lift
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
end Lift
section Classification
variable {E : WeierstrassCurve ℂ} [E.IsElliptic] {L : PeriodPair}
end Classification
end Elliptic
end GroundTheory.Global


