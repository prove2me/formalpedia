-- Prove2me | Definitions.hex_5f.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_EqZeroOfPnorm
-- name    : Development_AbelianVarietyTheory_Counterexamples_JetSurvey_EqZeroOfPnorm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T20:48:29.053066+00:00
-- url     : https://prove2.me/theorems/5fb23f1d-6121-5c3d-9ead-763d5bc29107
-- title:
--   Eq Zero Of Pnorm
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Pnorm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/EqZeroOfPnorm.lean

import Mathlib
import Definitions.hex_0f.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupNormFromNet
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.NetNormExamples
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
def coordAt (U : Unf Xo c σ r) (a : ℝ) (p : FPt U.X) : Rul Xo c →ₛₗ[σ] ℂ where
  toFun f := (a : ℂ) * rdU U f p.1 p.2
  map_add' f g := by rw [map_add, Pi.add_apply, Pi.add_apply, mul_add]
  map_smul' x f := by rw [map_smulₛₗ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
end GlobalTheory.NetNormExamples


