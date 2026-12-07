-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Published.j_eq_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:24:38.889475+00:00
-- url     : https://prove2.me/submissions/e67bf064-c6af-4bf4-937e-4e637528d303

import Mathlib
import Definitions.hex_ec.hex_d2.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ComplexMultiplicationJPremises
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Definitions.hex_eb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalika

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
namespace GlobalTheory.CompanionTheory.Published
theorem _root_.solution {W W' : WeierstrassCurve ℂ} [W.IsElliptic] [W'.IsElliptic] (h : W = W') :
    W.j = W'.j := by
  subst h
  rfl
end GlobalTheory.CompanionTheory.Published
