-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.adjoin_j_curve_eq_hilbertClassField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:29.82356+00:00
-- url     : https://prove2.me/submissions/5f391f50-66b2-4f3a-86f5-895cd41fb969

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Theorems.hex_19.hex_31.Thm_GroundTheory_Global_Elliptic_ELL_j_toEll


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
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (E : CMCurve K) :
    K⟮E.curve.j⟯ = hilbertClassField K ℂ := by
  rw [← ELL.j_toEll]
  exact adjoin_j_eq_hilbertClassField hK E.toEll
end GroundTheory.Global.Elliptic
