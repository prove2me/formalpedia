-- Prove2me | Definitions.hex_cf.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanInst
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanInst
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T21:01:44.750783+00:00
-- url     : https://prove2.me/theorems/cfac478c-a90d-5ff5-b19e-c31c0f912fce
-- title:
--   Span Inst
-- statement:
--   Definitions and structural lemmas for Span Inst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SpanInst.lean

import Definitions.hex_a9.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanSteps
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
variable {D : D7} {T : Top D}
def jRec (j : ℕ) (ka : WeightFamilies.Wt D j) :
    cutR T.C j ka →ₛₗ[T.σ₀] FDSec (T.U j T.σ₀).X :=
  (rdC (T.U j) T.σ₀ (wtA ka) ka.n).comp (Submodule.inclusion (cutR_le T.C j ka))
def GminFDSt : Prop :=
  ∀ (D : D7) (T : Full D) (_h : LawsFull T) (j : ℕ) (_hj : InR D j) (ka : WeightFamilies.Wt D j), badN D ≠ 0 →
    LastPos (T.Q.Dw j) (wtA ka) → 8 * D.R.f * D.R.r + 4 ≤ ka.n → Even ka.n →
    holSub0 (T.U j T.σ₀).X (laU (T.U j T.σ₀) (wtA ka) ka.n) ≤
      Submodule.span ℂ (rdU (T.U j T.σ₀) '' T.sh j ka)
end ReciprocityTheory.ChartRestriction.G.PullbackSections


