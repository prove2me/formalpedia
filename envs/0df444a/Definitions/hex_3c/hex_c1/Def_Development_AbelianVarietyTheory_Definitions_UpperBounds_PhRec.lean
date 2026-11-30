-- Prove2me | Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
-- name    : Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T20:50:30.580704+00:00
-- url     : https://prove2.me/theorems/3cc15545-cb54-5f9c-bfca-335b8a0ad027
-- title:
--   Ph Rec
-- statement:
--   Definitions and structural lemmas for Ph Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/UpperBounds/PhRec.lean

import Mathlib
import Definitions.hex_9c.hex_0c.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAtExtExtAll
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_87.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpolationModelInequalities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BigRec
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
def PhRec {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (σ : T.Q.c.F →+* ℂ) {wL : WeightFamilies.Wt D j} {N : ℕ}
    (w : Fin N → (recB h.toLawsCore).Cusp j wL) (i : ℕ)
    (et : (recB h.toLawsCore).Cusp j (Formalism.MainNotions.Gaps.EtaleWeightGaps.etWt D j i)) (c : ℝ) : Prop :=
  ∀ k : (T.U j σ).Comp, ∃ ph : Frame ((T.U j σ).X k).Ψ D.R.r → ℝ,
    (∀ x ∈ ((T.U j σ).X k).dom, 0 ≤ ph x) ∧
    (∃ ca ε0 : ℝ, 0 < ca ∧ 0 < ε0 ∧ ∀ x ∈ ((T.U j σ).X k).dom, ((T.U j σ).X k).la1 x < ε0 →
      ca / ((T.U j σ).X k).la1 x ^ 2 ≤ ph x) ∧
    InterpolationModelInequalities ((T.U j σ).X k) (laU (T.U j σ) (wtA wL) wL.n k)
      (laU (T.U j σ) (wtA (Formalism.MainNotions.Gaps.EtaleWeightGaps.etWt D j i)) (Formalism.MainNotions.Gaps.EtaleWeightGaps.etWt D j i).n k)
      (fun m => rdU (T.U j σ) (w m).1 k) (rdU (T.U j σ) et.1 k) c i ph
end GlobalTheory.BigRec


