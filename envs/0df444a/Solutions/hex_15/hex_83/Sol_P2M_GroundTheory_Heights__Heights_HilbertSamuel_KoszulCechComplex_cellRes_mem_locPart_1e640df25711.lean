-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_mem_locPart_1e640df25711
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:34.269154+00:00
-- url     : https://prove2.me/submissions/325967cf-62c9-48ea-8a2f-efad30dfe141

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Theorems.hex_aa.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_smul_fb9141a330bb
import Theorems.hex_d5.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellRes_mk_8366d4b2abcb
import Theorems.hex_c3.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mk_mem_locPart_d3ad6ec39814


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
theorem _root_.solution {V : Ideal (MRingOver S ι)} {J I : ∀ k, Finset (ι k)}
    (h : KH.cellMon S J ≤ KH.cellMon S I) {c : K → ℤ}
    {x : LocalizedModule (KH.cellMon S J) (MRingOver S ι ⧸ V)}
    (hx : x ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S J) c) :
    KH.cellRes S (MRingOver S ι ⧸ V) J I x ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S I) c := by
  unfold KH.locPart at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, t, a, ht, hm, rfl⟩ := hx
    rw [cellRes_mk h]
    exact mk_mem_locPart m _ a ht hm
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul s x _ hx => rw [cellRes_smul h]; exact Submodule.smul_mem _ s hx
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
