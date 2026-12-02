-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_comap_card_le_even_4335f8f6ca60
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:37:04.439499+00:00
-- url     : https://prove2.me/submissions/fb85d908-4c2f-49ac-aa68-31ded9833519

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Theorems.hex_31.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_killBlocksBelow_card_19b32abc2637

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
theorem _root_.solution {V : Ideal (MRing ι)} (hVm : IsMultiHomogIdeal V) (hh : IsHorizontal V) :
    V.comap (killBlocksBelow (Fintype.card K)) ≤ (Ideal.span {(2 : ℤ)}).comap (constantCoeff : MRing ι →+* ℤ) :=
  fun f hf ↦ by
    rw [Ideal.mem_comap, killBlocksBelow_card] at hf
    have h0 : constantCoeff f ∈ V.comap (C : ℤ →+* MRing ι) := hf
    rw [hh, Ideal.mem_bot] at h0
    rw [Ideal.mem_comap, h0]
    exact zero_mem _
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
