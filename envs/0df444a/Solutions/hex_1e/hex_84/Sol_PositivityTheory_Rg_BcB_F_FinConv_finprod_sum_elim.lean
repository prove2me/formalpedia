-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FinConv.finprod_sum_elim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:35:18.077055+00:00
-- url     : https://prove2.me/submissions/d26584fa-07c3-45ad-bb40-ba3787e67841

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.FinConv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.FinConv
theorem _root_.solution {α β : Type} (g : α ⊕ β → ℂ) (hfin : (Function.mulSupport g).Finite) :
    ∏ᶠ i, g i = (∏ᶠ x, g (Sum.inl x)) * ∏ᶠ y, g (Sum.inr y) := by
  conv_lhs => rw [← finprod_mem_univ, ← Set.range_inl_union_range_inr]
  rw [finprod_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hfin.subset Set.inter_subset_right)
    (hfin.subset Set.inter_subset_right), finprod_mem_range Sum.inl_injective, finprod_mem_range Sum.inr_injective]
end PositivityTheory.Rg.BcB.F.FinConv
