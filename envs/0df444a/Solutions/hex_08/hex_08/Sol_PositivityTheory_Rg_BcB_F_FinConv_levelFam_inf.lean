-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FinConv.levelFam_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:46:31.757929+00:00
-- url     : https://prove2.me/submissions/4b2558f6-fd3b-4505-a632-a15c745f80d4

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Theorems.hex_e0.hex_0f.Thm_PositivityTheory_Rg_BcB_F_FinConv_level_inf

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
theorem _root_.solution {H : Pl E → Type} [∀ w, Group (H w)] [∀ w, TopologicalSpace (H w)] (θ : ∀ w, H w →* H w)
    (K K₁ K₂ : ∀ w : Pl E, Subgroup (H w)) (h₁ : IsLevelFam θ K K₁) (h₂ : IsLevelFam θ K K₂) :
    IsLevelFam θ K (fun w => K₁ w ⊓ K₂ w) :=
  ⟨fun w => level_inf _ _ _ _ (h₁.1 w) (h₂.1 w), by
    filter_upwards [h₁.2, h₂.2] with w e₁ e₂
    rw [e₁, e₂, inf_idem]⟩
end PositivityTheory.Rg.BcB.F.FinConv
