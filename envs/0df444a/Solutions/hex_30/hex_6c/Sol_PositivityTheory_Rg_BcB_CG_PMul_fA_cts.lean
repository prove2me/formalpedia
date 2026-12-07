-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PMul.fA_cts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:44:20.3826+00:00
-- url     : https://prove2.me/submissions/adad5ce4-7b2e-492c-83c5-86d5dddf8593

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_f7.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntryLeOfLg
import Theorems.hex_aa.hex_7b.Thm_PositivityTheory_Rg_BcB_CG_PMul_isMult_cts
import Theorems.hex_21.hex_28.Thm_PositivityTheory_Rg_BcB_CG_PMul_loc_cts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.PMul
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace PositivityTheory.Rg.BcB.CG.PMul
theorem _root_.solution [MeasurableSpace (G n)] {μ μ' : Measure (G n)} {M : Mods E n} {k k' : Kers M} {val val' T T'}
    (hk : IsMults μ k val T) (hk' : IsMults μ' k' val' T') (i j m : IxA M) (y : GA E n) (v : InfinitePlace E) :
    Continuous (fA k k' i j m y v) ∧ HasCompactSupport (fA k k' i j m y v) :=
  loc_cts (isMult_cts (hk v)).1 (isMult_cts (hk v)).2 (isMult_cts (hk' v)).1 (gInf v y) (i v) (m v) (j v)
end PositivityTheory.Rg.BcB.CG.PMul
