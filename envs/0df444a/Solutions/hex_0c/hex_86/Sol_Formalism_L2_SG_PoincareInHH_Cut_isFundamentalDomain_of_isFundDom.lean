-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.isFundamentalDomain_of_isFundDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:52:07.457002+00:00
-- url     : https://prove2.me/submissions/9082db2c-63a1-43bb-b364-7aa5a478af5b

import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_03.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FundamentalDomainTransfer_IsFundamentalDomainOfIsFundDom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (I : AutInst) (μ : Measure I.GA) [μ.IsMulLeftInvariant]
    (fund : Set I.GA) (h : I.IsFundDom μ fund) :
    IsFundamentalDomain (Formalism.MainNotions.LeviCoordinates.rr_GF I) fund μ := by
  obtain ⟨hmeas, hcov, hdisj⟩ := h
  refine IsFundamentalDomain.mk'' hmeas.nullMeasurableSet ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun y => ?_
    obtain ⟨γ, hγ, hy⟩ := hcov y
    exact ⟨⟨γ, hγ⟩, hy⟩
  · intro g hg
    have hg' : (g : I.GA) ≠ 1 := fun h1 => hg (Subtype.ext h1)
    exact hdisj (g : I.GA) g.2 hg'
  · intro g
    exact (measurePreserving_mul_left μ (g : I.GA)).quasiMeasurePreserving
end Formalism.L2.SG.PoincareInHH.Cut
