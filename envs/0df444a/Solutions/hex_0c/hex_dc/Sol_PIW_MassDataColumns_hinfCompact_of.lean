-- Prove2me | solution 1 for PIW.MassDataColumns.hinfCompact_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:05:20.980134+00:00
-- url     : https://prove2.me/submissions/7b134dbb-d190-4de0-ada4-9c22bab5b068

import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_a6.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HinfCpt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH
namespace PIW.MassDataColumns
theorem _root_.solution (h0 : ∀ I : Formalism.MainNotions.S.AutInst, AdBridgeIso I) (h1 : InfHAHomeo) (h2 : HStepInf)
    (h3 : HinfCompactBundle) : MassDataMassesW.HinfCompact := by
  intro D X u
  obtain ⟨e, he⟩ := h1 X.B.I (h0 X.B.I)
  have key : ∀ s : X.B.I.Ginf, e s ∈ Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) ↔
      s ∈ (PoincareSetting.Hinf X u : Set X.B.I.Ginf) := by
    intro s
    rw [he s]
    exact h2 X.B.I (h0 X.B.I) D.R.rS (frameOf X u).e (frameOf X u).f (frameOf X u).z s
  have hset : (Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) :
      Set (HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J)) = e '' (PoincareSetting.Hinf X u : Set X.B.I.Ginf) := by
    ext x
    constructor
    · intro hx
      refine ⟨e.symm x, (key _).1 ?_, e.apply_symm_apply x⟩
      rwa [e.apply_symm_apply]
    · rintro ⟨s, hs, rfl⟩
      exact (key s).2 hs
  have hc : IsCompact (Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) :
      Set (HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J)) := by
    rw [hset]
    exact (h3 X u).image e.toHomeomorph.continuous
  exact isCompact_iff_compactSpace.mp hc
end PIW.MassDataColumns
