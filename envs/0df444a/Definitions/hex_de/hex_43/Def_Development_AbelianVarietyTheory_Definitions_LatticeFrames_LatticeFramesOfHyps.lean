-- Prove2me | Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatticeFramesOfHyps
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatticeFramesOfHyps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:41:47.101686+00:00
-- url     : https://prove2.me/theorems/de434bef-1057-5d82-b70b-07107f451e00
-- title:
--   Lattice Frames Of Hyps
-- statement:
--   Definitions and structural lemmas for Lattice Frames Of Hyps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/LatticeFramesOfHyps.lean

import Mathlib
import Definitions.hex_a1.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Params
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_cd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeFormOfDoubling
import Theorems.hex_69.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_sw
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4
import Theorems.hex_55.hex_91.Thm_Formalism_InvariantFactorPaths_PW_GlRel_sw
import Theorems.hex_72.hex_15.Thm_GlobalTheory_Core_Rk_SW_heckeFormNS_of_heckeForm
import Theorems.hex_25.hex_e1.Thm_P2M_GlobalTheory_Core_Rk_IP_heckeForm_of_doubling__0a3095b39503

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.PrimIn
structure Hypotheses3 : Prop where
  q1 : GlobalTheory.Hk3.HoweUnram
  q2 : GlobalTheory.Published.CuspRapidDecay
  q3 : GlobalTheory.Published.HarishChandraFinite
  q4 : GlobalTheory.Published.HarishChandraModules
  q5 : GlobalTheory.Published.DiscreteSeriesCover
  q6 : GlobalTheory.Published.CasselmanWallach
  q7 : GlobalTheory.Published.WeilSiegelFormulaUnitary
  sw : GlobalTheory.Published.SiegelWeilUnitaryConvergent
  q9 : GlobalTheory.Published.DoublingMethod
  q10 : GlobalTheory.Published.UnramifiedDoublingGL
  q11 : GlobalTheory.Published.BernsteinZelevinskyFiniteness
  q12 : GlobalTheory.Published.GreenCuspidal
  q13 : GlobalTheory.Published.WeilRepresentationUnitaryPair
  q14 : GlobalTheory.Published.SchurOrthogonalitySquareIntegrable
theorem Hypotheses3.q8 (h : Hypotheses3) : ∀ D : Formalism.BasicNotions.D7, GlobalTheory.Core.Rk.SW.HeckeFormNS D := fun D =>
  GlobalTheory.Core.Rk.SW.heckeFormNS_of_heckeForm
    (GlobalTheory.Core.Rk.IP.heckeForm_of_doubling₂ h.q13 h.q2 h.q7 h.sw h.q9 h.q10 D)
theorem Hypotheses3.of_classicalTheorems2 (h : Hypotheses2) : Hypotheses3 :=
  ⟨h.q1, h.q2, h.q3, h.q4, h.q5, h.q6, h.q7, h.q8, h.q9, h.q10, h.q11, h.q12, h.q13, h.q14⟩
theorem Hypotheses3.toHypotheses2 (h : Hypotheses3) : Hypotheses2 :=
  ⟨h.q1, h.q2, h.q3, h.q4, h.q5, h.q6, h.q7, h.sw, h.q9, h.q10, h.q11, h.q12, h.q13, h.q14⟩
example : Hypotheses3 ↔ Hypotheses2 := ⟨Hypotheses3.toHypotheses2, Hypotheses3.of_classicalTheorems2⟩
example (h : Hypotheses3) (D : Formalism.BasicNotions.D7) : GlobalTheory.Core.Rk.SW.HeckeFormNS D := h.q8 D
end GlobalTheory.PrimIn


