-- Prove2me | solution 1 for GlobalTheory.Mem.Vol.trueScale_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:24:53.601635+00:00
-- url     : https://prove2.me/submissions/edb2199b-8ebf-48fb-b137-f2686ec5d05f

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Vol
namespace GlobalTheory.Mem.Vol
theorem _root_.solution (cd : CDHaar) (n : ℕ) (ε : Fin n → Bool) : 0 < trueScale cd n ε := by
  unfold trueScale
  split_ifs with h
  · exact (Classical.choose_spec h).1 n ε
  · exact one_pos
end GlobalTheory.Mem.Vol
