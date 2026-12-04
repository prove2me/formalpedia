-- Prove2me | Definitions.hex_0f.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IterPLin
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IterPLin
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:36:59.904982+00:00
-- url     : https://prove2.me/theorems/0f053955-26fd-50bd-bdb9-ab5d36320abb
-- title:
--   Iter PLin
-- statement:
--   Definitions and structural lemmas for Iter PLin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IterPLin.lean

import Definitions.hex_fb.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedContinuous
import Theorems.hex_49.hex_0e.Thm_Formalism_IndefR_Fin_theta_add
import Theorems.hex_d7.hex_cc.Thm_Formalism_IndefR_Fin_theta_smul
import Theorems.hex_4e.hex_f3.Thm_Formalism_IndefR_Fin_theta_zero
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def thetaSubO (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) : Submodule ℂ (WO S T → ℂ) where
  carrier := {f | IsThetaFunO ψ S T f}
  zero_mem' := Formalism.IndefR.Fin.theta_zero S T
  add_mem' := fun hf hg => Formalism.IndefR.Fin.theta_add S T hf hg
  smul_mem' := fun c _ hf => Formalism.IndefR.Fin.theta_smul S T c hf
end Formalism.IndefR.Eqv
end


