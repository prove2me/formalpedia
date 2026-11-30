-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InHHClassFin.rt_unitary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:28:33.014982+00:00
-- url     : https://prove2.me/submissions/f38241a3-bf72-4864-857b-cc6d2ea60acf

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_6a.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_RtUnitaryOf
import Theorems.hex_d8.hex_cd.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_rt_map_inj
import Theorems.hex_89.hex_10.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_rt_cT_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.UG PI.InHHClassFin IsDedekindDomain
open scoped TensorProduct
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin
namespace PI.UnitaryGroupMassFormula.InHHClassFin
theorem _root_.solution (I : Formalism.MainNotions.S.AutInst) {k : Type} [Fintype k] (M J : Matrix k k I.E)
    (h : cT (sigR I.cm.sig (FiniteAdeleRing (𝓞 I.F) I.F)) (M.map (rtι I)) * J.map (rtι I) *
      M.map (rtι I) = J.map (rtι I)) :
    cT (starRingEnd I.E) M * J * M = J := by
  rw [rt_cT_map, ← Matrix.map_mul, ← Matrix.map_mul] at h
  exact rt_map_inj I _ _ h
end PI.UnitaryGroupMassFormula.InHHClassFin
