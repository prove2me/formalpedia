-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocJacTyp.quadraticDifferenceArith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T11:07:19.726432+00:00
-- url     : https://prove2.me/submissions/65098944-5b1f-4c98-b09e-5c735fedcc9c

import Mathlib
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_LocJacTyp
import Definitions.hex_4a.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_Development
import Definitions.hex_40.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_KitAbs
import Definitions.hex_11.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ExpProductSquareInv
import Theorems.hex_5c.hex_e0.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_arith_real
import Theorems.hex_3c.hex_83.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_prod
import Theorems.hex_dd.hex_93.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_inv
import Theorems.hex_d8.hex_b1.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_mul
import Theorems.hex_18.hex_fd.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_pos
import Theorems.hex_11.hex_be.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_pow
import Theorems.hex_fd.hex_ea.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_alp_ne_zero
import Theorems.hex_ef.hex_2f.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_natCast_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain PI.LocJacTyp
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace PI.UnitaryGroupMassFormula.LocJacTyp
theorem _root_.solution : Arith (F := F) v := by
  intro typed g r m ht hg
  unfold jacS
  simp only [if_pos ht, absV_mul, absV_prod, absV_pow, absV_inv]
  exact arith_real r _ (fun i => absV_pos v (alp_ne_zero v r i)) _ m
    (absV_pos v (natCast_ne_zero v hg))
end PI.UnitaryGroupMassFormula.LocJacTyp
