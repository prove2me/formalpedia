-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocFacts.lf_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:43:05.559154+00:00
-- url     : https://prove2.me/submissions/df95a515-7375-4a45-bd24-962c15da5f2d

import Mathlib
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Definitions.hex_3f.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGSmall
import Definitions.hex_31.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Definitions.hex_e4.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatSat
import Definitions.hex_fa.hex_96.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatEq
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_be.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TrDualLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Theorems.hex_35.hex_19.Thm_Formalism_L2_SG_Pf_LocFacts_lf_mem_inv
import Theorems.hex_a2.hex_98.Thm_PI_CntNotIntW_iE_mem_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LocFacts
open PI.CntNotIntW
open scoped nonZeroDivisors
variable {D : D7}
attribute [local instance] LocCP.factRes
variable (p : PlF D)
namespace Formalism.L2.SG.Pf.LocFacts
theorem _root_.solution (hDL : DualLoc) (Z : LocDat D) :
    ∀ (m : ℕ) (x : D.host.E), x ∈ (ddS D)⁻¹ ^ m → (D.s.atP p).ιE x * cP p Z ^ m ∈ (D.s.atP p).O
  | 0, x, hx => by
      rw [pow_zero] at hx
      obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hx
      rw [pow_zero, mul_one]; exact iE_mem_O D p o
  | m + 1, x, hx => by
      rw [pow_succ] at hx
      refine FractionalIdeal.mul_induction_on hx ?_ ?_
      · intro i hi j hj
        have := mul_mem (solution hDL Z m i hi) (lf_mem_inv p hDL Z j hj)
        rw [map_mul, pow_succ]
        convert this using 1
        ring
      · intro a b ha hb
        rw [map_add, add_mul]
        exact add_mem ha hb
end Formalism.L2.SG.Pf.LocFacts
