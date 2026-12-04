-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.exists_cL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:46:15.002653+00:00
-- url     : https://prove2.me/submissions/c44aefd4-02be-4903-925d-0a34fc36dba7

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
import Theorems.hex_a5.hex_48.Thm_Formalism_L2_SG_Pf_UnipB_isInt_intCast
import Theorems.hex_77.hex_68.Thm_Formalism_L2_SG_Pf_nt_Lf_int
import Theorems.hex_ce.hex_40.Thm_Formalism_L2_SG_Pf_nt_inclE_mem
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution : ∃ cL : ℕ, 0 < cL ∧ ∀ w ∈ X.B.I.Lf, ∀ i, iE X (cL : X.B.I.E) * w i ∈ IntAf X.B.I.F X.B.I.E := by
  obtain ⟨c, hc0, hc⟩ := nt_Lf_int X.B.I
  refine ⟨c.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 hc0) 2, fun w hw i => ?_⟩
  have hcast : ((c.natAbs ^ 2 : ℕ) : X.B.I.E) = (c : X.B.I.E) * (c : X.B.I.E) := by
    rw [← Int.cast_natCast, ← Int.cast_mul]
    congr 1
    push_cast
    rw [← sq, sq_abs, sq]
  rw [hcast, map_mul, mul_assoc]
  exact (IntAf X.B.I.F X.B.I.E).mul_mem (nt_inclE_mem X.B.I _ (isInt_intCast c)) (hc w hw i)
end Formalism.L2.SG.Pf.UnipB
