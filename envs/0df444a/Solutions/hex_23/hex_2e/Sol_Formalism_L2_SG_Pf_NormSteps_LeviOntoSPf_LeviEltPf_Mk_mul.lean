-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.Mk_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:37:41.780293+00:00
-- url     : https://prove2.me/submissions/07d8accf-301e-4a5e-9810-ed91c7baa79e

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionMapComm
import Definitions.hex_1e.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviElt
import Theorems.hex_a8.hex_97.Thm_UpperTheory_Reformulated_B_Qk24_Mk_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Matrix Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
variable (I : AutInst) {k : ℕ}
variable {I}
namespace Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
theorem _root_.solution (b d : Fin k → VA I) (η : I.E ⊗[I.F] Af I.F)
    (hDB : rowM I d * colM I b = η • 1) (hDD : rowM I d * colM I d = 0)
    (hBB : rowM I b * colM I b = 0) (hBD : rowM I b * colM I d = sigA I η • 1)
    (X Y X' Y' : Matrix (Fin k) (Fin k) (I.E ⊗[I.F] Af I.F)) :
    Mk I b d X Y * Mk I b d X' Y' =
      Mk I b d (X + X' + X * ((η • 1) * X')) (Y + Y' + Y * ((sigA I η • 1) * Y')) := by
  first | exact UpperTheory.Reformulated.B.Qk24.Mk_mul .. | (apply UpperTheory.Reformulated.B.Qk24.Mk_mul <;> assumption) | (intros; apply UpperTheory.Reformulated.B.Qk24.Mk_mul <;> assumption) | (apply @UpperTheory.Reformulated.B.Qk24.Mk_mul <;> assumption) | (intros; apply @UpperTheory.Reformulated.B.Qk24.Mk_mul <;> assumption) | (apply @UpperTheory.Reformulated.B.Qk24.Mk_mul <;> first | assumption | infer_instance) | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k b d η hDB hDD hBB hBD X Y X' Y' | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k b d η hDB hDD hBB hBD X Y X' | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k b d η hDB hDD hBB hBD X Y | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k b d η hDB hDD hBB hBD X | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k b d η hDB hDD hBB hBD | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k b d η hDB hDD hBB | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k b d η hDB hDD | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k b d η hDB | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k b d η | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k b d | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k b | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I k | exact @UpperTheory.Reformulated.B.Qk24.Mk_mul I
end Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
