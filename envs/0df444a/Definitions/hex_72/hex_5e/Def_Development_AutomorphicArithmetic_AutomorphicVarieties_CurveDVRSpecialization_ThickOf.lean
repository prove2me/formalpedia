-- Prove2me | Definitions.hex_72.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T21:02:06.352781+00:00
-- url     : https://prove2.me/theorems/725ede03-247d-5a11-9f22-6f386ae48af7
-- title:
--   Thick Of
-- statement:
--   Definitions and structural lemmas for Thick Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ThickOf.lean

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_54.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PhiMaps
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
set_option linter.overlappingInstances false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.W UpperTheory.V.CA UpperTheory.V.Pr.Thick
namespace UpperTheory.V.Pr
section Link
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
  {F : Frame l (ResidueField O)} {G : W.GFrame l} {r : W.Resid G O 3} (K : TwLink F r)
  {Q : Type} [CommRing Q] [Algebra O Q]
def twr (s : F.G0 →* Matrix (Fin 3) (Fin 3) Q) : G.G₀ →* Matrix (Fin 3) (Fin 3) Q where
  toFun g := algebraMap O Q (K.κ g) • s (K.π g)
  map_one' := by simp
  map_mul' g h := by rw [map_mul, map_mul, map_mul, Units.val_mul, map_mul, smul_mul_smul_comm]
end Link
end UpperTheory.V.Pr
end


