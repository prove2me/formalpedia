-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.kg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:04:30.489408+00:00
-- url     : https://prove2.me/submissions/7f5e30f8-9433-4029-9427-3289f9314462

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
import Theorems.hex_45.hex_ce.Thm_Formalism_L2_SG_Pf_UnipB_kset_apply
import Theorems.hex_7f.hex_0f.Thm_Formalism_L2_SG_Pf_kset_mul
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_mul
import Theorems.hex_e9.hex_a0.Thm_Formalism_L2_SG_PoincareInHH_Cut_kset_mul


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
theorem _root_.solution {g : ℕ} {a b : X.B.I.Gf} (ha : a ∈ X.B.I.Kg g) (hb : b ∈ X.B.I.Kg g) : a * b ∈ X.B.I.Kg g := by
  refine ⟨kset_mul X ha.1 hb.1, fun y hy => ?_⟩
  obtain ⟨z1, hz1, e1⟩ := hb.2 y hy
  obtain ⟨z2, hz2, e2⟩ := ha.2 y hy
  refine ⟨X.B.I.fmat a *ᵥ z1 + z2, add_mem ((kset_apply X ha.1 z1).1 hz1) hz2, ?_⟩
  have e : X.B.I.fmat (a * b) - 1 = X.B.I.fmat a * (X.B.I.fmat b - 1) + (X.B.I.fmat a - 1) := by
    rw [Cut.fmat_mul, Matrix.mul_sub, Matrix.mul_one]; abel
  rw [e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, e1, e2, Matrix.mulVec_smul, smul_add]
end Formalism.L2.SG.Pf.UnipB
