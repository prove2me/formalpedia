-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.kg_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:03:59.891345+00:00
-- url     : https://prove2.me/submissions/d2b15840-4b93-4d07-adf5-98eb70b57469

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
import Theorems.hex_45.hex_ce.Thm_Formalism_L2_SG_Pf_UnipB_kset_apply
import Theorems.hex_20.hex_2c.Thm_Formalism_L2_SG_Pf_kset_inv
import Theorems.hex_7f.hex_0f.Thm_Formalism_L2_SG_Pf_kset_mul
import Theorems.hex_0a.hex_8a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_inv_mul
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_mul
import Theorems.hex_55.hex_a9.Thm_Formalism_L2_SG_PoincareInHH_Cut_kset_inv
import Theorems.hex_e9.hex_a0.Thm_Formalism_L2_SG_PoincareInHH_Cut_kset_mul
import Theorems.hex_53.hex_d2.Thm_PI_SymDistWork_kset_inv
import Theorems.hex_f0.hex_7f.Thm_PI_WAU_B_fmat_inv_mul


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
theorem _root_.solution {g : ℕ} {a x : X.B.I.Gf} (ha : a ∈ X.B.I.Kg g) (hx : x ∈ X.B.I.Kset) :
    x⁻¹ * a * x ∈ X.B.I.Kg g := by
  refine ⟨kset_mul X (kset_mul X (kset_inv X hx) ha.1) hx, fun y hy => ?_⟩
  have hxy : X.B.I.fmat x *ᵥ y ∈ X.B.I.Lf := (kset_apply X hx y).1 hy
  obtain ⟨z, hz, e⟩ := ha.2 _ hxy
  refine ⟨X.B.I.fmat x⁻¹ *ᵥ z, (kset_apply X (kset_inv X hx) z).1 hz, ?_⟩
  have e2 : X.B.I.fmat (x⁻¹ * a * x) - 1 = X.B.I.fmat x⁻¹ * (X.B.I.fmat a - 1) * X.B.I.fmat x := by
    rw [Cut.fmat_mul, Cut.fmat_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Cut.fmat_inv_mul]
  rw [e2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul]
end Formalism.L2.SG.Pf.UnipB
