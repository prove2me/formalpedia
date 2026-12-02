-- Prove2me | Definitions.hex_9d.hex_01.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsH1MuOfLocallyUnitTimesPower
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsH1MuOfLocallyUnitTimesPower
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T10:41:23.1093+00:00
-- url     : https://prove2.me/theorems/9d012446-f264-561e-a453-550a996806db
-- title:
--   Exists H1 Mu Of Locally Unit Times Power
-- statement:
--   Definitions and structural lemmas for Exists H1 Mu Of Locally Unit Times Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsH1MuOfLocallyUnitTimesPower.lean

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_a0.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsH1MuGlueOfCompatible
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GroundTheory.FunctionField UpperTheory.Et.Sel LateralTheory.E.E4
open scoped TensorProduct
namespace UpperTheory.PicGlue
variable {X : Scheme.{0}}
theorem top_le (V : X.Opens) : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
theorem top_pre {A B : Scheme.{0}} (f : A ⟶ B) : (⊤ : A.Opens) ≤ f ⁻¹ᵁ (⊤ : B.Opens) :=
  fun _ _ => trivial
noncomputable def rho (V : X.Opens) : Γ(X, V) →+* Γ(V.toScheme, ⊤) :=
  (V.ι.appLE V ⊤ (top_le V)).hom
end UpperTheory.PicGlue
namespace UpperTheory.PicGlue
variable {X : Scheme.{0}}
noncomputable def tr (V : X.Opens) (v : (Γ(X, V))ˣ) : (Γ(V.toScheme, ⊤))ˣ :=
  Units.map (rho V).toMonoidHom v
noncomputable def resU {U V : X.Opens} (e : V ≤ U) (v : (Γ(X, U))ˣ) : (Γ(X, V))ˣ :=
  Units.map (X.presheaf.map (homOfLE e).op).hom.toMonoidHom v
end UpperTheory.PicGlue


