-- Prove2me | Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:43.965604+00:00
-- url     : https://prove2.me/theorems/db2a3910-e1cc-5c78-8cc7-8ae3fac4276e
-- title:
--   Geometric Fibre Cohomology Constant
-- statement:
--   Definitions and structural lemmas for Geometric Fibre Cohomology Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
namespace UpperTheory.Cb.BimoduleProjections
def Same (q : ℕ) (i : ℤ) {B Y0 Y1 : Scheme.{0}} (p : Y0 ⟶ B) (g : Y1 ⟶ Y0) {S S' : Scheme.{0}} (t : S ⟶ B)
    (t' : S' ⟶ B) : Prop :=
  (∀ m, Subsingleton (Ht q (sch.obj (pullback p t)) m i) ↔ Subsingleton (Ht q (sch.obj (pullback p t')) m i)) ∧
  (∀ m, pl q i (fibMap g p t) m = 0 ↔ pl q i (fibMap g p t') m = 0) ∧
  (Function.Bijective (pl q i (pullback.snd (g ≫ p) t) 0) ↔ Function.Bijective (pl q i (pullback.snd (g ≫ p) t') 0))
section
variable {q : ℕ} {i : ℤ} {B Y0 Y1 : Scheme.{0}} {p : Y0 ⟶ B} {g : Y1 ⟶ Y0}
end
abbrev bm {Y B S S' : Scheme.{0}} (p : Y ⟶ B) (t : S ⟶ B) (a : S' ⟶ S) : pullback p (a ≫ t) ⟶ pullback p t :=
  pullback.map p (a ≫ t) p t (𝟙 _) a (𝟙 _) (by simp) (by simp)
end UpperTheory.Cb.BimoduleProjections
end


