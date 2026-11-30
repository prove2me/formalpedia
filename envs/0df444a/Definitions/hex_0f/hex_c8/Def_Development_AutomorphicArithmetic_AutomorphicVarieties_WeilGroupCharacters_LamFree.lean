-- Prove2me | Definitions.hex_0f.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamFree
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamFree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:46:14.376982+00:00
-- url     : https://prove2.me/theorems/0fc8ef8e-44d5-4590-8078-08a451627464
-- title:
--   Lam Free
-- statement:
--   Definitions and structural lemmas for Lam Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/LamFree.lean

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_17.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamZl
import Definitions.hex_b0.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamFactor
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_ec.hex_05.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfOpenSet
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
def lam_fst (l : ℕ) [Fact l.Prime] (d : ℕ) :
    Multiplicative ((Fin d → ℤ_[l]) × ℤ_[l]) →* Multiplicative (Fin d → ℤ_[l]) where
  toFun x := Multiplicative.ofAdd x.toAdd.1
  map_one' := rfl
  map_mul' _ _ := rfl
noncomputable def lam_inl (l : ℕ) [Fact l.Prime] (d : ℕ) :
    Multiplicative (Fin d → ℤ_[l]) →* Multiplicative ((Fin d → ℤ_[l]) × ℤ_[l]) where
  toFun x := Multiplicative.ofAdd (x.toAdd, 0)
  map_one' := rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp


