-- Prove2me | Definitions.hex_06.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DiagEq
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DiagEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:21:02.140224+00:00
-- url     : https://prove2.me/theorems/06438ec9-31f5-5841-9d37-eb941851ce6e
-- title:
--   Diag Eq
-- statement:
--   Definitions and structural lemmas for Diag Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/DiagEq.lean

import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_21.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_MapDiagonalRepMatrixEq
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia UpperTheory.V.Pr
namespace UpperTheory.V.UnitaryThreeInertia
theorem de_mul' {R D : Type} [CommRing R] [Group D] (r : D →* GG 3 R) (g h : D) (hg : (r g).right = 1) :
    (r (g * h)).mat = (r g).mat * (r h).mat := by
  simp [GG.mat, hg]
theorem de_mul {R D : Type} [CommRing R] [Group D] {η : D →* ℤˣ} {r : D →* GG 3 R} (hm : HasMult η r)
    (hT : Upper η r ∨ Lower η r) (g h : D) (hg : η g = 1) (hh : η h = 1) (a : Fin 3) :
    (r (g * h)).mat a a = (r g).mat a a * (r h).mat a a := by
  rw [de_mul' r g h ((hm g).trans hg), Matrix.mul_apply]
  refine Finset.sum_eq_single a (fun c _ hc => ?_) (fun hn => absurd (Finset.mem_univ a) hn)
  have h1 : wt a c < 0 ∧ 0 < wt c a ∨ 0 < wt a c ∧ wt c a < 0 := by
    have : (c : ℕ) ≠ a := fun e => hc (Fin.ext e)
    simp only [wt, wt1]; omega
  rcases hT with hT | hT <;> rcases h1 with h1 | h1
  · rw [hT g hg a c h1.1, zero_mul]
  · rw [hT h hh c a h1.2, mul_zero]
  · rw [hT h hh c a h1.2, mul_zero]
  · rw [hT g hg a c h1.1, zero_mul]
def kap {R D : Type} [CommRing R] [Group D] (η : D →* ℤˣ) (r : D →* GG 3 R) (hm : HasMult η r)
    (hT : Upper η r ∨ Lower η r) (a : Fin 3) : η.ker →* R where
  toFun g := (r g).mat a a
  map_one' := by simp [GG.mat]
  map_mul' g h := by
    rw [Subgroup.coe_mul, de_mul hm hT _ _ g.2 h.2]
end UpperTheory.V.UnitaryThreeInertia


