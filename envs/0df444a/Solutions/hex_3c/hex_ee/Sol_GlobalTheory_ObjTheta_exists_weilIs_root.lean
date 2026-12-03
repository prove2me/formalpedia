-- Prove2me | solution 1 for GlobalTheory.ObjTheta.exists_weilIs_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:05:59.249288+00:00
-- url     : https://prove2.me/submissions/c7453a80-4bd5-4e1f-b1e1-baddcc001c31

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_41.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivStdSymp
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsWeilIsRoot
import Theorems.hex_d2.hex_b7.Thm_GlobalTheory_AbSquare_square_local
import Theorems.hex_85.hex_4c.Thm_GlobalTheory_CommutatorPairing_exists_weilIs
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_8e.hex_0d.Thm_GlobalTheory_KerPow_exists_theta
import Theorems.hex_27.hex_6f.Thm_GlobalTheory_KerPow_locGen_iff
import Theorems.hex_01.hex_57.Thm_GlobalTheory_KerPow_locGen_theta_iff
import Theorems.hex_f8.hex_11.Thm_GlobalTheory_weilIs_mul_left
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ObjTheta
namespace GlobalTheory.ObjTheta
theorem _root_.solution (hG : Out.GlobalFnsSt) {S : Scheme.{0}} (P : Out.PolAV S) (t : LB.Gen (Theta P.A P.L))
    (ht : t.IsGen) (n : ℕ) {T : Over S} {x y : T ⟶ P.A} (hx : x ^ n = 1) (hy : y ^ n = 1) :
    ∃ c : Γ(T.left, ⊤)ˣ, Out.WeilIs P.A P.L n x y c ∧ c ^ n = 1 := by
  have := P.isAb.comm
  have loc : ∀ z : T ⟶ P.A, z ^ n = 1 → ∀ p : T.left, ∃ V : T.left.Opens, p ∈ V ∧
      ∃ θ : Out.ThetaGrp P.A P.L n (Out.overRes V), θ.pt = Out.overResι V ≫ z := fun z hz p => by
    obtain ⟨V, hV, H⟩ := (KerPow.locGen_theta_iff P.isLB P.ktriv
      (fun a c => (KerPow.locGen_iff _ _ _).1 (AbSquare.square_local P.isLB t ht T a c)) z n).2 hz p
    exact ⟨V, hV, KerPow.exists_theta z n V H⟩
  obtain ⟨c, hc⟩ := CommutatorPairing.exists_weilIs hG P.isAb P.isLB (loc x hx) (loc y hy)
  have pw : ∀ m : ℕ, Out.WeilIs P.A P.L n (x ^ (m + 1)) y (c ^ (m + 1)) := fun m => by
    induction m with
    | zero => rw [zero_add, pow_one, pow_one]; exact hc
    | succ m ih => rw [pow_succ x (m + 1), pow_succ c (m + 1)]; exact weilIs_mul_left hG S P n T _ _ _ _ _ ih hc
  have e := pw n
  rw [pow_succ x, hx, _root_.one_mul] at e
  have := CommutatorPairing.weilIs_unique hG P.isAb P.isLB e hc
  rw [pow_succ, mul_eq_right] at this
  exact ⟨c, hc, this⟩
end GlobalTheory.ObjTheta
