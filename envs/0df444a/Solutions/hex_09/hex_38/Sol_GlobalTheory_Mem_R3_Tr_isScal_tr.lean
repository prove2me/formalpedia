-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.isScal_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:15:37.918928+00:00
-- url     : https://prove2.me/submissions/5b2189fe-736e-40a1-b9aa-9ef9360afce1

import Mathlib
import Definitions.hex_c9.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartEq
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_1b.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Wp3ApplyEqSqMulSubSqMul
import Theorems.hex_74.hex_97.Thm_GlobalTheory_Mem_R3_Tr_realAdelicInertTransport_typeRows_eq
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Mem_R3_Tr_wp3_apply_eq_sq_mul_sub_sq_mul
import Theorems.hex_18.hex_22.Thm_GlobalTheory_Mem_R3_Tr_parts_eq
import Theorems.hex_8b.hex_0d.Thm_GlobalTheory_Mem_R3_Tr_toCx3_eq
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
variable {A : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T a.D.R.m} (R : RealDat3 a.D A Ks) (F : Face3 a.D A)
variable {R F}
namespace GlobalTheory.Mem.R3.Tr
theorem _root_.solution (h : R.IsScal F) : letI := alg b iK; (real3 b R).IsScal (face3 b F) := by
  letI := alg b iK
  constructor
  case lam0 => ((exact ((cast (congrArg (fun W : type_of% R.Wp3 => ∀ i t p (l : ℝ), W i p ≠ ⊥ →
      (∀ x ∈ W i p, R.thG i t (LinearMap.adjoint (R.thG i t) x) = (l : ℂ) • x) → R.lam3 i t p A.A.v0 = l) (wp3_apply_eq_sq_mul_sub_sq_mul b R)) (((by (exact (h.lam0)))))))))
  case kap => ((exact ((cast (congrArg (fun E : type_of% R.EEp3 => ∀ κ : ℝ,
      Lift.IsKap a.D.R.m (fun t => R.Th t ∘ₗ LinearMap.adjoint (R.Th t)) E R.lamN κ →
      (∃ t p, E p ≠ ⊥ ∧ ∏ j ∈ Finset.Icc 1 a.D.R.m, R.lamN t j p ≠ 0) → R.kap = κ) (realAdelicInertTransport_typeRows_eq b R)) (((by (exact (h.kap)))))))))
  case off => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => ∀ i p v (l : ℝ), v ≠ A.A.v0 → partAtW F X i p v →
      (∀ x, X.tC F.cr false i A.A.μ0 (Cx.cpt A.A.v0.embedding x) ∈ X.Wp i p → ∀ y,
        inner ℂ (X.wC false i v (Cx.cpt v.embedding ((X.liftMat F.cr false i A.A.μ0).mulVec x)))
            (X.wC false i v (Cx.cpt v.embedding ((X.liftMat F.cr false i A.A.μ0).mulVec y))) =
          ((l : ℝ) : ℂ) * Formalism.HermitianLatticesTheory.majAt (Pi.basisFun a.D.what₂.LL _) ((Cx.lv (F.fc X.zs) false).XT i A.A.μ0) v x y) →
      R.lam3 i A.A.μ0 p v = l) (toCx3_eq b R F)) (((by (exact (h.off)))))))))
  case abs0 => ((exact ((cast (congrArg (fun u : Parts R => ∀ i t p, u.2.2 i p = ⊥ →
      R.lam3 i t p A.A.v0 = Real.exp ((F.Zsc (cxW R F u).zs).l6m i)) (parts_eq b R F)) (((by (exact (h.abs0)))))))))
  case abs => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => ∀ i p v, v ≠ A.A.v0 → ¬ partAtW F X i p v →
      R.lam3 i A.A.μ0 p v = Real.exp ((F.Zsc X.zs).l6m i)) (toCx3_eq b R F)) (((by (exact (h.abs)))))))))
  case tup => exact (by with_unfolding_all exact (h.tup :))
end GlobalTheory.Mem.R3.Tr
