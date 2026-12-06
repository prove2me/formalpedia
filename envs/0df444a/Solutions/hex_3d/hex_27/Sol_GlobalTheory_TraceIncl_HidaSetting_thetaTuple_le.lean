-- Prove2me | solution 1 for GlobalTheory.TraceIncl.HidaSetting.thetaTuple_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:28:43.139458+00:00
-- url     : https://prove2.me/submissions/ed9fe47d-e7e7-4ee6-a037-74f20e491fff

import Mathlib
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InjAndRatOfLi
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_07.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralEqSumOfSurjective
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueCharIsOfFinOrder
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlDetEqOneOfMemUnip
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKernelFiniteAdelicLawsStatement
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Theorems.hex_8b.hex_80.Thm_GlobalTheory_LevelCharOrder_levEnv_chi_isOfFinOrder
import Theorems.hex_82.hex_bf.Thm_GlobalTheory_T_thetaKernelFiniteAdelic_laws
import Theorems.hex_64.hex_95.Thm_GlobalTheory_TraceIncl_HidaSetting_adForm_theta_trU
import Theorems.hex_3f.hex_76.Thm_GlobalTheory_TraceIncl_HidaSetting_j_inj_rat
import Theorems.hex_22.hex_ec.Thm_GlobalTheory_TraceIncl_LatSys_exists_trace
import Theorems.hex_bd.hex_35.Thm_GlobalTheory_TraceIncl_eq_of_low
import Theorems.hex_b5.hex_4e.Thm_GlobalTheory_TraceIncl_exists_int_smul
import Theorems.hex_f4.hex_7d.Thm_GlobalTheory_TraceIncl_exists_latSys
import Theorems.hex_e7.hex_6c.Thm_GlobalTheory_TraceIncl_exists_src_trU
import Theorems.hex_53.hex_d7.Thm_GlobalTheory_TraceIncl_kernelLaws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling GlobalTheory.PresBasic
namespace GlobalTheory.TraceIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section Lattices
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m} {t : T0}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
namespace HidaSetting
variable (h : HidaSetting R i t)
include h
theorem kern_fin {g : GA D (Vc D i)} (hg : g ∈ GfC (Vc D i)) (w : (R.cV i).W) (v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ) :
    kern R i t (fin _ g) w v = singleSeries R i (R.ωP i t) (R.vP i t) g w v := by
  have e := (GlobalTheory.T.thetaKernelFiniteAdelic_laws R i t h.models.inf h.models.cV h.thP.ωP h.thP.pt_theta h.thP.ioP h.typ).1 g
  refine (congrFun (LinearMap.congr_fun e w) v).trans ?_
  exact congrArg (fun w' => singleSeries R i (R.ωP i t) (R.vP i t) g w' v)
    (LinearMap.congr_fun ((h.models.cV i).1 _ (inv_mem hg)) w)
end HidaSetting
end Lattices
end GlobalTheory.TraceIncl
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling GlobalTheory.PresBasic
open GlobalTheory GlobalTheory.TraceIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m} {t : T0}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
open GlobalTheory.TraceIncl.HidaSetting
variable (h : HidaSetting R i t)
include h
theorem solution {θ} (hθ : OnTies.IsClassSum R i t U ψ ph θ) :
    thetaTuple R i U ψ ph t ≤ ((A.MtCSD i t).lvlNab (A.leftGroupActionLift i t) U ψ).map (θ.restrictScalars (𝓞 D.what₂.LL)) := by
  rcases subsingleton_or_nontrivial (Fin (R.nW i) → D.what₂.LL) with hs | hs
  · exact fun x _ => Subsingleton.elim 0 x ▸ Submodule.zero_mem _
  refine Submodule.span_le.2 fun x hx => ?_
  obtain ⟨g, hg, w, ⟨gramR, c0R, c0L, hT, P, hP, rfl⟩, hx⟩ := hx
  obtain ⟨e, r, h1, hL⟩ := exists_latSys (i := i) (t := t) h.lev hT
  obtain ⟨f, hf, j, hj⟩ := hL.exists_trace (GlobalTheory.LevelCharOrder.levEnv_chi_isOfFinOrder _ _ _) (kernelLaws h.models h.thP h.typ) (h := fin _ g) (x := e.symm P)
    (Submodule.mem_comap.2 ((e.apply_symm_apply P).symm ▸ hP : e (e.symm P) ∈ nabAtr (labLL D) (lamV D i) _))
  obtain ⟨y, hy, ey⟩ := exists_src_trU i t U ψ h.act hf
  have hw : (presV R i t).coef (e.symm P) = c0L i P := (h1 _).trans (congrArg (c0L i) (e.apply_symm_apply P))
  have key : (R.FW i).j (sg0 D A) x = ((((envV R i t).χ j)⁻¹ : ℂˣ) : ℂ) • (R.FW i).j (sg0 D A) (θ y) := by
    refine eq_of_low h.models.HW h.ext fun v => ?_
    have e1 : singleSeries R i (R.ωP i t) (R.vP i t) g (c0L i P) v =
        ((((envV R i t).χ j)⁻¹ : ℂˣ) : ℂ) • clSum (presV R i t) (kern R i t) f v :=
      (h.kern_fin hg _ v).symm.trans ((congrArg (fun w' => kern R i t (fin _ g) w' v) hw.symm).trans (congrFun hj v))
    have e2 := (hx v).trans (congrArg (fun F => ph • levelTrace R i U ψ F) e1)
    rw [(levelTrace R i U ψ).map_smul, smul_comm, ← h.adForm_theta_trU hθ ey] at e2
    exact e2.trans (DFunLike.congr_fun ((R.HW i (sg0 D A)).e.map_smul _ _) _).symm
  obtain ⟨a, ha⟩ := exists_int_smul _ h.j_inj_rat.1 h.j_inj_rat.2 (GlobalTheory.LevelCharOrder.levEnv_chi_isOfFinOrder _ _ _ j).inv key
  refine ⟨a • y, Submodule.smul_mem _ a hy, ?_⟩
  rw [ha, map_smul]
  rfl
