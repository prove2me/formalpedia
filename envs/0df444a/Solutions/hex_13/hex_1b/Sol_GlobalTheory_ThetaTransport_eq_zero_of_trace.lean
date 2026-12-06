-- Prove2me | solution 1 for GlobalTheory.ThetaTransport.eq_zero_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:22:38.386167+00:00
-- url     : https://prove2.me/submissions/57a22f92-e7a8-48eb-8584-88a5d645cab2

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_48.hex_e6.Thm_GlobalTheory_ThetaTrace_IsMulPull_exists_isRigIso
import Theorems.hex_89.hex_d7.Thm_GlobalTheory_ThetaTrace_mem_transKer
import Theorems.hex_a5.hex_1c.Thm_GlobalTheory_ThetaTrace_mem_transKer_mulT
import Theorems.hex_a6.hex_e1.Thm_GlobalTheory_ThetaTraceTest_sec_eq_of_surjective
import Theorems.hex_3e.hex_d7.Thm_GlobalTheory_ThetaTransport_eq_zero_of_chars
import Theorems.hex_96.hex_47.Thm_GlobalTheory_ThetaTransport_exists_quotGen
import Theorems.hex_f3.hex_b1.Thm_GlobalTheory_ThetaTransport_isIntegral_gx
import Theorems.hex_93.hex_90.Thm_GlobalTheory_ThetaTransport_mulT_props
import Theorems.hex_23.hex_a6.Thm_GlobalTheory_ThetaTransport_transl_quot
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_6f.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_translPt_eq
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
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
end General
end GlobalTheory.ThetaTrace
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
section Kernel
variable {A} {T : Over S}
end Kernel
end General
end GlobalTheory.ThetaTrace
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
section Kernel
variable {A} {T : Over S}
end Kernel
end General
end GlobalTheory.ThetaTrace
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport
open GlobalTheory.CechPic GlobalTheory.HeckePoint GlobalTheory.HeckeCompare GlobalTheory.HeckePointLaw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {x x' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} {p : ℕ}
variable {β : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ ((p : ℤ) ^ 2))} {s : LB.Sec (PPx x)}
  {s₁ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk x))}
theorem solution (hp : 1 ≤ p) (hβ : β.IsGen) (hs : IsMulPull _ Xo.univ.t.PP p s s₁) {n : ℕ}
    {c : Fin n → (Over.mk x ⟶ Xo.univ.t.G)} (hc : IsRepsModTors (transKer _ Ψ) p c)
    (h : ∀ (r : Gx x ⟶ Gx x) z J, Good Xo.univ.t.PP.L z J →
      ∑ i, ((val β (r ≫ (translT _ (c i)).left) z J)⁻¹).val *
        sv _ Xo.univ.t.PP s₁ (r ≫ (translT _ (c i)).left) z J = 0) (j) : s.f j = 0 := by
  obtain ⟨α, hα, hc'⟩ := hs.exists_isRigIso
  obtain ⟨g, hg, hv⟩ := exists_quotGen hα.2.1 hβ
  obtain ⟨i, -⟩ := hc.2 1 (Subgroup.one_mem _)
  have := isIntegral_gx x
  obtain ⟨-, -, i₃⟩ := mulT_props x hp
  let m : Gx x ⟶ Gx x := (mulT Xo.univ.t.G (Over.mk x) p).left
  have tt : ∀ a b : Over.mk x ⟶ Xo.univ.t.G, (translT _ a).left ≫ (translT _ b).left = (translT _ (a * b)).left :=
    fun a b => by rw [mul_comm, translT_mul, Over.comp_left]
  have : Surjective (translT _ (c i)).left := by
    have : Surjective ((translT _ (c i)⁻¹).left ≫ (translT _ (c i)).left) := by
      rw [tt, inv_mul_cancel, translT_one]; exact inferInstanceAs (Surjective (𝟙 _))
    exact Surjective.of_comp (translT _ (c i)⁻¹).left _
  have key : s = SecM.toSec _ 0 := by
    refine ThetaTraceTest.sec_eq_of_surjective (L := Xo.univ.t.PP) ((translT _ (c i)).left ≫ m) fun z J hJ => ?_
    let v := fun b : Over.mk x ⟶ Xo.univ.t.G => val g (translT Xo.univ.t.G b).left z J
    refine (eq_zero_of_chars (G := transKer Xo.univ.t.G m) (fun i a => v (a * c i) * (v a)⁻¹) (fun i a => ?_)
      (fun i j e => ?_) (fun i => sv _ Xo.univ.t.PP s ((translT _ (c i)).left ≫ m) z J) (fun a => ?_) i).trans ?_
    · obtain ⟨u, hu⟩ := (transl_quot hp hg (hc.1 i) z hJ v fun _ => rfl).1 a ((mem_transKer_mulT p _).1 a.2)
      exact ⟨u, fun b => hu b⟩
    · refine (hc.2 _ (hc.1 i)).unique (by simp) ((transl_quot hp hg ((transKer _ Ψ).mul_mem (hc.1 i)
        ((transKer _ Ψ).inv_mem (hc.1 j))) z hJ v fun _ => rfl).2 (c j) fun a ha => ?_)
      have e' := congrArg Additive.ofMul (e ⟨a, (mem_transKer_mulT p a).2 ha⟩)
      rw [_root_.mul_assoc a, mul_comm (c j), inv_mul_cancel_right]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, OneMemClass.coe_one, _root_.one_mul] at e' ⊢
      linear_combination (norm := abel) e'
    · have e := congrArg (((v a)⁻¹).val * ·) (h (translT _ a.1).left z J hJ)
      simp only [Finset.mul_sum, mul_zero] at e
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
      have e₁ : (translT _ (a.1 * c i)).left ≫ m = (translT _ (c i)).left ≫ m := by
        rw [translT_mul, Over.comp_left, Category.assoc, mem_transKer.1 a.2]
      rw [tt, hc'.val _ z hJ, e₁]
      simp only [v, hv _ _ z J hJ, Units.val_mul]
      ring
    · exact ((gs_eq _ _ _ (hJ.mem (fun _ : Fin 1 => (snd (Over.mk x) Xo.univ.t.G).left) _) _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _))).symm
  rw [key]; rfl
