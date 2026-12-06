-- Prove2me | solution 1 for GlobalTheory.TypeAsm.InjProof.injC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:40:03.631803+00:00
-- url     : https://prove2.me/submissions/2447570a-ed40-4c33-959b-87c5b3ea8f82

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_62.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqCHolds
import Definitions.hex_c2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProofStatement
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Definitions.hex_de.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDeterminedByFrameClassAndIsometry
import Theorems.hex_03.hex_00.Thm_GlobalTheory_DegAsm_AdaptInv_sitesCommonSpace_v0_eq_Vp
import Theorems.hex_43.hex_05.Thm_GlobalTheory_DegAsm_AdaptInv_x_eq
import Theorems.hex_f4.hex_7e.Thm_GlobalTheory_DegCnt_NFGeom_full
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_T_equivFramesSameSecondLatticeFiber_proof
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_TypeAsm_InjProof_B_sw
import Theorems.hex_81.hex_30.Thm_GlobalTheory_TypeAsm_InjProof_core
import Theorems.hex_b9.hex_84.Thm_GlobalTheory_TypeAsm_InjProof_fix_X
import Theorems.hex_0b.hex_24.Thm_GlobalTheory_TypeAsm_InjProof_fixedFrameOfWord_isotropicSpan_eq
import Theorems.hex_f7.hex_87.Thm_GlobalTheory_TypeAsm_InjProof_of_orth
import Theorems.hex_5f.hex_84.Thm_GlobalTheory_TypeAsm_InjProof_orth_of
import Theorems.hex_40.hex_5e.Thm_GlobalTheory_TypeAsm_eqC_holds
import Theorems.hex_e8.hex_fe.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_NLam_symm_6da755d1960d
import Theorems.hex_82.hex_e0.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_NLam_trans_64930ef628e1
import Theorems.hex_3d.hex_b4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_X_2a62ab3d94ee
import Theorems.hex_86.hex_ca.Thm_P2M_GlobalTheory_TypeAsm_InjProof_Ft_e__d033dea14050
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.InjProof
open Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : InjC := by
  intro D large₂ X Y u hStd W HW hEmb t₁ t₂ hN hlam hEqv h hH₁ hH₂
  obtain ⟨N, hd, hS, hS'⟩ := hN
  obtain ⟨hEq', n, a, hnL, ha_isom, ha_gmap, ha_fix, n', hn'L, hlin⟩ := GlobalTheory.T.equivFramesSameSecondLatticeFiber_proof D large₂ X Y u hStd t₁ t₂ hlam hEqv
  have hXF := fixedFrameOfWord_isotropicSpan_eq (X := X) u

  have hI : ∀ x ∈ (F0 X u).X, (∀ v ∈ V0 (F0 X u) (Ft t₁), (HV D).B v x = 0) → x ∈ (Ft t₁).X := by
    intro x hx hperp
    have hfull := (GlobalTheory.DegCnt.NFGeom.full N).2.2.2.2.2.1
    rw [GlobalTheory.DegAsm.AdaptInv.x_eq hS] at hfull
    rw [GlobalTheory.DegAsm.AdaptInv.sitesCommonSpace_v0_eq_Vp hS hS'] at hfull
    have := ((hfull x hx).1 hperp).2
    rwa [GlobalTheory.DegAsm.AdaptInv.x_eq hS'] at this
  have hnX : ∀ x ∈ (F0 X u).X, n x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X hnL
  have hnsX : ∀ x ∈ (F0 X u).X, n.symm x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X (Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_symm hnL)
  have hn'X : ∀ x ∈ (F0 X u).X, n' x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X hn'L
  have hn'sX : ∀ x ∈ (F0 X u).X, n'.symm x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X (Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_symm hn'L)
  have hnP : ∀ x, (∀ b : Fin D.R.rS, (HV D).B ((F0 X u).e b.castSucc) x = 0) → n x - x ∈ (F0 X u).X := by
    intro x hx; rw [hXF]; exact hnL.2.2 x (orth_of u hx)
  have hnsP : ∀ x, (∀ b : Fin D.R.rS, (HV D).B ((F0 X u).e b.castSucc) x = 0) → n.symm x - x ∈ (F0 X u).X := by
    intro x hx; rw [hXF]; exact (Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_symm hnL).2.2 x (orth_of u hx)
  have hn'P : ∀ x, (∀ b : Fin D.R.rS, (HV D).B ((F0 X u).e b.castSucc) x = 0) → n' x - x ∈ (F0 X u).X := by
    intro x hx; rw [hXF]; exact hn'L.2.2 x (orth_of u hx)
  have hn : ∀ x y, (HV D).B (n x) (n y) = (HV D).B x y := fun x y => hnL.1.1 y x
  have hG₂ : ∀ c, (Ft t₂).e c = n (t₁.lin (a (n' ((F0 X u).e c)))) := by
    intro c; rw [Ft_e', hlin]; rfl
  have hemb : ∀ w : W, ∀ c, (HV D).B ((F0 X u).e c) (W.subtype w) = 0 :=
    fun w => (hEmb.2 _).2 (Submodule.mem_sup_left ⟨w, rfl⟩)
  have hkey : ∀ w : W, a (w : (VS D).V) - w ∈ (F0 X u).X := by
    intro w
    obtain ⟨y₁, hy₁, hy₁p, hy₁v⟩ := hH₁ w
    obtain ⟨y₂, hy₂, hy₂p, hy₂v⟩ := hH₂ w
    have hy₂v' : y₂ - n (t₁.lin (a (n' (W.subtype w)))) ∈ (Ft t₂).X := by
      rw [hlin] at hy₂v; exact hy₂v
    exact core (F0 X u) (Ft t₁) (Ft t₂) t₁.lin n n' a (Ft_e' t₁) hG₂ hn hnX hnP hnsX hnsP hn'X hn'P hn'sX
      ha_fix hI (hemb w) (hemb (h w)) hy₁ hy₁p hy₁v hy₂ hy₂p hy₂v'

  have hafX : ∀ x ∈ (F0 X u).X, a x = x := fun x hx => fix_X (a : (VS D).V →ₗ[D.host.E] (VS D).V) ha_fix hx
  have haL : a ∈ NLam t₁.lam' (lf D (X.Fu u)) := by
    refine ⟨⟨ha_isom, ha_gmap⟩, fun j x hx => ?_, fun x hx => ?_⟩
    · have hxX : x ∈ (F0 X u).X := by
        rw [hXF]
        refine (Submodule.span_mono ?_) hx
        rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
      rw [hafX x hxX, sub_self]; exact Submodule.zero_mem _
    · have hxP := of_orth u hx
      set F := F0 X u
      have hzz : (HV D).B F.z F.z ≠ 0 := by rw [FlagD.z, F.zz]; exact neg_ne_zero.2 F.hT
      set c := (HV D).B x F.z / (HV D).B F.z F.z
      set x' := x - c • F.z
      have hx'c : ∀ k, (HV D).B (F.e k) x' = 0 := by
        intro k
        refine B_sw ?_
        refine Fin.lastCases ?_ (fun b => ?_) k
        · change (HV D).B x' F.z = 0
          simp only [x', c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          field_simp
          ring
        · simp only [x', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          have hz0 : (HV D).B F.z (F.e b.castSucc) = 0 := B_sw (F.zperp b)
          rw [B_sw (hxP b), hz0]
          simp
      obtain ⟨y, hy, x0, hx0, hyx⟩ := Submodule.mem_sup.1 ((hEmb.2 x').1 hx'c)
      obtain ⟨w, rfl⟩ := hy
      have hz : a F.z = F.z := ha_fix (Fin.last _)
      have ex : x = W.subtype w + x0 + c • F.z := by rw [hyx]; simp [x']
      have : a x - x = a (W.subtype w) - W.subtype w := by
        rw [ex, map_add, map_add, map_smul, hz, hafX x0 hx0]; abel
      rw [this, ← hXF]
      exact hkey w
  refine GlobalTheory.TypeAsm.eqC_holds D X Y u t₁ t₂ hlam hEq' ⟨n, hnL, n'.trans a,
    Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_trans hn'L haL, ?_⟩
  rw [hlin]
  ext x; rfl
