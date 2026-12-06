-- Prove2me | solution 1 for GlobalTheory.BranchFormula.statement_of_branching
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:26.006786+00:00
-- url     : https://prove2.me/submissions/ce4ef5d4-affd-423d-ab13-6a5dbe1f4a06

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_fa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedLeadingTermSplitZMinor
import Definitions.hex_79.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EquivariantMapEqSmul
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsBasisAtBlock
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NonnegSubOfLt
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Theorems.hex_51.hex_5f.Thm_Formalism_BasicNotions_factSqStable
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_6d.hex_88.Thm_Formalism_L2_Col_nablaSq_eq_delSq
import Theorems.hex_bb.hex_a1.Thm_Formalism_L2_DIV_map_extremal
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone
import Theorems.hex_ff.hex_34.Thm_Formalism_L2_DIV_rhoK_coe
import Theorems.hex_ae.hex_75.Thm_GlobalTheory_BranchBasis_isBasisAt_block
import Theorems.hex_0f.hex_8e.Thm_GlobalTheory_BranchFormula_brAt_eq_pullback
import Theorems.hex_2a.hex_05.Thm_GlobalTheory_BranchFormula_brOne_mem
import Theorems.hex_da.hex_97.Thm_GlobalTheory_BranchFormula_brOne_sqAct
import Theorems.hex_af.hex_83.Thm_GlobalTheory_BranchFormula_brStd_mem_delStd
import Theorems.hex_93.hex_f4.Thm_GlobalTheory_BranchFormula_cBr_eq
import Theorems.hex_75.hex_11.Thm_GlobalTheory_BranchFormula_coefLast_eq_coeff
import Theorems.hex_2d.hex_e5.Thm_GlobalTheory_BranchFormula_equivariance
import Theorems.hex_b0.hex_67.Thm_GlobalTheory_BranchFormula_fockF_eq
import Theorems.hex_7d.hex_bb.Thm_GlobalTheory_BranchFormula_fockF_self_ne
import Theorems.hex_05.hex_15.Thm_GlobalTheory_BranchFormula_homogeneity
import Theorems.hex_a7.hex_0b.Thm_GlobalTheory_BranchFormula_isBlock_embGL
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_BranchFormula_isBlock_mul_lastGL
import Theorems.hex_dc.hex_29.Thm_GlobalTheory_BranchFormula_map_mem_delSq
import Theorems.hex_cc.hex_25.Thm_GlobalTheory_BranchFormula_map_xi
import Theorems.hex_65.hex_31.Thm_GlobalTheory_BranchFormula_normFock_smul
import Theorems.hex_d8.hex_0d.Thm_GlobalTheory_BranchFormula_projVV_coe
import Theorems.hex_a7.hex_31.Thm_GlobalTheory_BranchFormula_rename_snd_unit
import Theorems.hex_25.hex_29.Thm_GlobalTheory_BranchFormula_ten_unit
import Theorems.hex_4f.hex_29.Thm_GlobalTheory_BranchFormula_xiBr_eq
import Theorems.hex_b2.hex_57.Thm_GlobalTheory_BranchMembers_members
import Theorems.hex_93.hex_75.Thm_GlobalTheory_Branching_equivariant_map_eq_smul
import Theorems.hex_af.hex_eb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InterlacingEquivariance_interlace_iff
import Theorems.hex_65.hex_58.Thm_GlobalTheory_XiTopCoef_TopTerm_mul
import Theorems.hex_18.hex_d0.Thm_GlobalTheory_XiTopCoef_TopTerm_pow
import Theorems.hex_83.hex_e3.Thm_GlobalTheory_XiTopCoef_TopTerm_prod
import Theorems.hex_24.hex_6a.Thm_GlobalTheory_XiTopCoef_exp_eq
import Theorems.hex_a7.hex_b1.Thm_GlobalTheory_XiTopCoef_lp_zero
import Theorems.hex_6d.hex_c2.Thm_GlobalTheory_XiTopCoef_prod_shift
import Theorems.hex_c4.hex_6e.Thm_GlobalTheory_XiTopCoef_split_lp
import Theorems.hex_84.hex_86.Thm_GlobalTheory_XiTopCoef_weightedLeadingTerm_split_zMinor
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section NonVac
variable (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ}
end NonVac
end Formalism.L2.Col
end
end
section
open MvPolynomial NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance GlobalTheory.BranchFormula
noncomputable section
namespace GlobalTheory.XiTopCoef
section Top
variable {σ A : Type} [CommRing A] (w : σ → ℕ)
variable {w}
end Top
end GlobalTheory.XiTopCoef
end
end
section
open MvPolynomial NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance GlobalTheory.BranchFormula
noncomputable section
namespace GlobalTheory.XiTopCoef
variable (K : Type) [Field K] {N n : ℕ} (hN : N = n + 1)
theorem coefLast_xi : ∀ (K : Type) [Field K] (N n : ℕ) (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n), Br.Interlace hN lam sg → Br.SameShift lam sg → Br.coefLast (K := K) hN (Br.bExp hN (fun _ : Unit => lam) (fun _ : Unit => sg)) (rename (fun v : Fin N × Fin N => (((), v) : Unit × Fin N × Fin N)) (Br.xiBr K hN lam sg)) = rename (fun v : Fin n × Fin n => (((), v) : Unit × Fin n × Fin n)) (extremal K n sg) := by
  intro K _ N n hN lam sg hI hS
  have key := (TopTerm.prod (w := fun p : Unit × Fin n => p.2.val) Finset.univ fun i : Fin n =>
    ((TopTerm.C (lp K n (i.val + 1))).pow (Br.aBr hN lam sg i).toNat).mul
      ((weightedLeadingTerm_split_zMinor K hN i).pow (Br.bBr hN lam sg i).toNat)).1
  rw [coefLast_eq_coeff, Br.xiBr, map_prod, map_prod]
  simp only [map_mul, map_pow]
  have hsp : ∀ i : Fin n, _ := fun i : Fin n =>
    split_lp K hN (k := i.val + 1) i.2 (by have := i.2; omega) (by have := i.2; omega)
  simp only [hsp]
  refine Eq.trans (congrArg (fun e => coeff e _) ?_) (key.trans ?_)
  · ext ⟨u, s⟩
    simp [Br.bExp, Finsupp.finset_sum_apply, Finsupp.single_apply] <;> rfl
  · rw [Finset.prod_mul_distrib, prod_shift (lp K n) (lp_zero K) fun s => (Br.bBr hN lam sg s).toNat,
      ← Finset.prod_mul_distrib, extremal, Formalism.GradedWeylDivisibility.hw, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, exp_eq hN lam sg hI hS, map_pow, lp, dif_pos (show i.val + 1 ≤ n from i.2)]
end GlobalTheory.XiTopCoef
end
end
section
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
section One
variable {K : Type} [Field K] {N n : ℕ}
theorem brOne_xi [CharZero K] (hN : N = n + 1) {lam : DomWeight N} {sg : DomWeight n} (hI : Interlace hN lam sg)
    (hS : SameShift lam sg) :
    brOne K hN lam sg (xiBr K hN lam sg) = (((cBr hN lam sg : ℤ) : K) * kapBr K hN lam sg) • extremal K n sg := by
  have h := projVV_coe (fun _ : Unit => sg) ⟨_, extVV_mem K fun _ : Unit => sg⟩
  simp only [extVV, ten_unit] at h
  simp only [brOne, brStdP, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.subtype_apply, LinearMap.smul_apply,
    GlobalTheory.XiTopCoef.coefLast_xi K N n hN lam sg hI hS, h, Submodule.coe_smul, map_smul, rename_snd_unit, brConst, Finset.univ_unique,
    Finset.prod_singleton]
end One
end GlobalTheory.BranchFormula
end
end
section
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
theorem brOne_eq_transpose {N n : ℕ} (hN : N = n + 1) {lam : DomWeight N} {sg : DomWeight n} (hI : Interlace hN lam sg)
    (hS : SameShift lam sg) (hc : Formalism.MainNotions.PrimeDegreeVariant.cBr hN.symm lam sg ≠ 0) (hx : Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg ≠ 0)
    {io : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin N × Fin N) ℂ}
    {br : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ}
    (hio : Formalism.MainNotions.PrimeDegreeVariant.IsIota hN.symm lam sg io) (hbr : Formalism.MainNotions.PrimeDegreeVariant.IsBr hN.symm lam sg br)
    (hT : Formalism.MainNotions.PrimeDegreeVariant.IsTranspose lam sg io br) : ∀ f ∈ delSq ℂ N lam, brOne ℂ hN lam sg f = br f := by
  have eN := nablaSq_eq_delSq ℂ lam
  have en := nablaSq_eq_delSq ℂ sg
  obtain ⟨a, ha⟩ := GlobalTheory.Branching.equivariant_map_eq_smul n N hN.symm lam sg ((interlace_iff hN lam sg).1 hI) (brOne ℂ hN lam sg) br
    (by
      rintro ψ (rfl | rfl)
      · exact ⟨fun f _ => brOne_mem hN lam sg f, fun g f hf => brOne_sqAct hN hI hS g hf⟩
      · rw [eN, en]
        exact ⟨hbr.2.1, hbr.2.2.2.1⟩)
    (by rw [eN]; exact hbr.2.2.1)
  have hc' : ((Formalism.MainNotions.PrimeDegreeVariant.cBr hN.symm lam sg : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hc
  have he : extremal ℂ n sg ∈ nablaSq ℂ n sg := Formalism.GradedWeylDivisibility.hwMem ℂ n n le_rfl _ (natW_antitone sg)
  have hxi : Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg ∈ nablaSq ℂ N lam := by
    have h1 := hio.2.1 _ he
    rw [hio.2.2.2.1] at h1
    exact (Submodule.smul_mem_iff _ hc').1 h1
  obtain ⟨x1, x2⟩ := fockF_self_ne hx
  obtain ⟨e1, e2⟩ := fockF_self_ne (f := extremal ℂ N lam) (Formalism.GradedWeylDivisibility.hwNe ℂ N N le_rfl lam.natW)
  obtain ⟨s1, -⟩ := fockF_self_ne (f := extremal ℂ n sg) (Formalism.GradedWeylDivisibility.hwNe ℂ n n le_rfl sg.natW)
  have hk : kapBr ℂ hN lam sg = normFock lam (Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg) (Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg) := by
    rw [kapBr, normFock, fockF_eq, fockF_eq, map_xi, Formalism.L2.DIV.map_extremal, xiBr_eq]
  have hk0 : kapBr ℂ hN lam sg ≠ 0 := by rw [hk]; exact div_ne_zero x1 e1
  have hks : starRingEnd ℂ (kapBr ℂ hN lam sg) = kapBr ℂ hN lam sg := by rw [hk, normFock, map_div₀, x2, e2]
  have h1 := hT _ he _ (eN ▸ hxi)
  have h2 := brOne_xi (K := ℂ) hN hI hS
  rw [xiBr_eq, ha _ hxi, cBr_eq] at h2
  have h3 := congrArg (fun y => normFock sg ((1 : ℂ) • extremal ℂ n sg) y) h2
  have h4 := normFock_smul lam ((Formalism.MainNotions.PrimeDegreeVariant.cBr hN.symm lam sg : ℤ) : ℂ) 1 (Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg)
    (Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg)
  rw [one_smul, ← hio.2.2.2.1, h1, ← hk, map_one, mul_one] at h4
  have h5 : normFock sg (extremal ℂ n sg) (extremal ℂ n sg) = 1 := div_self s1
  simp only [normFock_smul, h4, h5, map_mul, hks, map_intCast, one_mul, mul_one] at h3
  have ha1 : a = 1 := by
    have := mul_right_cancel₀ (mul_ne_zero hc' hk0) (h3.trans (one_mul _).symm)
    simpa using congrArg (starRingEnd ℂ) this
  intro f hf
  rw [ha f (eN ▸ hf), ha1, one_smul]
end GlobalTheory.BranchFormula
end
end
section
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
theorem onePlace (h6 : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6) : OnePlace := by
  intro N n hN lam sg hI hS
  obtain ⟨hc, -, hx, -, io, br, hio, hbr, hT⟩ := h6 n N hN.symm lam sg ((interlace_iff hN lam sg).1 hI)
  have e := brOne_eq_transpose hN hI hS hc hx hio hbr hT
  have st : ∀ g, ∀ f ∈ delSq ℂ N lam, sqAct ℂ N lam g f ∈ delSq ℂ N lam := fun g => (factSqStable ℂ N lam g).2
  obtain ⟨b1, b2, ⟨f0, hf0, b3⟩, b4, b5, b6⟩ := hbr
  refine ⟨fun f hf => ?_, fun f hf => ?_, ⟨f0, hf0, ?_⟩, fun g f hf => ?_, fun a f hf => ?_, fun f hf => ?_⟩
  · rw [e _ (map_mem_delSq _ lam hf)]
    exact b1 f hf
  · rw [e f hf]; exact b2 f hf
  · rw [e f0 hf0]; exact b3
  · rw [e _ (st _ f hf), e f hf]; exact b4 g f hf
  · rw [e _ (st _ f hf), e f hf]; exact b5 a f hf
  · rw [e f hf]; exact b6 f hf
end GlobalTheory.BranchFormula
end
end
section
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
theorem integrality (h6 : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6) : Integrality := by
  intro K _ _ ι _ N n hN lam sg hI hS M t ht G hG
  simp only [delK, delP, transLat, Submodule.mem_comap, Submodule.mem_iInf, LinearMap.coe_restrictScalars,
    Submodule.subtype_apply] at hG ⊢
  intro w B hB
  have hb : ∀ τ, IsBlock hN ((embGL K n N hN.symm (B τ) * lastGL K N (Units.mk0 (t τ) (ht τ)) : GL (Fin N) K) :
      Matrix (Fin N) (Fin N) K) (B τ : Matrix (Fin n) (Fin n) K) (t τ) :=
    fun τ => isBlock_mul_lastGL (isBlock_embGL K hN (B τ)) (Units.mk0 (t τ) (ht τ))
  obtain ⟨s, hs, h1⟩ := hG w _ fun τ => GlobalTheory.BranchBasis.isBasisAt_block K N n hN w (M τ) (t τ) (B τ) _ (hb τ) (hB τ)
  refine ⟨s, hs, ?_⟩
  rw [← rhoK_coe] at h1 ⊢
  rw [← brAt_eq_pullback hN hI hS B _ t ht hb G]
  have h2 := brStd_mem_delStd (onePlace h6) hN hI hS (s • _) h1
  rw [LinearMap.map_smul_of_tower] at h2
  exact h2
end GlobalTheory.BranchFormula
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
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
theorem solution (h6 : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6) : Statement := by
  exact ⟨onePlace h6, equivariance, integrality h6, homogeneity, GlobalTheory.BranchMembers.members⟩
