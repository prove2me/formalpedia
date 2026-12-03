-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adj_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:46:40.643396+00:00
-- url     : https://prove2.me/submissions/26c7a3bf-10c2-492e-b436-f4a3252381c3

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_cb.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_natW_anti
import Theorems.hex_92.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_interlace_nat
import Theorems.hex_63.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sgNat_eq
import Theorems.hex_6c.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_facts
import Theorems.hex_f1.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_xiB_ne_zero
import Theorems.hex_38.hex_b7.Thm_Formalism_BranchingDeterminantCap_bs_dual_le_weyl
import Theorems.hex_46.hex_53.Thm_Formalism_BranchingDeterminantCap_capacity_constant_bound
import Theorems.hex_0b.hex_ab.Thm_Formalism_GradedWeylDivisibility_fockPos
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_31.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_colEmb_inj
import Theorems.hex_22.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_delSq_eq_map
import Theorems.hex_91.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockF_rename
import Theorems.hex_4e.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockLin_apply
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg)
    (io : ↥(dualWeyl ℂ n n (sgNat sg)) →ₗ[ℂ] MvPolynomial (Fin (n + 1) × Fin n) ℂ)
    (hio1 : ∀ f, io f ∈ dualWeyl ℂ (n + 1) n (lamNat lt))
    (hio3 : ∀ h : ↥(dualWeyl ℂ n n (sgNat sg)), (h : MvPolynomial (Fin n × Fin n) ℂ) = hw ℂ le_rfl (sgNat sg) →
        io h = ((Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) : ℤ) : ℂ) •
          Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg))
    (P0 : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ)
    (hP0 : ∀ F v (hv : v ∈ delSq ℂ n sg) (hy : dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg)),
      fockF (P0 F) v = fockF F (rename (colEmb (n + 1) n) (io ⟨_, hy⟩))) :
    ∃ F ∈ delSq ℂ (n + 1) lt, P0 F ≠ 0 := by
  set c := Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) with hc
  set ξ := Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg) with hξ
  obtain ⟨-, tw2, -⟩ := twist_facts lt sg h0 hI
  have hc0 : (c : ℂ) ≠ 0 := by
    have := (Formalism.BranchingDeterminantCap.capacity_constant_bound n _ _ (interlace_nat lt sg h0 hI)).1
    exact_mod_cast this
  have hsgN : Antitone (sgNat sg) := by
    rw [sgNat_eq lt sg h0 hI]
    exact fun a b h => Nat.add_le_add_right (natW_anti sg h) _
  have hhw : hw ℂ le_rfl (sgNat sg) ∈ dualWeyl ℂ n n (sgNat sg) :=
    Formalism.GradedWeylDivisibility.weylLeDual ℂ n n le_rfl _ hsgN (Submodule.subset_span ⟨[], rfl⟩)
  have hio_hw := hio3 ⟨_, hhw⟩ rfl
  have hξmem : ξ ∈ dualWeyl ℂ (n + 1) n (lamNat lt) := by
    have h1 := hio1 ⟨_, hhw⟩
    rw [hio_hw] at h1
    have h2 := (dualWeyl ℂ (n + 1) n (lamNat lt)).smul_mem (c : ℂ)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2
  have hlam : Antitone (lamNat lt) := fun a b h => natW_anti lt (Fin.castSucc_le_castSucc_iff.mpr h)
  have hξw : ξ ∈ weyl ℂ (n + 1) n (Nat.le_succ n) (lamNat lt) := Formalism.BranchingDeterminantCap.bs_dual_le_weyl _ _ hlam hξmem
  refine ⟨rename (colEmb (n + 1) n) ξ, ?_, fun hP => ?_⟩
  · rw [delSq_eq_map]
    exact Submodule.mem_map_of_mem hξw
  · have hv : hw ℂ le_rfl sg.natW ∈ delSq ℂ n sg := Submodule.subset_span ⟨[], rfl⟩
    have hy : dpow n sg.detShift.toNat * hw ℂ le_rfl sg.natW ∈ dualWeyl ℂ n n (sgNat sg) := by
      rw [tw2]; exact hhw
    have h1 := hP0 (rename (colEmb (n + 1) n) ξ) _ hv hy
    have hsub : (⟨_, hy⟩ : ↥(dualWeyl ℂ n n (sgNat sg))) = ⟨_, hhw⟩ := Subtype.ext tw2
    rw [hP, hsub, hio_hw, map_smul, fockF_smul_right_eq_star_mul, fockF_rename _ (colEmb_inj _ _)] at h1
    have h2 : fockF (0 : MvPolynomial (Fin n × Fin n) ℂ) (hw ℂ le_rfl sg.natW) = 0 := by
      rw [← fockLin_apply, map_zero]
    rw [h2] at h1
    have hpos := (Formalism.GradedWeylDivisibility.fockPos _ ξ (xiB_ne_zero _ _)).1
    have h3 : fockF ξ ξ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
    exact mul_ne_zero (star_ne_zero.mpr hc0) h3 h1.symm
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
