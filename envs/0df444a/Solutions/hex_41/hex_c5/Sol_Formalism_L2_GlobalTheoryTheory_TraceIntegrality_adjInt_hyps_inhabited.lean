-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adjInt_hyps_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:27.560685+00:00
-- url     : https://prove2.me/submissions/7ec93a45-c67b-418d-ad3c-e17dac24e9bb

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_cb.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_natW_anti
import Theorems.hex_92.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_interlace_nat
import Theorems.hex_63.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sgNat_eq
import Theorems.hex_6c.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_facts
import Theorems.hex_09.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_delSq_fd
import Theorems.hex_c6.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_hw_pos
import Theorems.hex_33.hex_63.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_adj_ne
import Theorems.hex_c2.hex_31.Thm_Formalism_BranchingDeterminantCap_branch_map_formula
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_c7.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_adjoint_exists
import Theorems.hex_9d.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_self_eq_re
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
theorem _root_.solution (n : ℕ) (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg) :
    ∃ io : ↥(dualWeyl ℂ n n (sgNat sg)) →ₗ[ℂ] MvPolynomial (Fin (n + 1) × Fin n) ℂ,
    (∀ f, io f ∈ dualWeyl ℂ (n + 1) n (lamNat lt)) ∧
    (∀ (g : Matrix (Fin n) (Fin n) ℂ) (f f' : ↥(dualWeyl ℂ n n (sgNat sg))),
        (f' : MvPolynomial (Fin n × Fin n) ℂ) = rowAct ℂ g (f : MvPolynomial (Fin n × Fin n) ℂ) →
          io f' = rowAct ℂ (Formalism.BranchingDeterminantCap.extM ℂ g) (io f)) ∧
    (∀ h : ↥(dualWeyl ℂ n n (sgNat sg)), (h : MvPolynomial (Fin n × Fin n) ℂ) = hw ℂ le_rfl (sgNat sg) →
        io h = ((Formalism.BranchingDeterminantCap.cCap (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) : ℤ) : ℂ) •
          Formalism.BranchingDeterminantCap.xiB ℂ (lamNat lt) (sgNat sg)) ∧
    (∀ f, ∀ m ∈ (io f).support, rowDeg m (Fin.last n) = ∑ i, (lamNat lt i - sgNat sg i)) ∧
    ∃ P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ,
      (∀ F, P F ∈ delSq ℂ n sg) ∧
      (∀ F v (hv : v ∈ delSq ℂ n sg) (hy : dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg)),
        normFock sg (P F) v = normFock lt F (rename (colEmb (n + 1) n) (io ⟨_, hy⟩))) ∧
      (∃ F ∈ delSq ℂ (n + 1) lt, P F ≠ 0) := by
  have hInter := interlace_nat lt sg h0 hI
  obtain ⟨io, hio1, hio2, hio3, hio4⟩ := Formalism.BranchingDeterminantCap.branch_map_formula ℂ n (lamNat lt) (sgNat sg) hInter
  set V := delSq ℂ n sg with hV
  obtain ⟨tw1, -, -⟩ := twist_facts lt sg h0 hI
  have hmem : ∀ v ∈ V, dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg) := fun v hv =>
    Formalism.GradedWeylDivisibility.weylLeDual ℂ n n le_rfl _ (fun a b h => by
      rw [sgNat_eq lt sg h0 hI]; exact Nat.add_le_add_right (natW_anti sg h) _) (tw1 v hv)
  haveI : FiniteDimensional ℂ V := delSq_fd sg
  let tw : V →ₗ[ℂ] ↥(dualWeyl ℂ n n (sgNat sg)) :=
    LinearMap.codRestrict _ ((LinearMap.mulLeft ℂ (dpow n sg.detShift.toNat)).comp V.subtype) (fun v => hmem v v.2)
  let jl : V →ₗ[ℂ] MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ :=
    (rename (colEmb (n + 1) n) : MvPolynomial (Fin (n + 1) × Fin n) ℂ →ₐ[ℂ] _).toLinearMap ∘ₗ io ∘ₗ tw
  obtain ⟨P0, hP0V, hP0'⟩ := fock_adjoint_exists V jl
  have hP0 : ∀ F v (hv : v ∈ delSq ℂ n sg) (hy : dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg)),
      fockF (P0 F) v = fockF F (rename (colEmb (n + 1) n) (io ⟨_, hy⟩)) := fun F v hv hy => hP0' F ⟨v, hv⟩
  have hr : ∀ {σ : Type} (f : MvPolynomial σ ℂ), fockF f f = (((fockF f f).re : ℝ) : ℂ) :=
    fun f => fock_self_eq_re f
  set hsr := (fockF (extremal ℂ n sg) (extremal ℂ n sg)).re with hhsr
  set hlr := (fockF (extremal ℂ (n + 1) lt) (extremal ℂ (n + 1) lt)).re with hhlr
  have hs0 : 0 < hsr := fock_hw_pos le_rfl _
  have hl0 : 0 < hlr := fock_hw_pos le_rfl _
  set α : ℂ := ((hsr / hlr : ℝ) : ℂ) with hα
  have hsC : fockF (extremal ℂ n sg) (extremal ℂ n sg) = (hsr : ℂ) := hr _
  have hlC : fockF (extremal ℂ (n + 1) lt) (extremal ℂ (n + 1) lt) = (hlr : ℂ) := hr _
  have hsne : (hsr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hlne : (hlr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl0.ne'
  refine ⟨io, hio1, hio2, hio3, hio4, α • P0, fun f => Submodule.smul_mem _ _ (hP0V f), ?_, ?_⟩
  · intro F v hv hy
    unfold normFock
    rw [LinearMap.smul_apply, fockF_smul_left', hP0 F v hv hy, hsC, hlC, hα, Complex.ofReal_div]
    field_simp
  · obtain ⟨F, hF, hne⟩ := adj_ne lt sg h0 hI io hio1 hio3 P0 hP0
    refine ⟨F, hF, ?_⟩
    rw [LinearMap.smul_apply]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hs0 hl0).ne') hne
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
