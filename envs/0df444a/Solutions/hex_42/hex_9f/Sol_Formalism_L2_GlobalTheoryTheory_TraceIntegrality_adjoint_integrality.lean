-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adjoint_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:49:08.12967+00:00
-- url     : https://prove2.me/submissions/c1f1f786-71dc-4c9b-aaba-754f45fbc599

import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Theorems.hex_7a.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sgNat_anti
import Theorems.hex_72.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_lamNat_anti
import Theorems.hex_70.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_dualZ
import Theorems.hex_b5.hex_9d.Thm_P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockF_zero_right__b1832ca1c167
import Theorems.hex_c2.hex_31.Thm_Formalism_BranchingDeterminantCap_branch_map_formula
import Theorems.hex_e0.hex_8d.Thm_Formalism_BranchingDeterminantCap_bs_map_weyl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_9f.hex_35.Thm_Formalism_GradedWeylDivisibility_lclosedeq_fd
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_2a.hex_fc.Thm_Formalism_GradedWeylDivisibility_leadj_fockF_map
import Theorems.hex_36.hex_6f.Thm_Formalism_GradedWeylDivisibility_weylEqNablaQ
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_31.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_colEmb_inj
import Theorems.hex_22.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_delSq_eq_map
import Theorems.hex_e5.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_eq_of_fock
import Theorems.hex_91.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockF_rename
import Theorems.hex_f9.hex_df.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockQ_comm
import Theorems.hex_5e.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockQ_hw_pos
import Theorems.hex_9b.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_hw_rename
import Theorems.hex_27.hex_06.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_intQ_apply
import Theorems.hex_92.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_interlace_nat
import Theorems.hex_0e.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_io_bc
import Theorems.hex_e7.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_map_dpowR
import Theorems.hex_a6.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_map_int_rat_complex
import Theorems.hex_f8.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_nablaZ_denom
import Theorems.hex_cb.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_natW_anti
import Theorems.hex_e6.hex_07.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_natW_last
import Theorems.hex_78.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rieszQ
import Theorems.hex_6c.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_facts
import Theorems.hex_cd.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_mem_gen
import Theorems.hex_17.hex_f5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_weylEqDualNabla_holds
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution : AdjointIntegrality := by
  intro n lt sg h0 hI io hio1 hio2 hio3 hio4 P hPV hPadj F hF
  have hInter := interlace_nat lt sg h0 hI
  obtain ⟨ioQ, hQ1, hQ2, hQ3, -⟩ := Formalism.BranchingDeterminantCap.branch_map_formula ℚ n (lamNat lt) (sgNat sg) hInter
  obtain ⟨ioZ, hZ1, hZ2, hZ3, -⟩ := Formalism.BranchingDeterminantCap.branch_map_formula ℤ n (lamNat lt) (sgNat sg) hInter
  have hs := sgNat_anti lt sg h0 hI
  have hs' := natW_anti sg
  have hlam := lamNat_anti lt
  rw [delSq_eq_map ℤ lt] at hF
  obtain ⟨F0, hF0, rfl⟩ := hF
  change F0 ∈ weyl ℤ (n + 1) n (Nat.le_succ n) (lamNat lt) at hF0
  set c := sg.detShift.toNat with hc
  set V := weyl ℚ n n le_rfl sg.natW with hV
  have hVd : V = dualWeyl ℚ n n sg.natW := Formalism.GradedWeylDivisibility.weylEqNablaQ n n le_rfl _ hs'
  have : FiniteDimensional ℚ V := by rw [hVd]; exact Formalism.GradedWeylDivisibility.lclosedeq_fd n n _
  have hmemQ : ∀ v ∈ V, dpowR ℚ n c * v ∈ dualWeyl ℚ n n (sgNat sg) := fun v hv =>
    Formalism.GradedWeylDivisibility.weylLeDual ℚ n n le_rfl _ hs (twist_mem_gen ℚ lt sg h0 hI v hv)
  let twQ : V →ₗ[ℚ] ↥(dualWeyl ℚ n n (sgNat sg)) :=
    LinearMap.codRestrict _ ((LinearMap.mulLeft ℚ (dpowR ℚ n c)).comp V.subtype) (fun v => hmemQ v v.2)
  have htwQ : ∀ v : V, ((twQ v : ↥(dualWeyl ℚ n n (sgNat sg))) : MvPolynomial (Fin n × Fin n) ℚ) =
      dpowR ℚ n c * (v : MvPolynomial (Fin n × Fin n) ℚ) := fun _ => rfl
  set F0q := map (Int.castRingHom ℚ) F0 with hF0q
  set ns := fockQ (hw ℚ le_rfl sg.natW) (hw ℚ (r := n) le_rfl sg.natW) with hns
  set nl := fockQ (hw ℚ (Nat.le_succ n) (lamNat lt)) (hw ℚ (Nat.le_succ n) (lamNat lt)) with hnl
  have hns0 : 0 < ns := fockQ_hw_pos _ _
  have hnl0 : 0 < nl := fockQ_hw_pos _ _
  let φ : V →ₗ[ℚ] ℚ := (ns / nl) • ((fockQLin F0q).comp (ioQ.comp twQ))
  have hφ : ∀ v : V, φ v = ns / nl * fockQ (ioQ (twQ v)) F0q := fun _ => rfl
  obtain ⟨p, hpV, hp⟩ := rieszQ V φ

  have hbd : p ∈ bDual n n le_rfl sg.natW ((dualWeyl ℤ n n sg.natW).map (intQ n n)) := by
    refine ⟨hVd ▸ hpV, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hqQ : intQ n n q ∈ V := by
      rw [hVd]
      exact Formalism.GradedWeylDivisibility.dualWeylMap ℤ ℚ _ n n _ q hq
    have e := hp ⟨_, hqQ⟩
    rw [hφ] at e
    have h1 : dpowR ℤ n c * q ∈ dualWeyl ℤ n n (sgNat sg) := twist_dualZ lt sg h0 hI q hq
    have h2 : map (Int.castRingHom ℚ) (dpowR ℤ n c * q) ∈ dualWeyl ℚ n n (sgNat sg) :=
      Formalism.GradedWeylDivisibility.dualWeylMap ℤ ℚ _ n n _ _ h1
    have etw : twQ ⟨_, hqQ⟩ = ⟨_, h2⟩ := by
      apply Subtype.ext
      rw [htwQ]
      show dpowR ℚ n c * intQ n n q = map (Int.castRingHom ℚ) (dpowR ℤ n c * q)
      rw [map_mul, map_dpowR, intQ_apply]
    obtain ⟨N, hN, hNq⟩ := nablaZ_denom le_rfl (sgNat sg) hs _ h1
    have ebc := io_bc (Int.castRingHom ℚ) Int.cast_injective (lamNat lt) (sgNat sg) hs ioZ hZ2 hZ3 ioQ hQ2 hQ3
      (dpowR ℤ n c * q) N hN hNq h1 h2
    rw [etw, ebc] at e
    have hF0b : intQ (n + 1) n F0 ∈
        bDual (n + 1) n (Nat.le_succ n) (lamNat lt) ((dualWeyl ℤ (n + 1) n (lamNat lt)).map (intQ (n + 1) n)) := by
      rw [← weylEqDualNabla_holds (n + 1) n (Nat.le_succ n) (lamNat lt) hlam]
      exact ⟨F0, hF0, rfl⟩
    obtain ⟨z, hz⟩ := hF0b.2 _ ⟨ioZ ⟨_, h1⟩, hZ1 _, rfl⟩
    refine ⟨z, ?_⟩
    rw [intQ_apply, intQ_apply] at hz
    change _ = (z : ℚ) * nl at hz
    change fockQ p (intQ n n q) = _ at e
    show fockQ p (intQ n n q) = (z : ℚ) * ns
    rw [e, fockQ_comm, hz]
    field_simp
  rw [← weylEqDualNabla_holds n n le_rfl sg.natW hs'] at hbd
  obtain ⟨g, hg, hgp⟩ := hbd
  refine ⟨g, hg, ?_⟩
  rw [intQ_apply] at hgp
  show P (map (Int.castRingHom ℂ) (rename (colEmb (n + 1) n) F0)) = _
  rw [← map_int_rat_complex g, hgp]
  obtain ⟨tw1, -, -⟩ := twist_facts lt sg h0 hI
  refine eq_of_fock (delSq ℂ n sg) _ _ (hPV _) (Formalism.BranchingDeterminantCap.bs_map_weyl le_rfl sg.natW p hpV) ?_
  intro v hv
  unfold delSq weyl at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, rfl⟩ := hv
    set vq := applyWord ℚ w (hw ℚ (r := n) le_rfl sg.natW) with hvq
    have hvqV : vq ∈ V := Submodule.subset_span ⟨w, rfl⟩
    have hvmap : applyWord ℂ w (hw ℂ (r := n) le_rfl sg.natW) = map (algebraMap ℚ ℂ) vq := by
      rw [hvq, ← lclosedeq_applyWord_map, lclosedeq_hw_map]
    have hvC : map (algebraMap ℚ ℂ) vq ∈ delSq ℂ n sg := Formalism.BranchingDeterminantCap.bs_map_weyl le_rfl sg.natW vq hvqV
    have hy : dpow n sg.detShift.toNat * map (algebraMap ℚ ℂ) vq ∈ dualWeyl ℂ n n (sgNat sg) :=
      Formalism.GradedWeylDivisibility.weylLeDual ℂ n n le_rfl _ hs (tw1 _ hvC)
    change fockF _ (applyWord ℂ w (hw ℂ (r := n) le_rfl sg.natW)) = fockF _ (applyWord ℂ w (hw ℂ (r := n) le_rfl sg.natW))
    rw [hvmap]
    have e := hPadj (map (Int.castRingHom ℂ) (rename (colEmb (n + 1) n) F0)) _ hvC hy
    have h2 : map (algebraMap ℚ ℂ) ((twQ ⟨vq, hvqV⟩ : ↥(dualWeyl ℚ n n (sgNat sg))) : MvPolynomial (Fin n × Fin n) ℚ) ∈
        dualWeyl ℂ n n (sgNat sg) := Formalism.GradedWeylDivisibility.dualWeylMap ℚ ℂ _ n n _ _ (twQ ⟨vq, hvqV⟩).2
    have esub : (⟨_, hy⟩ : ↥(dualWeyl ℂ n n (sgNat sg))) = ⟨_, h2⟩ := by
      apply Subtype.ext
      show dpow n sg.detShift.toNat * map (algebraMap ℚ ℂ) vq = map (algebraMap ℚ ℂ) (dpowR ℚ n c * vq)
      rw [map_mul, map_dpowR]
      rfl
    have hw1 : (1 : ℚ) • ((twQ ⟨vq, hvqV⟩ : ↥(dualWeyl ℚ n n (sgNat sg))) : MvPolynomial (Fin n × Fin n) ℚ) ∈
        weyl ℚ n n le_rfl (sgNat sg) := by
      rw [one_smul]
      exact twist_mem_gen ℚ lt sg h0 hI vq hvqV
    have ebc := io_bc (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective (lamNat lt) (sgNat sg) hs ioQ hQ2 hQ3 io hio2 hio3
      _ 1 one_ne_zero hw1 (twQ ⟨vq, hvqV⟩).2 h2
    rw [esub, ebc] at e
    have eF : map (Int.castRingHom ℂ) (rename (colEmb (n + 1) n) F0) =
        rename (colEmb (n + 1) n) (map (algebraMap ℚ ℂ) F0q) := by
      rw [hF0q, map_int_rat_complex, map_rename]
    have eext1 : extremal ℂ n sg = map (algebraMap ℚ ℂ) (hw ℚ le_rfl sg.natW) := by
      rw [lclosedeq_hw_map]; rfl
    have eext2 : extremal ℂ (n + 1) lt =
        rename (colEmb (n + 1) n) (map (algebraMap ℚ ℂ) (hw ℚ (Nat.le_succ n) (lamNat lt))) := by
      rw [lclosedeq_hw_map]
      exact hw_rename ℂ lt.natW (natW_last lt)
    unfold normFock at e
    rw [eext1, eext2, eF, fockF_rename _ (colEmb_inj _ _), fockF_rename _ (colEmb_inj _ _),
      leadj_fockF_map, leadj_fockF_map, leadj_fockF_map] at e
    change _ / ((ns : ℚ) : ℂ) = _ / ((nl : ℚ) : ℂ) at e
    rw [eF, leadj_fockF_map, hp ⟨vq, hvqV⟩, hφ]
    have hnsC : ((ns : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hns0.ne'
    have hnlC : ((nl : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hnl0.ne'
    rw [div_eq_iff hnsC] at e
    rw [e, fockQ_comm F0q]
    push_cast
    field_simp
  | zero => rw [fockF_zero_right', fockF_zero_right']
  | add x y _ _ ihx ihy => rw [fockF_add_right_g_l4, fockF_add_right_g_l4, ihx, ihy]
  | smul a x _ ihx => rw [fockF_smul_right_eq_star_mul, fockF_smul_right_eq_star_mul, ihx]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
