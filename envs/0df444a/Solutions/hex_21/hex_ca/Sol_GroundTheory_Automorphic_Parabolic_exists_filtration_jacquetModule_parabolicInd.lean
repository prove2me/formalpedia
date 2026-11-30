-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_filtration_jacquetModule_parabolicInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:16.766365+00:00
-- url     : https://prove2.me/submissions/c5fc7e1e-03c0-4f97-94f3-14fa74c484ab

import Mathlib
import Definitions.hex_a1.hex_bc.Def_GroundTheory_AutomorphicForms_GeometricLemmaGraded
import Definitions.hex_b8.hex_fe.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellKernel
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Definitions.hex_a3.hex_00.Def_GroundTheory_AutomorphicForms_GeometricLemmaUnnormalized
import Theorems.hex_fd.hex_72.Thm_GroundTheory_Automorphic_Parabolic_cellUnion_mul_mem
import Theorems.hex_22.hex_ca.Thm_GroundTheory_Automorphic_Parabolic_cellJacquetMap_surjective
import Theorems.hex_50.hex_00.Thm_GroundTheory_Automorphic_Parabolic_cellUnion_mono
import Theorems.hex_cc.hex_52.Thm_GroundTheory_Automorphic_Parabolic_cellUnion_of_cover
import Theorems.hex_3b.hex_a2.Thm_GroundTheory_Automorphic_Parabolic_cellUnion_succ
import Theorems.hex_fd.hex_62.Thm_GroundTheory_Automorphic_Parabolic_cellUnion_zero
import Theorems.hex_ab.hex_5c.Thm_GroundTheory_Automorphic_Parabolic_closure_doubleCoset_subset_of_antitone
import Theorems.hex_9c.hex_7b.Thm_GroundTheory_Automorphic_Parabolic_closure_inter_cellUnion_succ
import Theorems.hex_f9.hex_ba.Thm_GroundTheory_Automorphic_Parabolic_disjoint_cellUnion
import Theorems.hex_54.hex_60.Thm_GroundTheory_Automorphic_Parabolic_exists_cellEnumeration
import Theorems.hex_94.hex_a8.Thm_GroundTheory_Automorphic_Parabolic_exists_sub_mem_ker_of_cellJacquet_eq_zero
import Theorems.hex_48.hex_77.Thm_GroundTheory_Automorphic_Parabolic_gradedJacquetMap_eq_zero_iff
import Theorems.hex_0d.hex_6e.Thm_GroundTheory_Automorphic_Parabolic_gradedJacquetMap_jacquetRep
import Theorems.hex_c0.hex_5f.Thm_GroundTheory_Automorphic_Parabolic_gradedJacquetMap_surjective
import Theorems.hex_d4.hex_91.Thm_GroundTheory_Automorphic_Parabolic_isOpen_cellUnion
import Theorems.hex_a2.hex_19.Thm_GroundTheory_Automorphic_Parabolic_jacquetFiltration_empty
import Theorems.hex_5e.hex_1a.Thm_GroundTheory_Automorphic_Parabolic_jacquetFiltration_le_comap
import Theorems.hex_8b.hex_18.Thm_GroundTheory_Automorphic_Parabolic_jacquetFiltration_mono
import Theorems.hex_f8.hex_cd.Thm_GroundTheory_Automorphic_Parabolic_jacquetFiltration_univ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (hσ : IsSmooth σ) :
    ∃ (k : ℕ) (w : Fin k → Equiv.Perm (Fin n)),
      (∀ g : GL (Fin n) F, ∃! j, g ∈ doubleCoset (permGL F (w j))
        (blockUpper F n β : Set (GL (Fin n) F)) (blockUpper F n γ)) ∧
      ∃ V : ℕ → Submodule ℂ (JacquetModule F n γ (parabolicInd F n β σ)),
        V 0 = ⊥ ∧ V k = ⊤ ∧ Monotone V ∧
        ∃ hV : ∀ i (m : levi F n γ), V i ≤ (V i).comap (jacquetRep F n γ (parabolicInd F n β σ) m),
          ∀ j : Fin k, ∃ Ψ : Representation.IntertwiningMap
              ((jacquetRep F n γ (parabolicInd F n β σ)).subrepresentation (V (j + 1)) (hV (j + 1)))
              (twist ((invSqrtModular F n γ).comp leviIncl)
                (indRep (cellLeviSub F β γ (w j)) (cellInducing β γ (w j) σ))),
            Function.Surjective Ψ ∧
              ∀ x, Ψ x = 0 ↔ (x : JacquetModule F n γ (parabolicInd F n β σ)) ∈ V j := by
  obtain ⟨k, w, hcov, hanti⟩ := exists_cellEnumeration (F := F) β γ
  set C : Fin k → Set (GL (Fin n) F) := fun l =>
    doubleCoset (permGL F (w l)) (blockUpper F n β : Set (GL (Fin n) F)) (blockUpper F n γ)
  have hdisj : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro g hgi hgj
    obtain ⟨l, -, hl⟩ := hcov g
    exact hij ((hl i hgi).trans (hl j hgj).symm)
  have hcov' : ∀ g, ∃ l, g ∈ C l := fun g => (hcov g).exists
  have hcl := closure_doubleCoset_subset_of_antitone hcov hanti
  refine ⟨k, w, hcov, fun i => jacquetFiltration γ (σ := σ) (cellUnion C i), ?_, ?_, ?_, ?_⟩
  · show jacquetFiltration γ (cellUnion C 0) = ⊥
    rw [cellUnion_zero, jacquetFiltration_empty]
  · show jacquetFiltration γ (cellUnion C k) = ⊤
    rw [cellUnion_of_cover hcov', jacquetFiltration_univ]
  · exact fun i i' h => jacquetFiltration_mono γ (cellUnion_mono h)
  refine ⟨fun i m => jacquetFiltration_le_comap γ (cellUnion_mul_mem w i).1 m, fun j => ?_⟩
  have hYo : IsOpen (cellUnion C ((j : ℕ) + 1)) := isOpen_cellUnion hdisj hcov' hcl _
  have hCY : closure (C j) ∩ cellUnion C ((j : ℕ) + 1) = C j :=
    closure_inter_cellUnion_succ hdisj hcl j
  have hYQ := (cellUnion_mul_mem (F := F) (β := β) (γ := γ) w ((j : ℕ) + 1)).1
  have hYP := (cellUnion_mul_mem (F := F) (β := β) (γ := γ) w ((j : ℕ) + 1)).2
  have hdiff : cellUnion C ((j : ℕ) + 1) \ C j = cellUnion C j := by
    rw [cellUnion_succ j, union_sdiff_right, (disjoint_cellUnion hdisj j).symm.sdiff_eq_left]
  refine ⟨⟨gradedJacquetMap γ (w j) σ hYo hCY hYQ, fun m => ?_⟩, ?_, fun x => ?_⟩
  · refine LinearMap.ext fun x => ?_
    exact gradedJacquetMap_jacquetRep σ hYo hCY hYQ m x
  · exact gradedJacquetMap_surjective σ hYo hCY hYQ (cellJacquetMap_surjective hYo hCY hYP hYQ hσ)
  · have := gradedJacquetMap_eq_zero_iff σ hYo hCY hYQ
      (fun f hf h0 => exists_sub_mem_ker_of_cellJacquet_eq_zero σ hσ hYo hCY hYQ hf h0) x
    rw [hdiff] at this
    exact this
end GroundTheory.Automorphic.Parabolic
