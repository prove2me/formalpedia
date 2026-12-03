-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_proof_35a9289cdb94
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:51:14.547863+00:00
-- url     : https://prove2.me/submissions/da277f5c-8b4d-41be-b45b-3fd60426e41d

import Mathlib
import Definitions.hex_e8.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PStabilizerLeviPlaces
import Definitions.hex_25.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PStabilizerLevi
import Theorems.hex_90.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_continuous_qHom_6a3d88fe19aa
import Theorems.hex_02.hex_27.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_continuous_iHom_dbe0e5a78a25
import Theorems.hex_31.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_archEmbed_apply_7d86a803fb51
import Theorems.hex_c0.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_eq_leviSec_1189e0f84af6
import Theorems.hex_f0.hex_36.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_frame_0d474e499bcf
import Theorems.hex_c5.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_leviProj_eq_one_iff_7ac75035cbda
import Theorems.hex_b8.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_leviProj_leviSec_434dd2fc110f
import Theorems.hex_61.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_leviSec_mulVec_of_8771abea5030
import Theorems.hex_c9.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_map_toMatrix_mulVec_vecAt_3a5c0792bdde
import Theorems.hex_0d.hex_22.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_vecAt_basis_bb9bf0d408f7
import Theorems.hex_a0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_vecAt_coe_be48a30a30fe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology
noncomputable section
set_option linter.unusedSectionVars false
open StabilizerLevi
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
namespace StabilizerLevi
theorem _root_.solution (h : HermitianForm F E W) (v : Basis ι E W) :
    StabilizerLevi.Statement h v := by
  intro x₀ w₀ hp h' hh' n v'
  refine ⟨iHom hp hh', qHom hp hh', continuous_iHom hp hh', continuous_qHom hp hh', ?_, ?_, ?_, ?_⟩
  · intro m
    apply Subtype.ext
    funext w
    apply Units.ext
    obtain ⟨hH, hG, -⟩ := frame v hp h' hh' v' w
    exact leviProj_leviSec hG (mat m w)
  · intro g
    rw [mem_unipRadical]
    constructor
    · intro h1 w
      obtain ⟨hH, hG, hBX, hBY, hXX, hYY, hXY, hspan⟩ := frame v hp h' hh' v' w
      have e : leviProj (gramAt h v w) (bMat v v' w) (mat (g : archUnitary h v) w) = 1 :=
        congrArg (fun u : archUnitary h' v' =>
          ((u : InfinitePlace E → GL (Fin n) ℂ) w : Matrix (Fin n) (Fin n) ℂ)) h1
      exact ⟨g.2 w, (leviProj_eq_one_iff hH hG hBX hBY hXX hYY hXY hspan (unitary_mat _ w)
        (g.2 w)).1 e⟩
    · intro h1
      apply Subtype.ext
      funext w
      apply Units.ext
      obtain ⟨hH, hG, hBX, hBY, hXX, hYY, hXY, hspan⟩ := frame v hp h' hh' v' w
      exact (leviProj_eq_one_iff hH hG hBX hBY hXX hYY hXY hspan (unitary_mat _ w) (g.2 w)).2
        (h1 w).2
  · intro m w
    obtain ⟨hH, hG, hBX, hBY, -⟩ := frame v hp h' hh' v' w
    exact leviSec_mulVec_of hBY _
  · intro γ m hx hw hW
    apply Subtype.ext
    funext w
    apply Units.ext
    obtain ⟨hH, hG, hBX, hBY, hXX, hYY, hXY, hspan⟩ := frame v hp h' hh' v' w
    change leviSec (gramAt h v w) (bMat v v' w) (mat (archEmbed h' v' m) w) = mat (archEmbed h v γ) w
    symm
    apply eq_leviSec hH hG hBX hBY hXX hYY hXY hspan
    · rw [mat, archEmbed_apply, map_toMatrix_mulVec_vecAt]
      exact congrArg (fun x => vecAt v x w) hx
    · rw [mat, archEmbed_apply, map_toMatrix_mulVec_vecAt]
      exact congrArg (fun x => vecAt v x w) hw
    · apply ext_of_mulVec_single
      intro k
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← vecAt_basis v' k w, ← vecAt_coe, mat, mat,
        archEmbed_apply, archEmbed_apply, map_toMatrix_mulVec_vecAt, map_toMatrix_mulVec_vecAt,
        ← vecAt_coe]
      exact congrArg (fun x => vecAt v x w) (hW (v' k))
end StabilizerLevi
end GroundTheory.Heights₂.Heights.FiniteCovolume
