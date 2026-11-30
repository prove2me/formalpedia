-- Prove2me | solution 1 for GlobalTheory.inv_mem_connectedComponentIn_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T23:01:32.442796+00:00
-- url     : https://prove2.me/submissions/696afb1a-bfe4-4381-995c-cae532e2f314

import Mathlib
import Definitions.hex_df.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemConnectedComponentInFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace TensorProduct
open scoped CategoryTheory.Obj
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (S : Scheme.{0}) (G : Over S) [GrpObj G] (y : G.left)
    (hy : y ∈ {x : G.left | x ∈ connectedComponentIn (G.hom ⁻¹' {G.hom x}) ((η[G]).left (G.hom x))}) :
    (ι[G]).left y ∈ {x : G.left | x ∈ connectedComponentIn (G.hom ⁻¹' {G.hom x}) ((η[G]).left (G.hom x))} := by
  simp only [Set.mem_setOf_eq] at hy ⊢
  have hw : ∀ z : G.left, G.hom ((ι[G]).left z) = G.hom z := by
    intro z
    have h := Over.w (ι[G])
    rw [← Scheme.Hom.comp_apply, h]
  have hη : ∀ s : S, (ι[G]).left ((η[G]).left s) = (η[G]).left s := by
    intro s
    have h : (η[G] ≫ ι[G]).left = (η[G]).left := by rw [GrpObj.one_inv]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h]
  rw [hw]
  set F := G.hom ⁻¹' {G.hom y}
  set e := (η[G]).left (G.hom y)
  have heF : e ∈ F := (connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩)
  have hsub : (ι[G]).left '' connectedComponentIn F e ⊆ connectedComponentIn F e := by
    refine (isPreconnected_connectedComponentIn.image _ (ι[G]).left.continuous.continuousOn).subset_connectedComponentIn
      ⟨e, mem_connectedComponentIn heF, hη _⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzF : z ∈ F := connectedComponentIn_subset _ _ hz
    simp only [F, Set.mem_preimage, Set.mem_singleton_iff] at hzF ⊢
    rw [hw, hzF]
  exact hsub ⟨y, hy, rfl⟩
end GlobalTheory
