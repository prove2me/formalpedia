-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_eq_zero_38420d026824
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:12:56.762615+00:00
-- url     : https://prove2.me/submissions/33db20a1-489a-4498-aa4a-dd25fd8d56ad

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog
import Theorems.hex_b5.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_first_4b87ca7945f9
import Theorems.hex_1f.hex_db.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_second_51ba8cbaded8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type}
namespace GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
theorem _root_.solution [Fintype T] [DecidableEq T] (b : Module.Basis T ℤ (dualLattice F))
    (b' : Module.Basis T ℤ (dualLattice F')) {a : T → ℤ}
    (hb : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {f : MRing (stackedBlocks T)}
    (hf : f ∈ stackedGraph b' a) : biEval b b' f = 0 := by
  let Q : MRing (dualBlocks T) ⧸ dualIdeal b' →+* MvPolynomial Unit (ProjField K i) :=
    Ideal.Quotient.lift (dualIdeal b')
      (mConeMap (dualLatticeCoord b') : MRing (dualBlocks T) →+* MvPolynomial Unit (ProjField K i))
      (fun g hg => RingHom.mem_ker.mp hg)
  have hg : ∀ t : T, linForm (ι := dualBlocks T) (ι₂ := dualBlocks T) (stackedDiag a) ⟨(), t⟩ =
      C (a t) * X ⟨(), t⟩ := fun t => by
    simp [linForm, stackedDiag, apply_ite C, ite_mul, Finset.sum_ite_eq]
  have hcomp : (map Q).comp (graphMap (dualIdeal b') (linForm (stackedDiag a))) = biEval b b' := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp [biEval]
    · rintro ⟨(u | u), t⟩ <;> obtain ⟨⟩ := u
      · have h1 := formEvalFrac_first b b' t
        simp only [RingHom.comp_apply, graphMap, coe_eval₂Hom, eval₂_X, map_C, Q,
          Ideal.Quotient.lift_mk, biEval, secW, h1] at *
        simp [mConeMap]
      · have h2 := formEvalFrac_second b b' hb t
        simp only [RingHom.comp_apply, graphMap, coe_eval₂Hom, eval₂_X, map_mul, map_C, Q, hg t,
          Ideal.Quotient.lift_mk, biEval, secW, h2] at *
        simp [mConeMap, map_mul]
        ring
  have hf0 : graphMap (dualIdeal b') (linForm (stackedDiag a)) f = 0 := RingHom.mem_ker.mp hf
  rw [← hcomp, RingHom.comp_apply, hf0, map_zero]
end GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
