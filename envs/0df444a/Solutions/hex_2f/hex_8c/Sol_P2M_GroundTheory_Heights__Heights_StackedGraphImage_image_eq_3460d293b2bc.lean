-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphImage_image_eq_3460d293b2bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:17:12.322336+00:00
-- url     : https://prove2.me/submissions/79ecfb4b-a61d-4c80-aa61-27f0095052d6

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_71.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartRankAdjoin
import Definitions.hex_68.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphImage
import Theorems.hex_5e.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphImage_coord_stacked_759af591a104
import Theorems.hex_48.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphImage_twist_injective_ac01e6eb1821
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_8a.hex_05.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_linForm_stackedDiag_4d9d249cf914
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphImage
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedGraphImage
theorem _root_.solution {F F' : HermLattice K i} {b : Module.Basis T ℤ (dualLattice F)}
    {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) :
    imageZ inrV (stackedGraph b' a) = dualIdeal b := by
  let ψ : MRing (dualBlocks T) →+* MvPolynomial Unit (ProjField K i) := mConeMap (dualLatticeCoord b')
  let ι : (MRing (dualBlocks T) ⧸ dualIdeal b') →+* MvPolynomial Unit (ProjField K i) :=
    Ideal.Quotient.lift (dualIdeal b') ψ fun x hx => RingHom.mem_ker.mp hx
  have hι : Function.Injective ι := by
    refine (injective_iff_map_eq_zero ι).mpr fun x hx => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.lift_mk] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr hx)
  have hcomp : (MvPolynomial.map ι).comp ((graphMap (dualIdeal b') (linForm (stackedDiag a))).comp
      (rename (inrV (ι := dualBlocks T) (ι₂ := dualBlocks T)) :
        MRing (dualBlocks T) →ₐ[ℤ] MRing (stackedBlocks T)).toRingHom) =
      (twist (ProjField K i)).comp (mConeMap (dualLatticeCoord b) : MRing (dualBlocks T) →+* _) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun p => ?_)
    · simp
    · obtain ⟨u, t⟩ := p
      cases u
      simp [graphMap, inrV, twist, mConeMap, TopDualSimpleStacked.linForm_stackedDiag, ι, ψ,
        coord_stacked hab]
      rw [show eval₂ (C.comp C) (fun u => C (X u) * X u) ((a t : ℤ) : MvPolynomial Unit (ProjField K i)) =
        ((a t : ℤ) : MvPolynomial Unit (MvPolynomial Unit (ProjField K i))) from map_intCast (twist _) _]
      ring
  ext f
  have e := RingHom.congr_fun hcomp f
  simp only [RingHom.comp_apply] at e
  have e1 := map_eq_zero_iff _ (MvPolynomial.map_injective ι hι)
    (x := graphMap (dualIdeal b') (linForm (stackedDiag a))
      ((rename (inrV (ι := dualBlocks T) (ι₂ := dualBlocks T)) :
        MRing (dualBlocks T) →ₐ[ℤ] MRing (stackedBlocks T)).toRingHom f))
  have e2 := map_eq_zero_iff _ (twist_injective (ProjField K i))
    (x := (mConeMap (dualLatticeCoord b) : MRing (dualBlocks T) →+* MvPolynomial Unit (ProjField K i)) f)
  rw [e] at e1
  rw [imageZ, Ideal.mem_comap, stackedGraph, graphIdeal, RingHom.mem_ker, ← e1, e2]
  exact RingHom.mem_ker.symm
end GroundTheory.Heights₂.Heights.StackedGraphImage
