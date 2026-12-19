-- Prove2me | solution 1 for UpperTheory.inf_fixed_le_spanFix_of_dense_spanAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T02:08:08.798775+00:00
-- url     : https://prove2.me/submissions/5f231c4c-119d-457d-8fc1-b6f86d01fe89

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_23.hex_00.Def_Development_AutomorphicArithmetic_TwistedTraces_FixedProjectionApplyEquivariantEq
import Definitions.hex_67.hex_8c.Def_Development_AutomorphicArithmetic_TwistedTraces_FixedProjectionInvariantAndCommutingReps
import Definitions.hex_ab.hex_96.Def_Development_AutomorphicArithmetic_TwistedTraces_InfFixedLeSpanFixOfDenseSpanAll
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_89.hex_01.Thm_GroundTheory_Automorphic_UnitaryRep_isInvariant_iff_commute_starProjection
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_74.hex_36.Thm_UpperTheory_fixedProjection_apply_equivariant_eq
import Theorems.hex_b8.hex_58.Thm_UpperTheory_fixedProjection_invariant_and_commuting_reps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.C.Sf
namespace UpperTheory
theorem _root_.solution :
    ∀ (G H S : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [AddCommGroup S] [Module ℂ S] (τ : Representation ℂ G S) (_ : GroundTheory.Automorphic.IsSmooth τ) (π : UnitaryRep G H) (U : Subgroup G) (_ : IsCompact (U : Set G)) (_ : IsOpen (U : Set G)) (V D : Submodule ℂ H), IsClosed (D : Set H) → π.IsInvariant D → D ≤ V → V ≤ (spanAll τ π V).topologicalClosure → FiniteDimensional ℂ ↥(D ⊓ fixU π U) → D ⊓ fixU π U ≤ spanFix τ π D U := by
  intro G H S _ _ _ _ _ _ _ _ _ _ _ τ hτ π U hUc hUo V D hD hinv hDV hV hfin y hy
  have hQX : spanFix τ π D U ≤ D ⊓ fixU π U := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, x, hx, rfl⟩
    exact ⟨hf.mem x, fun u hu => by rw [← hf.map, hx u hu]⟩
  haveI : FiniteDimensional ℂ ↥(spanFix τ π D U) := Submodule.finiteDimensional_of_le hQX
  have hQc : IsClosed (spanFix τ π D U : Set H) := Submodule.closed_of_finiteDimensional _
  have hc : D.topologicalClosure = D := hD.submodule_topologicalClosure_eq
  have hpm : ∀ v, prj D v ∈ D := fun v => by
    have h : prj D v ∈ D.topologicalClosure := Submodule.starProjection_apply_mem _ v
    rwa [hc] at h
  have hpc : ∀ g v, π g (prj D v) = prj D (π g v) := fun g v => by
    have hi : π.IsInvariant D.topologicalClosure := by rw [hc]; exact hinv
    exact congrArg (fun T : H →L[ℂ] H => T v)
      ((UnitaryRep.isInvariant_iff_commute_starProjection D.topologicalClosure).1 hi g).eq
  let Φ : H →L[ℂ] H := prj (fixU π U) ∘L prj D
  have hspan : spanAll τ π V ≤ (spanFix τ π D U).comap (Φ : H →ₗ[ℂ] H) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, x, rfl⟩
    let f' : S →ₗ[ℂ] H := (prj D : H →ₗ[ℂ] H) ∘ₗ f
    have hmap : ∀ g x, f' (τ g x) = π g (f' x) := fun g x => by
      show prj D (f (τ g x)) = π g (prj D (f x))
      rw [hf.map, hpc]
    have hf1 : Eqv τ π D f' := ⟨fun x => hpm _, hmap⟩
    have hf2 : Eqv τ π ⊤ f' := ⟨fun _ => trivial, hmap⟩
    have h := UpperTheory.fixedProjection_apply_equivariant_eq G H S τ hτ π U hUc hUo f' hf2 x
    show prj (fixU π U) (prj D (f x)) ∈ spanFix τ π D U
    have h' : prj (fixU π U) (prj D (f x)) = f' (fixedProj τ hτ hUc hUo x) := h
    rw [h']
    exact Submodule.subset_span ⟨f', hf1, _, (fixedProj τ hτ hUc hUo x).2, rfl⟩
  have hcl : (spanAll τ π V).topologicalClosure ≤ (spanFix τ π D U).comap (Φ : H →ₗ[ℂ] H) :=
    Submodule.topologicalClosure_minimal _ hspan (hQc.preimage Φ.continuous)
  have hy' : Φ y ∈ spanFix τ π D U := hcl (hV (hDV hy.1))
  have hp : prj D y = y := Submodule.starProjection_eq_self_iff.2 (D.le_topologicalClosure hy.1)
  have he : prj (fixU π U) y = y := (UpperTheory.fixedProjection_invariant_and_commuting_reps G G H π π U U).2.1 y hy.2
  have hΦ : Φ y = y := by
    show prj (fixU π U) (prj D y) = y
    rw [hp, he]
  rwa [hΦ] at hy'
end UpperTheory
