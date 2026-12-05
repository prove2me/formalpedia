-- Prove2me | solution 1 for GlobalTheory.SeqDim.Dcris_inf_range
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:54:58.533278+00:00
-- url     : https://prove2.me/submissions/e4749081-2905-425b-a6cd-6445384a3a1a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_f4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorFundamentalExactSequenceCrystalline
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlochKatoCocycleOfCrysDeRhamPair
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
import Definitions.hex_b5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBoundsCrystallineDeRhamConcreteRingsStatement
import Definitions.hex_bb.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1fDeRham
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_SeqDim_actVB_incl
import Theorems.hex_30.hex_49.Thm_GlobalTheory_SeqDim_incl_apply
import Theorems.hex_e5.hex_1f.Thm_GlobalTheory_SeqDim_mem_Dcris
import Theorems.hex_a1.hex_dc.Thm_GlobalTheory_SeqDim_mem_H0V
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
include PD
private theorem portHelperdde054b1fefb : Nontrivial B := by
  refine nontrivial_of_ne PD.t 0 ?_
  intro h
  apply PD.not_mem_filtration_two
  rw [h, map_zero]
  exact (PD.Fil 2).zero_mem
end Gen
end GlobalTheory.SeqDim
end
end


section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
include PD
private theorem portHelper2c8eb97f3845 : Function.Injective (fun v : V => v ⊗ₜ[Qp] (1 : B)) := by
  haveI := GlobalTheory.SeqDim.portHelperdde054b1fefb PD
  have h1 : Function.Injective (Algebra.linearMap Qp B) := (algebraMap Qp B).injective
  have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := V) _ h1
  intro a b hab
  have : (TensorProduct.rid Qp V).symm a = (TensorProduct.rid Qp V).symm b := by
    apply h2
    simpa [TensorProduct.rid_symm_apply] using hab
  exact (TensorProduct.rid Qp V).symm.injective this
end Gen
end GlobalTheory.SeqDim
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.SeqDim
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]

theorem solution :
    Dcris PD ρ ⊓ LinearMap.range (incl (Qp := Qp) (B := B) (LL := LL) (V := V)) =
      (H0V ρ).map (incl (Qp := Qp) (B := B) (LL := LL) (V := V)) := by
  ext y
  constructor
  · rintro ⟨hy, v, rfl⟩
    refine ⟨v, (mem_H0V ρ v).2 fun g => ?_, rfl⟩
    apply GlobalTheory.SeqDim.portHelper2c8eb97f3845 PD
    have := (mem_Dcris PD ρ _).1 hy g
    rw [incl_apply, actVB_incl] at this
    exact this
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(mem_Dcris PD ρ _).2 fun g => ?_, v, rfl⟩
    rw [incl_apply, actVB_incl, (mem_H0V ρ v).1 hv g]
