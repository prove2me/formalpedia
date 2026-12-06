-- Prove2me | solution 1 for GlobalTheory.T.heisenbergRelations_extend_to_place_commonEigen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:39:18.260622+00:00
-- url     : https://prove2.me/submissions/b67deffd-fc98-4a6c-ac8a-9630d0093b55

import Mathlib
import Definitions.hex_7e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRelationsExtendToPlaceCommonEigen
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_1b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRelationsExtendToPlaceCommonEigenStatement
import Theorems.hex_5a.hex_69.Thm_GlobalTheory_DownLift_GenSplit_comb_fun_zero
import Theorems.hex_ed.hex_22.Thm_GlobalTheory_DownLift_GenSplit_comb_single
import Theorems.hex_6b.hex_78.Thm_GlobalTheory_DownLift_GenSplit_heisO_decomp
import Theorems.hex_4d.hex_c9.Thm_GlobalTheory_DownLift_GenSplit_heisO_fun_zero
import Theorems.hex_2c.hex_40.Thm_GlobalTheory_DownLift_GenSplit_heisO_injective
import Theorems.hex_79.hex_db.Thm_GlobalTheory_DownLift_GenSplit_offPl_sub_idem
import Theorems.hex_ab.hex_dc.Thm_GlobalTheory_DownLift_GenSplit_offPl_zero
import Theorems.hex_b4.hex_13.Thm_GlobalTheory_DownLift_GenSplit_relOff_factor
import Theorems.hex_5a.hex_44.Thm_GlobalTheory_PlaceTensor_idem_spec
import Theorems.hex_88.hex_7e.Thm_GlobalTheory_SplitScalar_heisL_apply
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_31.hex_f6.Thm_GlobalTheory_SplitScalar_heisO_sum
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_SplitScalar_isHalf_smul
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_SplitScalar_isHalf_sub
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_9c.hex_1d.Thm_GlobalTheory_joint_eigenvectors_eq_zero_of_sum_eq_zero
import Theorems.hex_4e.hex_3a.Thm_P2M_GlobalTheory_DownLift_GenSplit_psi_ne_zero__1b09ff90b193
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LatVac
variable {D : D7}
end GlobalTheory.LatVac
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LatVac
variable {D : D7}
end GlobalTheory.LatVac
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
namespace GlobalTheory.DownLift.GenSplit
variable {D : D7}
theorem relOff_dropPl_of_coEig : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (Sb : Finset (FinPl D))
    (v : FinPl D), v ∈ Sb → ∀ (p f : WO S T → ℂ), (∀ u, IsHalf (idem D (.inl v)) u → CoEig ψ S T p f u ∨
      ∃ l, IsHalf (idem D (.inl v)) l ∧ CoEig ψ S T p f l ∧ ψ (symplO S T l u) ≠ 1) →
    RelOff ψ S T Sb p f → RelOff ψ S T (dropPl Sb v) p f := by
  classical
  intro D ψ S T Sb v _ p f hH hR c hc hcp
  have hrest : ∀ u : WO S T, OffPl (dropPl Sb v) u → OffPl Sb (u - idem D (.inl v) • u) :=
    fun u hu => offPl_sub_idem hu
  obtain ⟨hidem, -, hconj, -, -⟩ := GlobalTheory.PlaceTensor.idem_spec D
  obtain ⟨b, hb⟩ : ∃ b, b = idem D (.inl v) := ⟨_, rfl⟩
  rw [← hb] at hH hrest
  have hb2 : b * b = b := by rw [hb]; exact hidem _
  have hcb : cA D b = b := by rw [hb]; exact hconj _
  by_cases hp0 : p = 0
  · have hf0 : f = 0 := by
      have h1 := hR (Finsupp.single 0 1) (fun u hu => by
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hu)]; exact offPl_zero Sb S T) (by
        rw [comb_single, GlobalTheory.SplitScalar.heisO_zero, one_smul, hp0])
      rwa [comb_single, GlobalTheory.SplitScalar.heisO_zero, one_smul] at h1
    rw [hf0, comb_fun_zero]

  have hcl : ∀ l : {l : WO S T // IsHalf b l ∧ CoEig ψ S T p f l}, ∃ z : ℂ, z ≠ 0 ∧
      heisO ψ S T l.1 p = z • p ∧ heisO ψ S T l.1 f = z • f := by
    rintro ⟨l, -, z, h1, h2⟩
    refine ⟨z, fun hz => hp0 ?_, h1, h2⟩
    apply heisO_injective ψ S T l
    rw [h1, hz, zero_smul, heisO_fun_zero]
  choose cl hcl0 hclp _ using hcl
  obtain ⟨χ, hχ⟩ : ∃ χ : WO S T → {l : WO S T // IsHalf b l ∧ CoEig ψ S T p f l} → ℂ,
      ∀ u l, χ u l = ψ (symplO S T l.1 u) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : (WO S T → ℂ) → ({l : WO S T // IsHalf b l ∧ CoEig ψ S T p f l} → ℂ) → (WO S T → ℂ),
      ∀ X k, V X k = ∑ u ∈ c.support with χ u = k, c u • heisO ψ S T u X := ⟨_, fun _ _ => rfl⟩
  have hcomb : ∀ X, ∑ k ∈ c.support.image χ, V X k = comb ψ S T c X := by
    intro X
    simp only [hV]
    exact Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem χ hu) _
  have heig : ∀ k ∈ c.support.image χ, ∀ l, GlobalTheory.SplitScalar.heisL ψ S T l.1 (V p k) = (k l * cl l) • V p k := by
    intro k _ l
    rw [GlobalTheory.SplitScalar.heisL_apply, hV, GlobalTheory.SplitScalar.heisO_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← (Finset.mem_filter.1 hu).2, hχ, GlobalTheory.SplitScalar.heisO_smul, GlobalTheory.SplitScalar.heisO_comm, hclp,
      GlobalTheory.SplitScalar.heisO_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hVp : ∀ k ∈ c.support.image χ, V p k = 0 :=
    GlobalTheory.joint_eigenvectors_eq_zero_of_sum_eq_zero _ _ _ (fun l => GlobalTheory.SplitScalar.heisL ψ S T l.1)
      (fun k l => k l * cl l) (V p) _ heig
      (fun k1 _ k2 _ h => funext fun l => mul_right_cancel₀ (hcl0 l) (congrFun h l)) (by rw [hcomb]; exact hcp)
  have hVf : ∀ k ∈ c.support.image χ, V f k = 0 := by
    intro k hk
    obtain ⟨u0, _, hu0k⟩ := Finset.mem_image.1 hk
    have hCo : ∀ u ∈ c.support.filter (fun u => χ u = k), ∃ z : ℂ,
        heisO ψ S T (b • u - b • u0) p = z • p ∧ heisO ψ S T (b • u - b • u0) f = z • f := by
      intro u hu
      have hχu := (Finset.mem_filter.1 hu).2
      rcases hH _ (GlobalTheory.SplitScalar.isHalf_sub (GlobalTheory.SplitScalar.isHalf_smul hb2 u)
          (GlobalTheory.SplitScalar.isHalf_smul hb2 u0)) with h | ⟨l, hl, hlco, hne⟩
      · exact h
      · exfalso
        apply hne
        have e1 : ψ (symplO S T l u) = ψ (symplO S T l u0) := by
          have := congrFun (hχu.trans hu0k.symm) ⟨l, hl, hlco⟩
          rwa [hχ, hχ] at this
        have hbl : ∀ x, symplO S T l (b • x) = symplO S T l x := fun x => by
          conv_lhs => rw [← hcb]
          rw [← GlobalTheory.SplitScalar.symplO_smul, (GlobalTheory.SplitScalar.isHalf_iff _ l).1 hl]
        have e2 : symplO S T l (b • u - b • u0) + symplO S T l (b • u0) = symplO S T l (b • u) := by
          rw [← GlobalTheory.LatVac.symplO_add_right, sub_add_cancel]
        rw [hbl, hbl] at e2
        have e3 := congrArg ψ e2
        rw [AddChar.map_add_eq_mul, e1] at e3
        exact mul_right_cancel₀ (psi_ne_zero' ψ _) (e3.trans (one_mul _).symm)
    choose! eco hecp hecf using hCo
    have key := relOff_factor hR (b • u0) (c.support.filter fun u => χ u = k) c
      (fun u => (ψ (symplOH S T (b • u0) (u - b • u0)))⁻¹ * eco u) (fun u => u - b • u)
      (fun u hu => hrest u (hc u (Finset.mem_filter.1 hu).1))
      (fun u hu => heisO_decomp ψ S T hb2 hcb u u0 p _ (hecp u hu))
      (fun u hu => heisO_decomp ψ S T hb2 hcb u u0 f _ (hecf u hu))
      (by rw [← hV]; exact hVp k hk)
    rw [hV]
    exact key
  rw [← hcomb f]
  exact Finset.sum_eq_zero hVf
end GlobalTheory.DownLift.GenSplit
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (Sb : Finset (FinPl D)) (v : FinPl D), v ∈ Sb → ∀ (p f : WO S T → ℂ), (∀ u, IsHalf (idem D (.inl v)) u → CoEig ψ S T p f u ∨ ∃ l, IsHalf (idem D (.inl v)) l ∧ CoEig ψ S T p f l ∧ ψ (symplO S T l u) ≠ 1) → RelOff ψ S T Sb p f → RelOff ψ S T (dropPl Sb v) p f := by
  first | exact @GlobalTheory.DownLift.GenSplit.relOff_dropPl_of_coEig | exact GlobalTheory.DownLift.GenSplit.relOff_dropPl_of_coEig | (intros; apply GlobalTheory.DownLift.GenSplit.relOff_dropPl_of_coEig <;> assumption)
