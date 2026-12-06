-- Prove2me | solution 1 for GlobalTheory.VacFactor.eq_smul_vacProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:17:35.127484+00:00
-- url     : https://prove2.me/submissions/07f5e459-346c-4f6e-b38b-eb35beb14775

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum
import Definitions.hex_f1.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumUniqueProductEigen
import Theorems.hex_fb.hex_a6.Thm_GlobalTheory_VacFactor_evalV_setOn_mem
import Theorems.hex_2a.hex_97.Thm_GlobalTheory_VacFactor_evalV_setOn_not
import Theorems.hex_ce.hex_6c.Thm_GlobalTheory_VacFactor_eigen_finset
import Theorems.hex_83.hex_72.Thm_GlobalTheory_VacFactor_finprod_split
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_71.hex_e4.Thm_GlobalTheory_SBRestrProd_sb_eq_sum_restrProd
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
open scoped Classical
open GlobalTheory GlobalTheory.VacFactor
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.VacFactor
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (ψ : AddChar (AF F) ℂ)
    (vac : ∀ v : Pl F, (κ → Fv F v) → ℂ) (Q : ∀ v : Pl F, Set (((κ → Fv F v) × (κ → Fv F v)) × ℂ)),
    (∀ v, vac v ∈ SB (κ → Fv F v)) → (∀ v, vac v ≠ 0) → (∀ᶠ v in cofinite, vac v = indO v) →
    (∀ v, ∀ φ ∈ SB (κ → Fv F v), (∀ q ∈ Q v, locOp ψ v q.1 φ = q.2 • φ) → ∃ a : ℂ, φ = a • vac v) →
    ∀ g ∈ SB (κ → Af F), (∀ v, ∀ q ∈ Q v, finOp ψ v q.1 g = q.2 • g) → ∃ a : ℂ, g = a • vacProd vac := by
  intro F _ _ κ _ ψ vac Q _ hne hvacO hline g hg heig
  obtain ⟨m, φ, -, hφstd, hrep⟩ := GlobalTheory.SBRestrProd.sb_eq_sum_restrProd g hg
  have hgood : ∀ᶠ v in cofinite, (∀ j, φ j v = indO v) ∧ vac v = indO v :=
    (Filter.eventually_all.mpr hφstd).and hvacO
  have hfin := Filter.eventually_cofinite.mp hgood
  set S := hfin.toFinset with hSdef
  have hout : ∀ u, u ∉ S → (∀ j, φ j u = indO u) ∧ vac u = indO u := by
    intro u hu
    by_contra h
    exact hu (hfin.mem_toFinset.mpr h)
  have hz : ∀ v, ∃ z, vac v z ≠ 0 := fun v => Function.ne_iff.mp (hne v)
  choose z₀ hz₀ using hz
  have hP0 : (∏ v ∈ S, vac v (z₀ v)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hz₀ v
  set R : (κ → Af F) → ℂ := fun y => ∏ᶠ u, if u ∈ S then (1 : ℂ) else indO u (fun i => evalV F u (y i)) with hR
  set c : ℂ := ∑ j, ∏ u ∈ S, φ j u (z₀ u) with hc
  have hvac : ∀ y, vacProd vac y = (∏ u ∈ S, vac u (fun i => evalV F u (y i))) * R y := by
    intro y
    rw [← finprod_split S y]
    unfold vacProd
    refine finprod_congr fun u => ?_
    split_ifs with h
    · rfl
    · rw [(hout u h).2]
  have hgS : ∀ y, g (setOn S y z₀) = c * R y := by
    intro y
    rw [hrep, hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← finprod_split S y]
    refine finprod_congr fun u => ?_
    split_ifs with h
    · congr 1
      exact funext fun i => evalV_setOn_mem y z₀ h i
    · rw [(hout u h).1 j]
      congr 1
      exact funext fun i => evalV_setOn_not y z₀ h i
  refine ⟨c / ∏ v ∈ S, vac v (z₀ v), funext fun y => ?_⟩
  have key := eigen_finset ψ vac Q hline hg heig z₀ y S
  rw [hgS] at key
  rw [Pi.smul_apply, smul_eq_mul, hvac]
  field_simp
  linear_combination key
end GlobalTheory.VacFactor
