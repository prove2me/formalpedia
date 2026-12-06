-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.eulerProd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:31:54.968572+00:00
-- url     : https://prove2.me/submissions/9caad93b-9c26-445b-b3ee-82a795785cc9

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7c.hex_c5.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerA
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Theorems.hex_97.hex_0d.Thm_GlobalTheory_AdelicUnitaryTop_countable_heightOneSpectrum
import Theorems.hex_dc.hex_39.Thm_GlobalTheory_ThK_Dbl_Euler_ae_mulVec
import Theorems.hex_53.hex_03.Thm_GlobalTheory_ThK_Dbl_Euler_isClosed_int
import Theorems.hex_2c.hex_51.Thm_GlobalTheory_ThK_Dbl_Euler_step
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {Y : Spc F E n} {v : Pl F}
theorem solution : EulerProd := by
  intro F E _ _ _ _ _ σ B n Y r s _ hY T μ hμ μl hl f fl hf h
  classical
  let A : Finset {v : Pl F // v ∉ T} → Set (UA σ Y.J) := fun S => {g | ∀ u ∈ {u | ∃ h : u ∉ T, ⟨u, h⟩ ∉ S}, IntAt u g}
  have e : ∀ S, (∏ v ∈ S, ∫ u, fl v.1 u.1 ∂μl v.1) * ∫ g in {g | ∀ v ∉ T, IntAt v g}, f g ∂μ = ∫ g in A S, f g ∂μ := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [A]
    | insert v S hv ih =>
      rw [Finset.prod_insert hv, mul_assoc, ih]
      refine Eq.trans ?_ (step hY.lat hμ (hl v).1 (hl v).2 hf (h v v.2).1 (h v v.2).2.1
        (P := {u | ∃ h : u ∉ T, ⟨u, h⟩ ∉ insert v S}) (by rintro ⟨_, h'⟩; exact h' (Finset.mem_insert_self _ _))).symm
      congr 3
      ext g
      refine forall_congr' fun u => imp_congr_left ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
      · by_cases e : u = v.1
        · exact .inl e
        · exact .inr ⟨h1, fun h3 => (Finset.mem_insert.1 h3).elim (fun h4 => e (congrArg Subtype.val h4)) h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨v.2, hv⟩
        · exact ⟨h1, fun h3 => h2 (Finset.mem_insert_of_mem h3)⟩
  have u : ⋃ S, A S = Set.univ := Set.eq_univ_of_forall fun g => by
    have c := Filter.eventually_cofinite.1 ((ae_mulVec hY.lat (mat g)).and (ae_mulVec hY.lat (mat g⁻¹)))
    refine Set.mem_iUnion.2 ⟨c.toFinset.subtype _, fun u ⟨_, h2⟩ => ?_⟩
    rw [Finset.mem_subtype, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at h2
    exact fun z hz h3 => ⟨h2.1 z hz h3, h2.2 z hz h3⟩
  have := GlobalTheory.AdelicUnitaryTop.countable_heightOneSpectrum F
  have := tendsto_setIntegral_of_monotone (s := A) (f := f) (μ := μ) (fun S => by
    simp only [A, Set.setOf_forall]
    exact (isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_int hY.lat u).measurableSet)
    (fun S S' hS g hg u ⟨h1, h2⟩ => hg u ⟨h1, fun h3 => h2 (hS h3)⟩) hf.integrableOn
  simpa only [e, u, Measure.restrict_univ] using this
