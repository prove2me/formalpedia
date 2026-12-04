-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SatakeVectors.isSatVecGL_of_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:54:00.511045+00:00
-- url     : https://prove2.me/submissions/207648d1-29e2-436c-bfb4-7888b489d44b

import Definitions.hex_c4.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatDefs
import Definitions.hex_8d.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreB
import Definitions.hex_b5.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreC
import Definitions.hex_02.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreD
import Definitions.hex_dd.hex_59.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDiscreteUOfIsDiscrete
import Definitions.hex_3d.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCore
import Theorems.hex_64.hex_81.Thm_PositivityTheory_Rg_Rs_SatakeVectors_Core_evT_piTensor_locRepU
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_93.hex_75.Thm_Formalism_UG_Final_GLintComm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_72.hex_2c.Thm_GlobalTheory_CuspRep_LocSph_comm_locGL
import Theorems.hex_50.hex_57.Thm_GlobalTheory_CuspRep_LocUniq_comm_locGL
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_LFun_IsSatVecGL_of_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_LFun_IsSatVecU_of_map
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_78.hex_31.Thm_GlobalTheory_SmGL_MultiIrr_exists_tensor
import Theorems.hex_f4.hex_65.Thm_PositivityTheory_Rg_Rs_SatakeVectors_Core_commute_finGL_locGL
import Theorems.hex_8b.hex_19.Thm_PositivityTheory_Rg_Rs_SatakeVectors_Core_exists_split_at
import Theorems.hex_1e.hex_4b.Thm_PositivityTheory_Rg_Rs_SatakeVectors_Core_exists_tensor
import Theorems.hex_c4.hex_da.Thm_PositivityTheory_Rg_Rs_SatakeVectors_Core_finGL_locGL_leviEmb
import Theorems.hex_df.hex_c6.Thm_PositivityTheory_Rg_Rs_SatakeVectors_Core_finGL_locGL_mem_unipRad
import Theorems.hex_63.hex_9b.Thm_PositivityTheory_Rg_Rs_SatakeVectors_Core_heckeVec_apply
import Theorems.hex_23.hex_e4.Thm_PositivityTheory_Rg_Rs_SatakeVectors_Core_isSatVecGL_of_levi
import Theorems.hex_80.hex_fa.Thm_PositivityTheory_Rg_Rs_SatakeVectors_Core_iwasawa_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SatakeVectors
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
open PositivityTheory.Rg.Rs.SatakeVectors.Core
namespace PositivityTheory.Rg.Rs.SatakeVectors
theorem _root_.solution {c N : ℕ} {n : Fin c → ℕ} (h : ∑ i, n i = N) {w : HeightOneSpectrum (𝓞 E)}
    (U : ∀ i, Submodule ℂ (Sm E (n i)))
    (hst : ∀ i (g : GL (Fin (n i)) (Af E)), ∀ ψ ∈ U i, finRep E (n i) g ψ ∈ U i)
    (hsm : ∀ i, ∀ ψ ∈ U i, IsOpen {g : GL (Fin (n i)) (w.adicCompletion E) | finRep E (n i) (locGL E (n i) w g) ψ = ψ})
    (S : Fin c → Multiset ℂˣ) (hS : ∀ i, SatLike (U i) w (S i))
    {F : Sm E N} (h0 : F ≠ 0) (hK : ∀ k ∈ GlobalTheory.LFun.KGL w N, finRep E N (locGL E N w k) F = F)
    (hu : ∀ u ∈ unipRad (Ad E) (stdBlocks n h), ∀ g, F.1 (u * g) = F.1 g)
    (ht : ∀ (k : Kinf E N) (g : GL (Fin N) (Af E)),
      (fun m => F.1 (leviEmb (Ad E) (stdBlocks n h) m * (infGL E N (Unitary.toUnits k) * finGL E N g))) ∈
        GlobalTheory.BCWords.tensorSp U) :
    GlobalTheory.LFun.IsSatVecGL w ((finRep E N).comp (locGL E N w)) F
      (∑ i, (S i).map (· * qU w ((modExp (fun i => Fin (n i)) i : ℂ) / 2))) := by
  classical
  set Bt := ∑ i, (S i).map (· * qU w ((modExp (fun i => Fin (n i)) i : ℂ) / 2)) with hBt

  have key : ∀ y₀ : GA E N,
      Matrix.GeneralLinearGroup.map (pLoc E w) (Matrix.GeneralLinearGroup.map (pFin E) y₀) = 1 →
      locFn w F y₀ = 0 ∨ GlobalTheory.LFun.IsSatVecGL w (GlobalTheory.PRep.rightReg ℂ _ ℂ) (locFn w F y₀) Bt := by
    intro y₀ hy₀
    by_cases hG0 : locFn w F y₀ = 0
    · exact Or.inl hG0
    right
    obtain ⟨u, hu₀, m, k, hy⟩ := iwasawa_inf n h y₀
    set g₀ := Matrix.GeneralLinearGroup.map (pFin E) y₀ with hg₀
    obtain ⟨v, hv⟩ := exists_tensor U (ht k g₀)
    have hs : ∀ i, GlobalTheory.PRep.IsSmooth (locRepU w (U i) (hst i)) := fun i ψ => by
      have e : {g : GL (Fin (n i)) (w.adicCompletion E) | locRepU w (U i) (hst i) g ψ = ψ} =
          {g | finRep E (n i) (locGL E (n i) w g) ψ.1 = ψ.1} := by
        ext g; exact Subtype.ext_iff
      rw [e]; exact hsm i ψ.1 ψ.2
    have hS' : ∀ i, ∀ x ∈ GlobalTheory.PRep.fixed (locRepU w (U i) (hst i)) (GlobalTheory.LFun.KGL w (n i)), x ≠ 0 →
        GlobalTheory.LFun.IsSatVecGL w (locRepU w (U i) (hst i)) x (S i) := fun i x hx hx0 =>
      GlobalTheory.LFun.IsSatVecGL.of_map (U i).subtype (fun _ _ => rfl) Subtype.val_injective
        (hS i x.1 x.2 (fun k' hk' => congrArg Subtype.val (GlobalTheory.LGrp.mem_fixed.1 hx k' hk'))
          fun e => hx0 (Subtype.ext e))

    have hcomm : ∀ x : GL (Fin N) (w.adicCompletion E),
        (infGL E N (Unitary.toUnits k) * finGL E N g₀) * finGL E N (locGL E N w x) =
          finGL E N (locGL E N w x) * (infGL E N (Unitary.toUnits k) * finGL E N g₀) := fun x => by
      rw [mul_assoc, ← map_mul, LocSph.comm_locGL w g₀ hy₀ x, map_mul, ← mul_assoc, ← mul_assoc, infGL_comm]
    refine isSatVecGL_of_levi h (X := fun i => U i) (π := fun i => locRepU w (U i) (hst i)) hs S hS'
      (fun i => qU w ((modExp (fun i => Fin (n i)) i : ℂ) / 2)) (fun i => rfl)
      (fun i => evAt (U i) (infGL E (n i) (m i))) (locFn w F y₀) (fun g k' hk' => ?_) (fun u' hu' g => ?_) v
      (fun μ => ?_) hG0
    · show F.1 (y₀ * finGL E N (locGL E N w (g * k'))) = F.1 (y₀ * finGL E N (locGL E N w g))
      rw [map_mul, map_mul, ← mul_assoc]
      exact congrArg (fun φ : Sm E N => φ.1 (y₀ * finGL E N (locGL E N w g))) (hK k' hk')
    · show F.1 (y₀ * finGL E N (locGL E N w (u' * g))) = F.1 (y₀ * finGL E N (locGL E N w g))
      rw [map_mul, map_mul, ← mul_assoc, commute_finGL_locGL w hy₀, mul_assoc]
      exact hu _ (finGL_locGL_mem_unipRad n h w hu') _
    · rw [evT_piTensor_locRepU, ← hv]
      show F.1 (y₀ * finGL E N (locGL E N w (leviEmb (w.adicCompletion E) (stdBlocks n h) μ))) = _
      rw [hy, mul_assoc (u * _), hcomm, finGL_locGL_leviEmb, ← mul_assoc, mul_assoc u, ← map_mul, mul_assoc, hu _ hu₀]
      rfl
  have hL : ∀ (y₀ : GA E N) (g₁ : GL (Fin N) (w.adicCompletion E)),
      locFn w F (y₀ * finGL E N (locGL E N w g₁)) = fun g => locFn w F y₀ (g₁ * g) := fun y₀ g₁ => funext fun g => by
    show F.1 (y₀ * finGL E N (locGL E N w g₁) * finGL E N (locGL E N w g)) =
      F.1 (y₀ * finGL E N (locGL E N w (g₁ * g)))
    rw [map_mul, map_mul, mul_assoc]
  let large₂ : GL (Fin N) (w.adicCompletion E) →
      ((GL (Fin N) (w.adicCompletion E) → ℂ) →ₗ[ℂ] (GL (Fin N) (w.adicCompletion E) → ℂ)) :=
    fun g₁ => LinearMap.funLeft ℂ ℂ (g₁ * ·)
  have hLe : ∀ g₁ x (φ : GL (Fin N) (w.adicCompletion E) → ℂ),
      large₂ g₁ (GlobalTheory.PRep.rightReg ℂ _ ℂ x φ) = GlobalTheory.PRep.rightReg ℂ _ ℂ x (large₂ g₁ φ) := fun g₁ x φ => funext fun g => by
    show φ (g₁ * g * x) = φ (g₁ * (g * x))
    rw [mul_assoc]
  obtain ⟨y, hy⟩ : ∃ y, F.1 y ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h0 (Subtype.ext (funext hc))
  obtain ⟨y₀, g₁, hy₀, rfl⟩ := exists_split_at w y
  have hne : locFn w F y₀ ≠ 0 := fun e => hy (congrFun e g₁)
  have hsat := (key y₀ hy₀).resolve_left hne
  refine ⟨h0, GlobalTheory.LGrp.mem_fixed.2 fun k' hk' => hK k' hk', hsat.2.2.1, fun ϖ hϖ j hj => ?_⟩
  refine Subtype.ext (funext fun y' => ?_)
  obtain ⟨y₁, g₂, hy₁, rfl⟩ := exists_split_at w y'
  rw [heckeVec_apply w (GlobalTheory.LFun.Tj_mem_hecke hϖ j)]
  change GlobalTheory.LFun.heckeVec _ _ _ (locFn w F (y₁ * finGL E N (locGL E N w g₂))) 1 =
    GlobalTheory.LFun.satEig (Formalism.UG.qV E w) N Bt j * F.1 (y₁ * finGL E N (locGL E N w g₂))
  rw [hL, show (fun g => locFn w F y₁ (g₂ * g)) = large₂ g₂ (locFn w F y₁) from rfl,
    ← GlobalTheory.LFun.map_heckeVec (Formalism.UG.Final.GLintComm E w N) (GlobalTheory.LFun.Tj_mem_hecke hϖ j) (large₂ g₂) (hLe g₂)]
  show GlobalTheory.LFun.heckeVec _ _ _ (locFn w F y₁) (g₂ * 1) = _
  rcases key y₁ hy₁ with h1 | h1
  · have e0 : F.1 (y₁ * finGL E N (locGL E N w g₂)) = 0 := congrFun h1 g₂
    rw [h1, e0, mul_zero]
    have := (GlobalTheory.LFun.SatCompare.heckeLin (Formalism.UG.Final.GLintComm E w N) (GlobalTheory.LFun.Tj_mem_hecke hϖ j)
      (GlobalTheory.PRep.rightReg ℂ (GL (Fin N) (w.adicCompletion E)) ℂ)).map_zero
    exact congrFun this _
  · rw [h1.2.2.2 ϖ hϖ j hj, mul_one]
    rfl
end PositivityTheory.Rg.Rs.SatakeVectors
