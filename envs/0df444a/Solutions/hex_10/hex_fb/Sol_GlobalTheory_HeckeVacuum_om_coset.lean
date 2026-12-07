-- Prove2me | solution 1 for GlobalTheory.HeckeVacuum.om_coset
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:55:30.734544+00:00
-- url     : https://prove2.me/submissions/b083f2ef-e15d-4245-a981-668c1f8131c8

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_df.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameAtOfUnrAt
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeOfOddExponentSum
import Definitions.hex_e1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksProperties
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_54.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplit
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Theorems.hex_8e.hex_84.Thm_Formalism_L2_JoinChr_locU_val
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_HeckeVacuum_act_inj
import Theorems.hex_67.hex_8b.Thm_GlobalTheory_HeckeVacuum_act_mul
import Theorems.hex_4e.hex_a7.Thm_GlobalTheory_HeckeVacuum_act_one
import Theorems.hex_2d.hex_4d.Thm_GlobalTheory_HeckeVacuum_card_parity_sign_length_of_eq
import Theorems.hex_e7.hex_ca.Thm_GlobalTheory_HeckeVacuum_card_reps
import Theorems.hex_19.hex_fb.Thm_GlobalTheory_HeckeVacuum_exists_halfReps
import Theorems.hex_07.hex_8e.Thm_GlobalTheory_HeckeVacuum_inv_act_mem
import Theorems.hex_57.hex_e2.Thm_GlobalTheory_HeckeVacuum_keeps_inv
import Theorems.hex_0e.hex_93.Thm_GlobalTheory_HeckeVacuum_om_elt
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ce.hex_4c.Thm_GlobalTheory_SplitDetValue_det_modulus_chi
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_98.hex_ec.Thm_GlobalTheory_SplitLinear_absFin_of_mul_conj
import Theorems.hex_02.hex_e6.Thm_GlobalTheory_SplitLinear_det_conj
import Theorems.hex_41.hex_c7.Thm_GlobalTheory_SplitLinear_sqrt_index
import Theorems.hex_18.hex_f4.Thm_GlobalTheory_SplitLinear_suppAt_one
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}
theorem act_sub (h : GA D T) (u u' : WO S T) : actO S T 1 h (u - u') = actO S T 1 h u - actO S T 1 h u' :=
  map_sub (GlobalTheory.SplitHecke.actAdd S T 1 h) u u'
end GlobalTheory.HeckeVacuum
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}
section Move
variable {Λ : AddSubgroup (WO S T)} {b : AE D} {α k₁ k₂ : GA D T} {Δ : Finset (WO S T)}
open Classical
theorem IsHalfReps.move (h₁ : ∀ u, u ∈ Λ ↔ actO S T 1 k₁ u ∈ Λ) (h₂ : ∀ u, u ∈ Λ ↔ actO S T 1 k₂ u ∈ Λ)
    (h : IsHalfReps Λ b α Δ) : IsHalfReps Λ b (k₁ * α * k₂) (Δ.image (actO S T 1 k₁)) := by
  have key : ∀ u, actO S T 1 (k₁ * α * k₂)⁻¹ (actO S T 1 k₁ u) ∈ Λ ↔ actO S T 1 α⁻¹ u ∈ Λ := fun u => by
    rw [h₂, ← act_mul, ← act_mul, show k₂ * (k₁ * α * k₂)⁻¹ * k₁ = α⁻¹ by group]
  refine ⟨fun x hx => ?_, fun w hw => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨(key u).2 (h.1 u hu).1, GlobalTheory.SplitHecke.isHalf_actO _ _ (h.1 u hu).2⟩
  · obtain ⟨w, rfl⟩ : ∃ w', actO S T 1 k₁ w' = w := ⟨actO S T 1 k₁⁻¹ w, by rw [← act_mul, mul_inv_cancel, act_one]⟩
    obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := h.2 w ((key w).1 hw)
    refine ⟨_, ⟨Finset.mem_image_of_mem _ hx, by rwa [← act_sub, ← h₁]⟩, ?_⟩
    rintro _ ⟨hy, hy'⟩
    obtain ⟨y, hy₀, rfl⟩ := Finset.mem_image.1 hy
    rw [← act_sub, ← h₁] at hy'
    rw [hu y ⟨hy₀, hy'⟩]
end Move
end GlobalTheory.HeckeVacuum
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}
section Weil
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {e : AE D} {P : Pl D.host.E} {ϖ : 𝓞 D.host.E} {k : ℕ} {α : GA D T}
theorem card_halfReps (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) (hL : (ΛT : Set _) = L0c D T)
    (hP : IsIdemAt e P) (hϖ : ϖ ∈ P.asIdeal) (hϖ2 : ϖ ∉ P.asIdeal ^ 2) (hα : IsHeckeElt T e (ϖ : D.host.E) k α)
    {Δ : Finset (WO S T)} (hΔ : IsHalfReps (latO S T ΛS ΛT fun _ => True) (cA D e) α Δ) :
    Δ.card = Ideal.absNorm P.asIdeal ^ (k * S.rank) := by
  have he := hP.1
  have he' := GlobalTheory.SplitScalar.isSplitIdem_conj he
  have hle : ∀ w ∈ latO S T ΛS ΛT (fun _ => True), IsHalf (cA D e) w →
      actO S T 1⁻¹ α⁻¹ w ∈ latO S T ΛS ΛT (fun _ => True) := by
    rw [hL, inv_one]; exact inv_act_mem he hα
  have h1 := GlobalTheory.SplitLinear.sqrt_index hS.1 hT.1 he' (GlobalTheory.VecInv.isDetAt_detAt _ he'.1 S 1)
    (GlobalTheory.VecInv.isDetAt_detAt _ he'.1 T α) hle
  rw [inv_one, ← card_reps ((latO S T ΛS ΛT fun _ => True) ⊓ GlobalTheory.PlaceModel.half S T (cA D e))
    ((latO S T ΛS ΛT fun _ => True).comap (GlobalTheory.SplitHecke.actAdd S T 1 α⁻¹) ⊓ GlobalTheory.PlaceModel.half S T (cA D e))
    (R := Δ) (fun u hu => ⟨(hΔ.1 u hu).1, (GlobalTheory.PlaceModel.isHalf_iff S T).1 (hΔ.1 u hu).2⟩)
    fun w hw => (existsUnique_congr fun v => and_congr_right fun hv => ⟨fun h => ⟨h, (GlobalTheory.PlaceModel.half S T (cA D e)).sub_mem hw.2
      ((GlobalTheory.PlaceModel.isHalf_iff S T).1 (hΔ.1 v hv).2)⟩, fun h => h.1⟩).1 (hΔ.2 w hw.1)] at h1
  have hϖ0 : (ϖ : D.host.E) ≠ 0 := fun h => hϖ2 (by rw [show ϖ = 0 from RingOfIntegers.ext h]; exact zero_mem _)
  have hone : (1 : GA D T) ∈ Formalism.IndefR.Mult.locPart T (KsphC T ∅) e := by
    refine ⟨⟨one_mem _, fun y => ?_, by simp⟩, GlobalTheory.SplitLinear.suppAt_one e T⟩
    have h3 : finMat D.sp.cm.sig T.gram (1 : GA D T) = 1 := by
      change (mt T 1).map (finPart D) = 1
      rw [mt_one, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [h3, Matrix.one_mulVec]
  have h2 := (GlobalTheory.SplitDetValue.det_modulus_chi D T P e hP ϖ hϖ hϖ2 (Formalism.L2.JoinChr.locU he.1 (Units.mk0 _ hϖ0))
    (by rw [Formalism.L2.JoinChr.locU_val, Formalism.L2.JoinChr.locE, Units.val_mk0]; ring) k α hα 1
    hone 1 hone
    (GlobalTheory.VecInv.detAt e he.1 T α) (by rw [one_mul, mul_one]; exact GlobalTheory.VecInv.isDetAt_detAt _ he.1 T α)).1
  rw [map_one, GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.modFac,
    GlobalTheory.SplitLinear.absFin_of_mul_conj (GlobalTheory.SplitLinear.det_conj he'.1 (GlobalTheory.VecInv.isDetAt_detAt _ he.1 T α)), h2,
    inv_inv, show GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absFin D 1 = 1 by simp [GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absFin, GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absV],
    Real.one_rpow, one_mul] at h1
  exact card_parity_sign_length_of_eq (Nat.pos_of_ne_zero fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)) h1
end Weil
end GlobalTheory.HeckeVacuum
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
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}
theorem solution {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} {e : AE D} {P : Pl D.host.E} {ϖ : 𝓞 D.host.E} {k : ℕ}
    {α k₁ k₂ : GA D T} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {f : WO S T → ℂ}
    (hW : IsWeilDatumO ψ S T χS χT om) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) (hL : (ΛT : Set _) = L0c D T)
    (hP : IsIdemAt e P) (hϖ : ϖ ∈ P.asIdeal) (hϖ2 : ϖ ∉ P.asIdeal ^ 2) (hα : IsHeckeElt T e (ϖ : D.host.E) k α)
    (hf : IsThetaFunO ψ S T f) (hv : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f)
    (h₁ : ∀ u, u ∈ (latO S T ΛS ΛT fun _ => True) ↔ actO S T 1 k₁ u ∈ latO S T ΛS ΛT fun _ => True)
    (h₂ : ∀ u, u ∈ (latO S T ΛS ΛT fun _ => True) ↔ actO S T 1 k₂ u ∈ latO S T ΛS ΛT fun _ => True)
    (f₁ : om (1, k₁) f = f) (f₂ : om (1, k₂) f = f) :
    (∃ Δ, IsHalfReps (latO S T ΛS ΛT fun _ => True) (cA D e) (k₁ * α * k₂) Δ) ∧
      ∀ Δ, IsHalfReps (latO S T ΛS ΛT fun _ => True) (cA D e) (k₁ * α * k₂) Δ →
        Δ.card = Ideal.absNorm P.asIdeal ^ (k * S.rank) ∧
          om (1, k₁ * α * k₂) f = ((χS (GlobalTheory.VecInv.detAt e hP.1.1 T α) : ℂ) * ((Real.sqrt (Δ.card : ℝ) : ℝ) : ℂ)⁻¹) •
            ∑ u ∈ Δ, heisO ψ S T u f := by
  classical
  refine ⟨(exists_halfReps hS hT hL hP.1 hα).elim fun Δ h => ⟨_, h.move h₁ h₂⟩, fun Δ hΔ => ?_⟩
  have h := hΔ.move (keeps_inv h₁) (keeps_inv h₂)
  rw [show k₁⁻¹ * (k₁ * α * k₂) * k₂⁻¹ = α by group] at h
  have hc := Finset.card_image_of_injective Δ (act_inj (S := S) k₁⁻¹)
  refine ⟨by rw [← hc]; convert card_halfReps hS hT hL hP hϖ hϖ2 hα h, ?_⟩
  have h3 := om_elt hW hS hT hL hP.1 hα hf hv h
  rw [Finset.card_image_of_injective Δ (act_inj k₁⁻¹), Finset.sum_image fun _ _ _ _ h => act_inj k₁⁻¹ h] at h3
  rw [show ((1 : GA D S), k₁ * α * k₂) = (1, k₁) * (1, α) * (1, k₂) by simp, map_mul, map_mul, Module.End.mul_apply,
    Module.End.mul_apply, f₂, h3, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hW.om_heis _ _ _ _ hf, f₁, ← act_mul, mul_inv_cancel, act_one]
