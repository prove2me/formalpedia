-- Prove2me | solution 1 for GlobalTheory.SliceFinDim.glide
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:23:20.132094+00:00
-- url     : https://prove2.me/submissions/43d881c8-ed5c-4f49-ada3-7ff2fa6dedbb

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpan
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SliceFinDim
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.SliceFinDim
theorem _root_.solution {T ι : Type} (Z : T → Submodule ℂ V) (hZ : ∀ t, FiniteDimensional ℂ (Z t))
    (s : T → ι → V) (hs : ∀ t y, s t y ∈ Z t)
    (H : ∀ W : Submodule ℂ V, FiniteDimensional ℂ W → ∃ t y, s t y ∉ W) :
    ∃ (t : ℕ → T) (y : ℕ → ι) (β : ℕ → Module.Dual ℂ V), (∀ n, β n (s (t n) (y n)) = 1) ∧
      (∀ n m, n < m → ∀ v ∈ Z (t n), β m v = 0) ∧ (∀ v, ∀ᶠ n in atTop, β n v = 0) := by
  choose tt yy hty using H
  let step : {W : Submodule ℂ V // FiniteDimensional ℂ W} → {W : Submodule ℂ V // FiniteDimensional ℂ W} :=
    fun A => ⟨A.1 ⊔ Z (tt A.1 A.2), by haveI := A.2; haveI := hZ (tt A.1 A.2); infer_instance⟩
  let acc : ℕ → {W : Submodule ℂ V // FiniteDimensional ℂ W} :=
    fun n => Nat.rec ⟨⊥, inferInstance⟩ (fun _ A => step A) n
  have hacc : ∀ n, (acc (n + 1)).1 = (acc n).1 ⊔ Z (tt (acc n).1 (acc n).2) := fun n => rfl
  let Wn : ℕ → Submodule ℂ V := fun n => (acc n).1
  let t : ℕ → T := fun n => tt (acc n).1 (acc n).2
  let y : ℕ → ι := fun n => yy (acc n).1 (acc n).2
  have hnot : ∀ n, s (t n) (y n) ∉ Wn n := fun n => hty (acc n).1 (acc n).2
  have hmono : Monotone Wn := monotone_nat_of_le_succ fun n => by
    show (acc n).1 ≤ (acc (n + 1)).1
    rw [hacc]; exact le_sup_left
  have hZle : ∀ n, Z (t n) ≤ Wn (n + 1) := fun n => by
    show Z (t n) ≤ (acc (n + 1)).1
    rw [hacc]; exact le_sup_right
  let Winf : Submodule ℂ V := ⨆ n, Wn n
  have hWle : ∀ n, Wn n ≤ Winf := fun n => le_iSup Wn n
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl Winf
  have hnot' : ∀ n, s (t n) (y n) ∉ Wn n ⊔ Q := by
    intro n hmem
    obtain ⟨w, hw, q, hq, hwq⟩ := Submodule.mem_sup.1 hmem
    have hh : s (t n) (y n) ∈ Winf := hWle (n + 1) (hZle n (hs _ _))
    have hqW : q ∈ Winf := by
      have : q = s (t n) (y n) - w := by rw [← hwq]; abel
      rw [this]; exact Winf.sub_mem hh (hWle n hw)
    have hq0 : q = 0 := (Submodule.disjoint_def.1 hQ.disjoint) q hqW hq
    apply hnot n
    rw [← hwq, hq0, add_zero]; exact hw
  have key : ∀ n, ∃ b : Module.Dual ℂ V, b (s (t n) (y n)) = 1 ∧ ∀ v ∈ Wn n ⊔ Q, b v = 0 := by
    intro n
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (hnot' n) inferInstance
    refine ⟨(f (s (t n) (y n)))⁻¹ • f, ?_, fun v hv => ?_⟩
    · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf]
    · have h1 : f v ∈ (Wn n ⊔ Q).map f := Submodule.mem_map_of_mem hv
      rw [hmap] at h1
      rw [LinearMap.smul_apply, (Submodule.mem_bot ℂ).1 h1, smul_zero]
  choose β hβ1 hβ0 using key
  refine ⟨t, y, β, hβ1, fun n m hnm v hv => hβ0 m v (Submodule.mem_sup_left (hmono hnm (hZle n hv))), fun v => ?_⟩
  have hv : v ∈ Winf ⊔ Q := by rw [hQ.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨N, hN⟩ := (Submodule.mem_iSup_of_directed Wn hmono.directed_le).1 hw
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  rw [map_add, hβ0 n w (Submodule.mem_sup_left (hmono hn hN)), hβ0 n q (Submodule.mem_sup_right hq), add_zero]
end GlobalTheory.SliceFinDim
