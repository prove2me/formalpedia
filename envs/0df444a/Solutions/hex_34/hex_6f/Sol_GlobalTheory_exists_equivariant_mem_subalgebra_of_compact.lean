-- Prove2me | solution 1 for GlobalTheory.exists_equivariant_mem_subalgebra_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:24:50.639214+00:00
-- url     : https://prove2.me/submissions/c65d33a9-3a7c-4c4c-852c-61bfbd16adb8

import Mathlib
import Definitions.hex_fb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRep
import Theorems.hex_bb.hex_63.Thm_GlobalTheory_continuous_integral_continuousMap_compact
import Theorems.hex_59.hex_f0.Thm_GlobalTheory_integral_translate_mem_of_finiteDimensional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (Q : Subgroup G), IsCompact (Q : Set G) →
    ∀ (d : ℕ) (ρ : Q →* Matrix (Fin d) (Fin d) ℂ), Continuous ρ → ∀ A : Subalgebra ℂ (G → ℂ), (∀ f ∈ A, Continuous f) → (∀ f ∈ A, star f ∈ A) →
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∃ f ∈ A, f x ≠ f y) →
      (∀ f ∈ A, ∃ V : Submodule ℂ (G → ℂ), FiniteDimensional ℂ V ∧ f ∈ V ∧ (∀ w ∈ V, w ∈ A) ∧ ∀ w ∈ V, ∀ q ∈ Q, (fun g => w (q * g)) ∈ V) →
      ∀ v : Fin d → ℂ, ∃ f : Fin d → G → ℂ, (∀ i, f i ∈ A) ∧ (∀ i, f i 1 = v i) ∧
        ∀ (q : Q) (g : G), (fun i => f i ((q : G) * g)) = Matrix.mulVec (ρ q) (fun i => f i g) := by
  intro G _ _ _ _ Q hQ d ρ hρ A hAc hAs hsep hfin v
  haveI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  letI : MeasurableSpace Q := borel Q
  haveI : BorelSpace Q := ⟨rfl⟩
  let μ : Measure Q := Measure.haarMeasure ⊤
  haveI : IsProbabilityMeasure μ := ⟨by
    have := Measure.haarMeasure_self (G := Q) (K₀ := ⊤)
    simpa using this⟩
  have hint : ∀ f : Q → ℂ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hρc : ∀ i j, Continuous fun q => ρ q i j := fun i j => hρ.matrix_elem i j
  let S : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {v | ∃ f : Fin d → G → ℂ, (∀ i, f i ∈ A) ∧ (∀ i, f i 1 = v i) ∧
        ∀ (q : Q) (g : G), (fun i => f i ((q : G) * g)) = Matrix.mulVec (ρ q) (fun i => f i g)}
      zero_mem' := ⟨0, fun _ => A.zero_mem, fun _ => rfl, fun q g => by
        funext i; simp [Matrix.mulVec, dotProduct]⟩
      add_mem' := by
        rintro v w ⟨f, hf1, hf2, hf3⟩ ⟨h, hh1, hh2, hh3⟩
        refine ⟨f + h, fun i => A.add_mem (hf1 i) (hh1 i), fun i => by simp [hf2, hh2],
          fun q g => ?_⟩
        have : (fun i => (f + h) i g) = (fun i => f i g) + (fun i => h i g) := rfl
        rw [this, Matrix.mulVec_add, ← hf3, ← hh3]; rfl
      smul_mem' := by
        rintro c v ⟨f, hf1, hf2, hf3⟩
        refine ⟨c • f, fun i => A.smul_mem (hf1 i) c, fun i => by simp [hf2], fun q g => ?_⟩
        have : (fun i => (c • f) i g) = c • (fun i => f i g) := rfl
        rw [this, Matrix.mulVec_smul, ← hf3]; rfl }
  change v ∈ S
  have hS : IsClosed (S : Set (Fin d → ℂ)) := S.closed_of_finiteDimensional
  let r : Fin d → Fin d → C(Q, ℂ) := fun i j => ⟨fun q => ρ q i j, hρc i j⟩
  let ι : C(Q, Q) := ⟨fun q => q⁻¹, continuous_inv⟩
  let Φ : (Fin d → C(Q, ℂ)) → (Fin d → ℂ) := fun F i =>
    ∑ j, ∫ q, (r i j * (F j).comp ι) q ∂μ
  have hΦ : Continuous Φ := by
    refine continuous_pi fun i => continuous_finset_sum _ fun j _ => ?_
    refine (continuous_integral_continuousMap_compact μ).comp ?_
    exact continuous_const.mul ((ContinuousMap.continuous_precomp ι).comp (continuous_apply j))
  let B : StarSubalgebra ℂ C(Q, ℂ) :=
    { carrier := {F | ∃ P ∈ A, ∀ q : Q, F q = P q}
      mul_mem' := by
        rintro F H ⟨P, hP, h1⟩ ⟨R, hR, h2⟩
        exact ⟨P * R, A.mul_mem hP hR, fun q => by simp [h1, h2]⟩
      add_mem' := by
        rintro F H ⟨P, hP, h1⟩ ⟨R, hR, h2⟩
        exact ⟨P + R, A.add_mem hP hR, fun q => by simp [h1, h2]⟩
      algebraMap_mem' := fun c => ⟨algebraMap ℂ _ c, A.algebraMap_mem c, fun q => rfl⟩
      star_mem' := by
        rintro F ⟨P, hP, h1⟩
        exact ⟨star P, hAs P hP, fun q => by simp [h1]⟩ }
  have hBsep : B.SeparatesPoints := by
    intro x y hxy
    obtain ⟨f, hf, hne⟩ := hsep x x.2 y y.2 (fun h => hxy (Subtype.ext h))
    exact ⟨_, ⟨⟨fun q : Q => f q, (hAc f hf).comp continuous_subtype_val⟩,
      ⟨f, hf, fun _ => rfl⟩, rfl⟩, hne⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hBsep
  have hBd : Dense (B : Set C(Q, ℂ)) := by
    intro F
    have : F ∈ B.topologicalClosure := htop ▸ StarSubalgebra.mem_top
    exact this
  have hdense : Dense (Set.pi Set.univ fun _ : Fin d => (B : Set C(Q, ℂ))) :=
    dense_pi Set.univ fun _ _ => hBd
  have hmem : ∀ F ∈ Set.pi Set.univ fun _ : Fin d => (B : Set C(Q, ℂ)), Φ F ∈ S := by
    intro F hF
    have hF' : ∀ j, ∃ P ∈ A, ∀ q : Q, F j q = P q := fun j => hF j (Set.mem_univ j)
    choose P hPA hPF using hF'
    have hPc : ∀ j g, Continuous fun q : Q => P j (((q⁻¹ : Q) : G) * g) := fun j g =>
      (hAc _ (hPA j)).comp (by fun_prop)
    refine ⟨fun i g => ∑ j, ∫ q, ρ q i j * P j (((q⁻¹ : Q) : G) * g) ∂μ, fun i => ?_,
      fun i => ?_, fun q₀ g => ?_⟩
    · have : (fun g => ∑ j, ∫ q, ρ q i j * P j (((q⁻¹ : Q) : G) * g) ∂μ) =
          ∑ j, fun g => ∫ q, ρ q i j * P j (((q⁻¹ : Q) : G) * g) ∂μ := by
        funext g; simp only [Finset.sum_apply]
      beta_reduce
      rw [this]
      refine A.sum_mem fun j _ => ?_
      obtain ⟨V, hVf, hPV, hVA, hV⟩ := hfin _ (hPA j)
      exact hVA _ (integral_translate_mem_of_finiteDimensional Q μ V hV _ hPV (hAc _ (hPA j)) _
        (hρc i j))
    · simp only [Φ, r, ι, mul_one, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, hPF]
    · funext i
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_mul_left_eq_self _ q₀]
      simp only [← integral_const_mul]
      rw [← integral_finset_sum]
      swap
      · intro k _
        exact hint _ (continuous_const.mul ((hρc k j).mul (hPc j g)))
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [map_mul, Matrix.mul_apply, Finset.sum_mul, mul_inv_rev, Subgroup.coe_mul,
        Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
  have hall : ∀ F, Φ F ∈ S := by
    intro F
    have h := closure_minimal (s := Set.pi Set.univ fun _ : Fin d => (B : Set C(Q, ℂ)))
      (t := Φ ⁻¹' S) hmem (hS.preimage hΦ)
    exact h (hdense F)
  let F₀ : Fin d → C(Q, ℂ) := fun j => ⟨fun q => ∑ k, ρ q j k * v k,
    continuous_finset_sum _ fun k _ => (hρc j k).mul continuous_const⟩
  have hv : Φ F₀ = v := by
    funext i
    simp only [Φ]
    rw [← integral_finset_sum _ fun j _ => hint _ (ContinuousMap.continuous _)]
    have : ∀ q : Q, ∑ j, (r i j * (F₀ j).comp ι) q = v i := by
      intro q
      have h : (ρ q).mulVec ((ρ q⁻¹).mulVec v) = v := by
        rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
      exact congrFun h i
    simp only [this]
    simp
  exact hv ▸ hall F₀
end GlobalTheory
