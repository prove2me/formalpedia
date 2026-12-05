-- Prove2me | solution 1 for GlobalTheory.Grid.Sep.slots
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:00:37.355005+00:00
-- url     : https://prove2.me/submissions/f3d603c4-e155-4cea-9f42-9cb1cf2a6f02

import Mathlib
import Definitions.hex_f3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormGardingVector
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultTEqZero
import Theorems.hex_f4.hex_68.Thm_GlobalTheory_Grid_Sep_exists_umat
import Theorems.hex_30.hex_c1.Thm_GlobalTheory_SmVec_IsTest_integrable
import Theorems.hex_66.hex_cb.Thm_GlobalTheory_SmVec_conj_mem_UH
import Theorems.hex_7c.hex_8a.Thm_GlobalTheory_SmVec_continuous_orbit
import Theorems.hex_37.hex_50.Thm_GlobalTheory_SmVec_eq_zero_of_forall_test
import Theorems.hex_0f.hex_15.Thm_GlobalTheory_SmVec_ext_inner_smooth
import Theorems.hex_13.hex_00.Thm_GlobalTheory_SmVec_gard_mem
import Theorems.hex_0c.hex_8e.Thm_GlobalTheory_SmVec_gram_unit
import Theorems.hex_a8.hex_9f.Thm_GlobalTheory_SmVec_inner_gard
import Theorems.hex_ea.hex_a5.Thm_GlobalTheory_SmVec_isURepOn_trRep
import Theorems.hex_bf.hex_bc.Thm_GlobalTheory_SmVec_norm_gard_le
import Theorems.hex_f8.hex_2d.Thm_GlobalTheory_SmVec_sigma_mem
import Theorems.hex_93.hex_c2.Thm_GlobalTheory_SmVec_sm_eq
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmVec_trRep_conj
import Theorems.hex_75.hex_02.Thm_GlobalTheory_SmVec_word_adjoint
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_90.hex_49.Thm_GlobalTheory_T_gardingVector_derivative_eq_gardingVector
import Theorems.hex_1c.hex_ee.Thm_GlobalTheory_T_smooth_vector_word_action_continuous
import Theorems.hex_42.hex_5d.Thm_GlobalTheory_T_sobolevContinuousForm_sum_lieWord_inner
import Theorems.hex_cf.hex_30.Thm_GlobalTheory_hilbert_schur
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Grid.Sep
theorem density {G H ι : Type} [Group G] [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hn : ∀ g v, ‖π g v‖ = ‖v‖)
    (hi : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, π g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (L : ι → (H →L[ℂ] ℂ)) (v : ι → H) (h : ∀ g, ∑ i, L i (π g (v i)) = 0) (A : H →ₗ[ℂ] H) :
    ∑ i, L i (A (v i)) = 0 := by
  classical
  have key : ∀ T : H →L[ℂ] H, ∑ i, L i (T (v i)) = 0 := by
    intro T
    let e := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : ι => H)
    let amp : (H →L[ℂ] H) → (PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) := fun B =>
      e.symm.toContinuousLinearMap ∘L
        (ContinuousLinearMap.pi fun i => B ∘L ContinuousLinearMap.proj i) ∘L e.toContinuousLinearMap
    have hamp : ∀ B x i, (amp B x).ofLp i = B (x.ofLp i) := fun _ _ _ => rfl
    let ξ : PiLp 2 (fun _ : ι => H) := WithLp.toLp 2 v
    have hξ : ∀ i, ξ.ofLp i = v i := fun _ => rfl
    let S0 : Submodule ℂ (PiLp 2 (fun _ : ι => H)) := Submodule.span ℂ (Set.range fun g => amp (π g) ξ)
    let S := S0.topologicalClosure
    have : CompleteSpace S := S0.isClosed_topologicalClosure.completeSpace_coe
    have hmul : ∀ g g' x, amp (π (g * g')) x = amp (π g) (amp (π g') x) := by
      intro g g' x
      refine (WithLp.ext_iff 2).2 (funext fun i => ?_)
      simp only [hamp, map_mul, ContinuousLinearMap.mul_apply]
    have hone : ∀ x, amp (π 1) x = x := by
      intro x
      refine (WithLp.ext_iff 2).2 (funext fun i => ?_)
      simp only [hamp, map_one, ContinuousLinearMap.one_apply]
    have hS0 : ∀ g, S0 ≤ S0.comap (amp (π g)).toLinearMap := by
      intro g
      rw [Submodule.span_le]
      rintro _ ⟨g', rfl⟩
      show amp (π g) (amp (π g') ξ) ∈ S0
      rw [← hmul]
      exact Submodule.subset_span ⟨g * g', rfl⟩
    have hS : ∀ g, ∀ x ∈ S, amp (π g) x ∈ S := by
      intro g x hx
      have h1 : S0 ≤ S.comap (amp (π g)).toLinearMap := fun y hy => S0.le_topologicalClosure (hS0 g hy)
      have h2 : IsClosed ((S.comap (amp (π g)).toLinearMap : Submodule ℂ _) : Set (PiLp 2 (fun _ : ι => H))) :=
        S0.isClosed_topologicalClosure.preimage (amp (π g)).continuous
      exact Submodule.topologicalClosure_minimal S0 h1 h2 hx
    have hinH : ∀ g (a b : H), ⟪π g a, π g b⟫_ℂ = ⟪a, b⟫_ℂ := fun g a b =>
      ({ toLinearMap := (π g).toLinearMap, norm_map' := hn g } : H →ₗᵢ[ℂ] H).inner_map_map a b
    have hin : ∀ g (x y : PiLp 2 (fun _ : ι => H)), ⟪amp (π g) x, amp (π g) y⟫_ℂ = ⟪x, y⟫_ℂ := by
      intro g x y
      simp only [PiLp.inner_apply, hamp, hinH]
    have hback : ∀ g x, amp (π g) (amp (π g⁻¹) x) = x := by
      intro g x
      rw [← hmul, mul_inv_cancel, hone]
    have hP : ∀ g x, S.starProjection (amp (π g) x) = amp (π g) (S.starProjection x) := by
      intro g x
      have h1 : amp (π g) (S.starProjection x) ∈ S := hS g _ (S.starProjection_apply_mem x)
      have h2 : amp (π g) (x - S.starProjection x) ∈ Sᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [← hback g u, hin]
        exact Submodule.inner_right_of_mem_orthogonal (hS _ u hu) (S.sub_starProjection_mem_orthogonal x)
      have h3 : amp (π g) x = amp (π g) (S.starProjection x) + amp (π g) (x - S.starProjection x) := by
        rw [← map_add, add_sub_cancel]
      rw [h3, map_add, Submodule.starProjection_eq_self_iff.2 h1,
        (Submodule.starProjection_apply_eq_zero_iff S).2 h2, add_zero]
    have hcomp : ∀ i j, ∃ c : ℂ, ∀ y : H,
        (S.starProjection (WithLp.toLp 2 (Pi.single j y))).ofLp i = c • y := by
      intro i j
      let Q : H →L[ℂ] H := (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : ι => H) i) ∘L S.starProjection ∘L
        e.symm.toContinuousLinearMap ∘L ContinuousLinearMap.single (R := ℂ) (φ := fun _ : ι => H) j
      have hQ : ∀ y, Q y = (S.starProjection (WithLp.toLp 2 (Pi.single j y))).ofLp i := fun _ => rfl
      obtain ⟨c, hc⟩ := GlobalTheory.hilbert_schur H G π hn hi Q (by
        intro g
        refine ContinuousLinearMap.ext fun y => ?_
        simp only [ContinuousLinearMap.mul_apply, hQ]
        have h4 : WithLp.toLp 2 (Pi.single j (π g y)) = amp (π g) (WithLp.toLp 2 (Pi.single j y)) := by
          refine (WithLp.ext_iff 2).2 (funext fun k => ?_)
          rw [hamp]
          by_cases hk : k = j
          · subst hk; simp
          · simp [hk]
        rw [h4, hP, hamp])
      exact ⟨c, fun y => by rw [← hQ, hc]; simp⟩
    choose c hc using hcomp
    have hPz : ∀ (z : PiLp 2 (fun _ : ι => H)) i, (S.starProjection z).ofLp i = ∑ j, c i j • z.ofLp j := by
      intro z i
      have hz : z = ∑ j, WithLp.toLp 2 (Pi.single j (z.ofLp j)) := by
        refine (WithLp.ext_iff 2).2 (funext fun k => ?_)
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => hc i j _
    have hPT : ∀ z, S.starProjection (amp T z) = amp T (S.starProjection z) := by
      intro z
      refine (WithLp.ext_iff 2).2 (funext fun i => ?_)
      rw [hPz, hamp, hPz, map_sum]
      simp only [hamp, map_smul]
    have hξS : ξ ∈ S := S0.le_topologicalClosure (Submodule.subset_span ⟨1, hone ξ⟩)
    have hTξ : amp T ξ ∈ S := by
      rw [← Submodule.starProjection_eq_self_iff.2 hξS, ← hPT]
      exact S.starProjection_apply_mem _
    let Φ : PiLp 2 (fun _ : ι => H) →L[ℂ] ℂ := ∑ i, (L i) ∘L (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : ι => H) i)
    have hΦ : ∀ z, Φ z = ∑ i, L i (z.ofLp i) := by
      intro z
      simp only [Φ, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp',
        Function.comp_apply]
      rfl
    have hker : S ≤ LinearMap.ker (Φ : PiLp 2 (fun _ : ι => H) →ₗ[ℂ] ℂ) := by
      refine Submodule.topologicalClosure_minimal S0 ?_ Φ.isClosed_ker
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      show Φ (amp (π g) ξ) = 0
      rw [hΦ]
      simpa only [hamp, hξ] using h g
    have h5 : Φ (amp T ξ) = 0 := hker hTξ
    rw [hΦ] at h5
    simpa only [hamp, hξ] using h5
  let Wv : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ Wv := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have : CompleteSpace Wv := FiniteDimensional.complete ℂ Wv
  let B : H →L[ℂ] H := (LinearMap.toContinuousLinearMap (A ∘ₗ Wv.subtype)) ∘L Wv.orthogonalProjectionOnto
  have hB : ∀ i, B (v i) = A (v i) := by
    intro i
    have hv : v i ∈ Wv := Submodule.subset_span ⟨i, rfl⟩
    show A (Wv.subtype (Wv.orthogonalProjectionOnto (v i))) = A (v i)
    rw [show v i = ((⟨v i, hv⟩ : Wv) : H) from rfl, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rfl
  simpa only [hB] using key B
end GlobalTheory.Grid.Sep
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix Filter
open scoped TensorProduct ContDiff InnerProductSpace Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SobGarding
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {P G : Matrix (Fin n) (Fin n) ℂ}
theorem inner_word_gard (hP : IsUnit P) (h : Pᴴ * Formalism.REAL.Jm ε * P = G) (hσ : IsURepOn (UJset ε) σ)
    {φ : Matrix (Fin n) (Fin n) ℂ → ℝ} (hφ : IsTest φ) (l : List (Matrix (Fin n) (Fin n) ℂ))
    (hl : ∀ X ∈ l, X ∈ lieG G) {w : H} (hw : w ∈ smSub G (trRep σ P)) (a : H) :
    ⟪a, word (trRep σ P) l (gard ε σ φ w)⟫_ℂ
      = ∫ g : Formalism.REAL.UJ ε, φ (umat g) • ⟪a, word (trRep σ P) l (σ (umat g) w)⟫_ℂ ∂(Formalism.REAL.muG ε) := by
  have hc := GlobalTheory.T.smooth_vector_word_action_continuous n ε H σ P G hP h hσ l hl w hw
  have key : ∀ y : H, ⟪y, ∫ g : Formalism.REAL.UJ ε, φ (umat g) • word (trRep σ P) l (σ (umat g) w) ∂(Formalism.REAL.muG ε)⟫_ℂ
      = ∫ g : Formalism.REAL.UJ ε, φ (umat g) • ⟪y, word (trRep σ P) l (σ (umat g) w)⟫_ℂ ∂(Formalism.REAL.muG ε) := by
    intro y
    rw [← integral_inner (hφ.integrable hc)]
    congr 1
    funext g
    rw [← Complex.coe_smul, inner_smul_right, Complex.real_smul]
  rw [← key]
  congr 1
  refine ext_inner_smooth hP h hσ fun u hu => ?_
  obtain ⟨u', -, h2⟩ := word_adjoint (gram_unit hP h) (isURepOn_trRep hP h hσ) hl hu
  rw [key, h2 _ (gard_mem hP h hσ hφ w), inner_gard hσ hφ]
  congr 1
  funext g
  rw [h2 _ (sigma_mem hP h hσ hw g.2)]
end GlobalTheory.SobGarding
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix Filter
open scoped TensorProduct ContDiff InnerProductSpace Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SobGarding
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {P G : Matrix (Fin n) (Fin n) ℂ}
theorem word_gard (hP : IsUnit P) (h : Pᴴ * Formalism.REAL.Jm ε * P = G) (hσ : IsURepOn (UJset ε) σ)
    {φ : Matrix (Fin n) (Fin n) ℂ → ℝ} (hφ : IsTest φ) (l : List (Matrix (Fin n) (Fin n) ℂ))
    (hl : ∀ X ∈ l, X ∈ lieG G) :
    ∃ φ', IsTest φ' ∧ ∀ w, word (trRep σ P) l (gard ε σ φ w) = gard ε σ φ' w := by
  induction l with
  | nil => exact ⟨φ, hφ, fun _ => rfl⟩
  | cons X l ih =>
    obtain ⟨φ', h1, h2⟩ := ih fun Y hY => hl Y (by simp [hY])
    obtain ⟨ψ, hψ⟩ := GlobalTheory.T.gardingVector_derivative_eq_gardingVector n ε H σ P G hP h hσ φ' h1
    exact ⟨ψ X, (hψ X).1, fun w => by rw [word_cons, h2, (hψ X).2 (hl X (by simp))]⟩
end GlobalTheory.SobGarding
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix Filter
open scoped TensorProduct ContDiff InnerProductSpace Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SobGarding
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {P G : Matrix (Fin n) (Fin n) ℂ}
theorem sobCont_gard : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (P G : Matrix (Fin n) (Fin n) ℂ), IsUnit P → Pᴴ * Formalism.REAL.Jm ε * P = G → IsURepOn (UJset ε) σ → ∀ ℓ : H →ₗ[ℂ] ℂ, Sobolev₂ (lieG G) (trRep σ P) ℓ → (∀ φ, IsTest φ → ∃ C : ℝ, ∀ w, ‖ℓ (gard ε σ φ w)‖ ≤ C * ‖w‖) ∧ ∀ w ∈ smSub G (trRep σ P), (Continuous fun g : Formalism.REAL.UJ ε => ℓ (σ (umat g) w)) ∧ ∀ φ, IsTest φ → ℓ (gard ε σ φ w) = ∫ g : Formalism.REAL.UJ ε, φ (umat g) • ℓ (σ (umat g) w) ∂(Formalism.REAL.muG ε) := by
  intro n ε H _ _ _ σ P G hP h hσ ℓ hℓ
  obtain ⟨m, ls, a, hls, hrep⟩ := GlobalTheory.T.sobolevContinuousForm_sum_lieWord_inner n ε H σ P G hP h hσ ℓ hℓ
  refine ⟨fun φ hφ => ?_, fun w hw => ?_⟩
  · choose ψ _ hψ using fun i => word_gard hP h hσ hφ (ls i) (hls i)
    refine ⟨∑ i, ‖a i‖ * ∫ g : Formalism.REAL.UJ ε, |ψ i (umat g)| ∂(Formalism.REAL.muG ε), fun w => ?_⟩
    rw [hrep _ (gard_mem hP h hσ hφ w), Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [hψ, mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_gard_le hσ _ w) (norm_nonneg _))
  · have e : ∀ g : Formalism.REAL.UJ ε, ℓ (σ (umat g) w) = ∑ i, ⟪a i, word (trRep σ P) (ls i) (σ (umat g) w)⟫_ℂ :=
      fun g => hrep _ (sigma_mem hP h hσ hw g.2)
    have hc : ∀ i, Continuous fun g : Formalism.REAL.UJ ε => ⟪a i, word (trRep σ P) (ls i) (σ (umat g) w)⟫_ℂ :=
      fun i => continuous_const.inner (GlobalTheory.T.smooth_vector_word_action_continuous n ε H σ P G hP h hσ (ls i) (hls i) w hw)
    simp only [e]
    refine ⟨continuous_finset_sum _ fun i _ => hc i, fun φ hφ => ?_⟩
    rw [hrep _ (gard_mem hP h hσ hφ w)]
    simp only [Finset.smul_sum]
    rw [integral_finset_sum _ fun i _ => hφ.integrable (hc i)]
    exact Finset.sum_congr rfl fun i _ => inner_word_gard hP h hσ hφ (ls i) (hls i) hw (a i)
end GlobalTheory.SobGarding
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Grid.Sep
theorem density_sob {n : ℕ} {ε : Fin n → Bool} {H ι : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {P G : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (hG : Pᴴ * Formalism.REAL.Jm ε * P = G) (hσ : IsURepOn (UJset ε) σ) (hi : IsIrredOn (UJset ε) σ) (ℓ : ι → (H →ₗ[ℂ] ℂ))
    (hℓ : ∀ i, Sobolev₂ (lieG G) (trRep σ P) (ℓ i)) (v : ι → H) (hv : ∀ i, v i ∈ smSub G (trRep σ P))
    (h0 : ∀ g ∈ UJset ε, ∑ i, ℓ i (σ g (v i)) = 0) (A : H →ₗ[ℂ] H) (hA : ∀ i, A (v i) ∈ smSub G (trRep σ P)) :
    ∑ i, ℓ i (A (v i)) = 0 := by
  classical
  have hmem : ∀ g : Formalism.REAL.UJ ε, umat g ∈ UJset ε := fun g => g.2
  have hsg := fun i => GlobalTheory.SobGarding.sobCont_gard n ε H σ P G hP hG hσ (ℓ i) (hℓ i)
  have hmul : ∀ (g g' : Formalism.REAL.UJ ε) (x : H), σ (umat g) (σ (umat g') x) = σ (umat (g * g')) x := by
    intro g g' x
    rw [show umat (g * g') = umat g * umat g' from rfl, hσ.1.2 _ (hmem g) _ (hmem g'),
      ContinuousLinearMap.comp_apply]
  let π : Formalism.REAL.UJ ε →* (H →L[ℂ] H) :=
    { toFun := fun g => σ (umat g)
      map_one' := hσ.1.1
      map_mul' := fun g g' => by
        refine ContinuousLinearMap.ext fun x => ?_
        rw [ContinuousLinearMap.mul_apply]
        exact (hmul g g' x).symm }
  have hπ : ∀ g x, π g x = σ (umat g) x := fun _ _ => rfl
  have hn : ∀ g x, ‖π g x‖ = ‖x‖ := fun g x => hσ.2.1 _ (hmem g) x
  have hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ x ∈ S, π g x ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro S hS hinv
    refine hi S hS fun g hg x hx => ?_
    obtain ⟨k, rfl⟩ := exists_umat hg
    exact hinv k x hx
  have hgard : ∀ φ, IsTest φ → ∑ i, ℓ i (gard ε σ φ (A (v i))) = 0 := by
    intro φ hφ
    have hint : ∀ w : H, MeasureTheory.Integrable (fun g : Formalism.REAL.UJ ε => φ (umat g) • σ (umat g) w)
        (Formalism.REAL.muG ε) := fun w => hφ.integrable (continuous_orbit hσ w)
    let Gl : H →ₗ[ℂ] H :=
      { toFun := gard ε σ φ
        map_add' := fun w w' => by
          simp only [gard, map_add, smul_add]
          exact MeasureTheory.integral_add (hint w) (hint w')
        map_smul' := fun c w => by
          simp only [gard, map_smul, RingHom.id_apply]
          rw [← MeasureTheory.integral_smul]
          congr 1
          funext g
          exact smul_comm _ _ _ }
    choose Cs hCs using fun i => (hsg i).1 φ hφ
    let Lc : ι → (H →L[ℂ] ℂ) := fun i => LinearMap.mkContinuous ((ℓ i).comp Gl) (Cs i) (fun w => hCs i w)
    have hLc : ∀ i w, Lc i w = ℓ i (gard ε σ φ w) := fun _ _ => rfl
    have hrel : ∀ g, ∑ i, Lc i (π g (v i)) = 0 := by
      intro g
      simp only [hLc, hπ]
      have hsm : ∀ i, σ (umat g) (v i) ∈ smSub G (trRep σ P) := fun i => sigma_mem hP hG hσ (hv i) (hmem g)
      rw [Finset.sum_congr rfl fun i _ => ((hsg i).2 _ (hsm i)).2 φ hφ]
      rw [← MeasureTheory.integral_finsetSum _ fun i _ => hφ.integrable ((hsg i).2 _ (hsm i)).1]
      have h1 : ∀ g' : Formalism.REAL.UJ ε,
          ∑ i, φ (umat g') • ℓ i (σ (umat g') (σ (umat g) (v i))) = 0 := by
        intro g'
        rw [← Finset.smul_sum]
        simp only [hmul]
        rw [h0 _ (hmem (g' * g)), smul_zero]
      simp only [h1, MeasureTheory.integral_zero]
    have h2 := density π hn hirr Lc v hrel A
    simpa only [hLc] using h2
  have hcont : ∀ i, Continuous fun g : Formalism.REAL.UJ ε => ℓ i (σ (umat g) (A (v i))) :=
    fun i => ((hsg i).2 _ (hA i)).1
  have hF : Continuous fun g : Formalism.REAL.UJ ε => ∑ i, ℓ i (σ (umat g) (A (v i))) :=
    continuous_finsetSum _ fun i _ => hcont i
  have h1 := eq_zero_of_forall_test hF (fun φ hφ => by
    simp only [Finset.smul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun i _ => hφ.integrable (hcont i)]
    rw [Finset.sum_congr rfl fun i _ => (((hsg i).2 _ (hA i)).2 φ hφ).symm]
    exact hgard φ hφ)
  have h2 : ∀ x : H, σ (umat (1 : Formalism.REAL.UJ ε)) x = x := fun x => by
    rw [show umat (1 : Formalism.REAL.UJ ε) = 1 from rfl, hσ.1.1, ContinuousLinearMap.one_apply]
  simpa only [h2] using h1
end GlobalTheory.Grid.Sep
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Grid.Sep
private theorem sum_smul_T_update_eq_zero_of_sum_eq_zero {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
    {S : D.what₂.Tau → SPar} {M : DSModel V S} {T : MMap M} (heq : ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ (v : M.Vec) (w : M.sm τ),
      (w : M.H τ) = M.rep τ g (v τ) → T (Function.update v τ w) = rTr V (atTau θ V τ g) (T v))
    (hct : ∀ τ (v : M.Vec) (x : GA D V), ∃ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ ∧
      ∀ w : M.sm τ, ℓ w = T (Function.update v τ w) x)
    (τ : D.what₂.Tau) (A : M.sm τ →ₗ[ℂ] M.sm τ) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (v : ι → M.Vec) (h : ∑ i, c i • T (v i) = 0) :
    ∑ i, c i • T (Function.update (v i) τ (A (v i τ))) = 0 := by
  classical
  have : CompleteSpace (M.H τ) := (M.ds τ).1
  have hsm : M.sm τ = smSub (gramAt D V τ) (trRep (M.σ τ) (M.fr τ)) := sm_eq M τ
  have hσ : IsURepOn (UJset (M.ε τ)) (M.σ τ) := (M.ds τ).2.2.1
  have hirr : IsIrredOn (UJset (M.ε τ)) (M.σ τ) := (M.ds τ).2.2.2.1
  funext x
  choose ℓ hℓ hℓT using fun i => hct τ (v i) x
  obtain ⟨A', hA'⟩ := LinearMap.exists_extend ((M.sm τ).subtype ∘ₗ A)
  have hA'' : ∀ w : M.sm τ, A' (w : M.H τ) = (A w : M.H τ) := fun w => LinearMap.congr_fun hA' w
  have hvs : ∀ i, c i • ((v i τ : M.sm τ) : M.H τ) ∈ smSub (gramAt D V τ) (trRep (M.σ τ) (M.fr τ)) := by
    intro i
    rw [← hsm]
    exact (M.sm τ).smul_mem _ (v i τ).2
  have hAs : ∀ i, A' (c i • ((v i τ : M.sm τ) : M.H τ)) ∈ smSub (gramAt D V τ) (trRep (M.σ τ) (M.fr τ)) := by
    intro i
    rw [map_smul, hA'', ← hsm]
    exact (M.sm τ).smul_mem _ (A (v i τ)).2
  have hrel : ∀ g ∈ UJset (M.ε τ), ∑ i, ℓ i (M.σ τ g (c i • ((v i τ : M.sm τ) : M.H τ))) = 0 := by
    intro g hg
    have hg' : (M.fr τ)⁻¹ * g * M.fr τ ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) :=
      conj_mem_UH (M.fr_unit τ) (M.fr_gram τ) hg
    have hrep : ∀ w, M.σ τ g w = M.rep τ ((M.fr τ)⁻¹ * g * M.fr τ) w := fun w => by
      rw [show M.rep τ ((M.fr τ)⁻¹ * g * M.fr τ) = trRep (M.σ τ) (M.fr τ) ((M.fr τ)⁻¹ * g * M.fr τ) from rfl,
        trRep_conj (M.fr_unit τ)]
    have hmemw : ∀ i, M.σ τ g (v i τ) ∈ M.sm τ := fun i => by
      have h2 := sigma_mem (M.fr_unit τ) (M.fr_gram τ) hσ (by rw [← hsm]; exact (v i τ).2) hg
      rwa [← hsm] at h2
    have hT1 : ∀ i, ℓ i (M.σ τ g (v i τ)) = T (v i) (x * atTau θ V τ ((M.fr τ)⁻¹ * g * M.fr τ)) := fun i =>
      (hℓT i ⟨_, hmemw i⟩).trans (congrFun (heq τ _ hg' (v i) ⟨_, hmemw i⟩ (hrep _)) x)
    simp only [map_smul, hT1]
    have h1 := congrFun h (x * atTau θ V τ ((M.fr τ)⁻¹ * g * M.fr τ))
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using h1
  have key := density_sob (M.fr_unit τ) (M.fr_gram τ) hσ hirr ℓ (fun i => hℓ i)
    (fun i => c i • ((v i τ : M.sm τ) : M.H τ)) hvs hrel A' hAs
  have e : ∀ i, c i • T (Function.update (v i) τ (A (v i τ))) x =
      ℓ i (A' (c i • ((v i τ : M.sm τ) : M.H τ))) := by
    intro i
    rw [map_smul, map_smul, hA'', hℓT i]
  rw [Finset.sum_apply, Pi.zero_apply]
  simp only [Pi.smul_apply]
  rw [Finset.sum_congr rfl fun i _ => e i]
  exact key
end GlobalTheory.Grid.Sep
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Grid.Sep
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
  {S : D.what₂.Tau → SPar} {M : DSModel V S} {J : Set (GA D V)} {χ : GA D V → ℂ}
private theorem sum_smul_T_map_eq_zero_of_sum_eq_zero {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
    {S : D.what₂.Tau → SPar} {M : DSModel V S} {T : MMap M} (heq : ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ (v : M.Vec) (w : M.sm τ),
      (w : M.H τ) = M.rep τ g (v τ) → T (Function.update v τ w) = rTr V (atTau θ V τ g) (T v))
    (hct : ∀ τ (v : M.Vec) (x : GA D V), ∃ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ ∧
      ∀ w : M.sm τ, ℓ w = T (Function.update v τ w) x)
    (A : ∀ τ, M.sm τ →ₗ[ℂ] M.sm τ) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (v : ι → M.Vec) (h : ∑ i, c i • T (v i) = 0) : ∑ i, c i • T (fun τ => A τ (v i τ)) = 0 := by
  classical
  have step : ∀ s : Finset D.what₂.Tau,
      ∑ i, c i • T (fun τ => if τ ∈ s then A τ (v i τ) else v i τ) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert a s ha ih =>
      have h1 := sum_smul_T_update_eq_zero_of_sum_eq_zero heq hct a (A a) c (fun i τ => if τ ∈ s then A τ (v i τ) else v i τ) ih
      have hva : ∀ i, (if a ∈ s then A a (v i a) else v i a) = v i a := fun i => by simp [ha]
      have hv : ∀ i, (fun τ => if τ ∈ insert a s then A τ (v i τ) else v i τ) =
          Function.update (fun τ => if τ ∈ s then A τ (v i τ) else v i τ) a (A a (v i a)) := by
        intro i
        funext τ
        by_cases hτ : τ = a
        · subst hτ
          simp [ha]
        · rw [Function.update_of_ne hτ]
          simp [hτ]
      simp only [hva] at h1
      simp only [hv]
      exact h1
  simpa using step Finset.univ
end GlobalTheory.Grid.Sep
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid GlobalTheory.Grid.Sep
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
  {S : D.what₂.Tau → SPar} {M : DSModel V S} {J : Set (GA D V)} {χ : GA D V → ℂ}
theorem solution {T : MMap M} (hT : IsMultMap θ M J χ T) (A : ∀ τ, M.sm τ →ₗ[ℂ] M.sm τ) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (v : ι → M.Vec) (h : ∑ i, c i • T (v i) = 0) : ∑ i, c i • T (fun τ => A τ (v i τ)) = 0 := by
  exact sum_smul_T_map_eq_zero_of_sum_eq_zero hT.equiv hT.cont A c v h
