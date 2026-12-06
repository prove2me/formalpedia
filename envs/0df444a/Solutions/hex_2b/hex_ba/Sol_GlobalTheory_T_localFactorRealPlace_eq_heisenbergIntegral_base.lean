-- Prove2me | solution 1 for GlobalTheory.T.localFactorRealPlace_eq_heisenbergIntegral_base
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:58:40.752291+00:00
-- url     : https://prove2.me/submissions/0cf1c1e7-6919-4771-850e-336f17b0b9bc

import Mathlib
import Definitions.hex_6a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorRealPlaceEqHeisenbergIntegralBase
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_e2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorRealPlaceEqHeisenbergIntegralBaseStatement
import Theorems.hex_c0.hex_f7.Thm_GlobalTheory_PlaceTensor_base_inf
import Theorems.hex_66.hex_a6.Thm_GlobalTheory_PlaceTensor_base_ne_zero
import Theorems.hex_92.hex_e6.Thm_GlobalTheory_PlaceTensor_base_std
import Theorems.hex_db.hex_65.Thm_GlobalTheory_PlaceTensor_base_theta
import Theorems.hex_b9.hex_ec.Thm_GlobalTheory_PlaceTensor_isLatVac_mono
import Theorems.hex_7b.hex_2b.Thm_GlobalTheory_PlaceTensor_latO_mono
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart
import Theorems.hex_a1.hex_5b.Thm_GlobalTheory_RealLocOp_dH_comm_line
import Theorems.hex_49.hex_37.Thm_GlobalTheory_RealLocOp_exists_coord
import Theorems.hex_8a.hex_b2.Thm_GlobalTheory_RealLocOp_exists_om
import Theorems.hex_51.hex_8d.Thm_GlobalTheory_RealLocOp_exists_superpos
import Theorems.hex_8e.hex_50.Thm_GlobalTheory_RealLocOp_fix_iff
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_RealLocOp_isFockVacAt_iff
import Theorems.hex_2b.hex_d4.Thm_GlobalTheory_RealLocOp_isLocOp_integral
import Theorems.hex_cb.hex_ad.Thm_GlobalTheory_RealLocOp_rhoV_comm
import Theorems.hex_d0.hex_ff.Thm_GlobalTheory_RealLocOp_smul_atPl
import Theorems.hex_83.hex_c0.Thm_GlobalTheory_RealWeil_coe_toB
import Theorems.hex_ea.hex_90.Thm_GlobalTheory_RealWeil_isHeis_rhoB
import Theorems.hex_ff.hex_6c.Thm_GlobalTheory_RealWeil_rhoB_comm
import Theorems.hex_3f.hex_64.Thm_GlobalTheory_RealWeil_sm_of_theta
import Theorems.hex_ad.hex_38.Thm_GlobalTheory_RealWeil_theta_of_sm
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_T_restrictedTensor_vacuum_eq_smul_basePoint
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
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
section Quasi
variable {X Γ : Type} [AddCommGroup X] [TopologicalSpace X] {r : Γ → X} {q : Γ → X → ℂ}
end Quasi
end GlobalTheory.RealWeil
end
end
section
noncomputable section
namespace GlobalTheory.RealLocOp
section Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped TensorProduct ComplexOrder Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem line (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) {X F₀ : BB ψ S T} (hb : IsBase ψ θ S T sS sT ΛS ΛT F₀.1)
    {τ : D.what₂.Tau} (hx : IsLocal ψ θ S T sS sT ΛS ΛT (.inr τ) X.1) (A : BB ψ S T →L[ℂ] BB ψ S T)
    (hA : ∀ C : BB ψ S T →L[ℂ] BB ψ S T,
      (∀ y f, C (rhoV hψ σ S T (atPl τ y) f) = rhoV hψ σ S T (atPl τ y) (C f)) → C (A X) = A (C X))
    (hs : GlobalTheory.RealWeil.Sm (rhoV hψ σ S T) (A X))
    (hann : ∀ y, dH (rhoV hψ σ S T) (atPl τ y) (A X) +
      Complex.I • dH (rhoV hψ σ S T) (atPl τ (cplxO (sS τ) (sT τ) y)) (A X) = 0) : ∃ c : ℂ, A X = c • F₀ := by
  have sm := sm_of_theta h hψ X hx.1
  have h1 : ∀ {u : WO S T}, u.map (infPart D) = 0 → heisO ψ S T u X.1 = X.1 →
      heisO ψ S T u (A X).1 = (A X).1 := fun hu e =>
    (fix_iff hψ _ _).2 (by rw [hA _ fun v => rhoB_comm h hψ hu _, (fix_iff hψ _ _).1 e])
  obtain ⟨U, hU, hl⟩ := hx.1.level
  have h2 := isLatVac_mono (latO_mono (P := fun _ => True) fun _ _ => Sum.inl_ne_inr) hx.2.1
  obtain ⟨a, ha⟩ := GlobalTheory.T.restrictedTensor_vacuum_eq_smul_basePoint D ψ θ S T sS sT ΛS ΛT _ hb (A X).1
    (theta_of_sm h hψ _ hs ⟨U, hU, fun u hu h0 => h1 h0 (hl u hu h0)⟩)
    ⟨fun u hu => h1 (GlobalTheory.SplitScalar.latO_fin (AddSubgroup.nsmul_mem _ hu 2)) (h2.1 u hu),
      fun e he u hu hh => h1 (GlobalTheory.SplitScalar.latO_fin hu) (h2.2 e he u hu hh)⟩
    fun τ' => (isFockVacAt_iff h hψ hs τ' _).2 fun y => by
      by_cases ht : τ' = τ
      · subst ht
        exact hann y
      · have hd : ∀ y, dH (rhoV hψ σ S T) (atPl τ' y) (A X) = A (dH (rhoV hψ σ S T) (atPl τ' y) X) := fun y =>
          dH_comm_line A _ (fun t => hA _ fun v f => by rw [smul_atPl, rhoV_comm h hψ ht]) sm hs
        rw [hd, hd, ← map_smul, ← map_add,
          (isFockVacAt_iff h hψ sm τ' _).1 (hx.2.2 τ' fun e => ht (Sum.inr_injective e)) y, map_zero]
  exact ⟨a, QB_ext fun w => congrFun ha w⟩
end Theta
end GlobalTheory.RealLocOp
end
end
section
noncomputable section
namespace GlobalTheory.RealLocOp
section Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped TensorProduct ComplexOrder Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
set_option maxHeartbeats 800000
theorem isLocOp_coord (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
    (hμ : IsCovolOne (ratL T S) μ 𝓕) {X F₀ : BB ψ S T} (hb : IsBase ψ θ S T sS sT ΛS ΛT F₀.1)
    {τ : D.what₂.Tau} (hx : IsLocal ψ θ S T sS sT ΛS ΛT (.inr τ) X.1) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (E : V →L[ℝ] (Ix S T → ℂ)) (J : V ≃ₗᵢ[ℝ] V)
    (hJ : ∀ x, J (J x) = -x) (hE : ∀ x y, (star (E y) ⬝ᵥ HM S T *ᵥ E x).im = omJ J x y) (h1 : ∀ z, ∃ y, E z = atPl τ y)
    (h2 : ∀ y, ∃ z, E z = atPl τ y ∧ E (J z) = atPl τ (cplxO (sS τ) (sT τ) y)) :
    IsLocOp ψ S T μ 𝓕 F₀.1 (.inr τ) X.1 := by
  obtain ⟨om, hom, e⟩ := exists_om S T
  have hρ : IsHeis (fun x y => om x y) (rhoV hψ σ S T) := by
    simp only [e]
    exact isHeis_rhoB h hψ
  borelize V
  have h0 : F₀ ≠ 0 := fun h0 => base_ne_zero hb (by rw [h0]; rfl)
  obtain ⟨c, hc, hci, hX⟩ := exists_superpos om hom hρ hJ E (fun x y => (e _ _).trans (hE x y))
    (sm_of_theta h hψ X hx.1) h0 fun A hA hs hann => by
      refine line h hψ hb hx A (fun C hC => hA C (fun v f => ?_) X) hs fun y => ?_
      · obtain ⟨y, hy⟩ := h1 v
        exact hy ▸ hC y f
      · obtain ⟨z, e1, e2⟩ := h2 y
        exact e1 ▸ e2 ▸ hann z
  have := isLocOp_integral h hψ hμ volume E h1 hc hci F₀
  rwa [← hX] at this
end Theta
end GlobalTheory.RealLocOp
end
end
section
noncomputable section
namespace GlobalTheory.RealLocOp
section Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped TensorProduct ComplexOrder Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem isLocOp_real : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (f₀ : WO S T → ℂ) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsBase ψ θ S T sS sT ΛS ΛT f₀ → IsCovolOne (ratL T S) μ 𝓕 → ∀ (τ : D.what₂.Tau) (x : WO S T → ℂ), IsLocal ψ θ S T sS sT ΛS ΛT (.inr τ) x → IsLocOp ψ S T μ 𝓕 f₀ (.inr τ) x := by
  intro D ψ θ S T sS sT ΛS ΛT f₀ μ 𝓕 hb hμ τ x hx
  have hψ := base_std hb
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart (base_inf hb)
  have lift : ∀ f, IsThetaFunO ψ S T f → ∃ F : BB ψ S T, (F.1 : WO S T → ℂ) = f :=
    fun f hf => ⟨toB hψ f hf, coe_toB hψ f hf⟩
  obtain ⟨X, rfl⟩ := lift x hx.1
  obtain ⟨F₀, rfl⟩ := lift f₀ (base_theta hb)
  obtain ⟨E, J, hJ, hE, h1, h2⟩ := exists_coord τ (hb.1 τ) (hb.2.1 τ)
  exact isLocOp_coord h hψ hμ hb hx E J hJ hE h1 h2
end Theta
end GlobalTheory.RealLocOp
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (f₀ : WO S T → ℂ) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsBase ψ θ S T sS sT ΛS ΛT f₀ → IsCovolOne (ratL T S) μ 𝓕 → ∀ (τ : D.what₂.Tau) (x : WO S T → ℂ), IsLocal ψ θ S T sS sT ΛS ΛT (.inr τ) x → IsLocOp ψ S T μ 𝓕 f₀ (.inr τ) x := by
  first | exact @GlobalTheory.RealLocOp.isLocOp_real | exact GlobalTheory.RealLocOp.isLocOp_real | (intros; apply GlobalTheory.RealLocOp.isLocOp_real <;> assumption)
