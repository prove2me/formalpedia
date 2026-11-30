-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lqa_defect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:51:24.138866+00:00
-- url     : https://prove2.me/submissions/9277b540-2773-4fb7-a84e-4d3d4aa26e2b

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_da.hex_3b.Thm_Formalism_MainNotions_LiftingTheory_liftb_ns
import Theorems.hex_24.hex_0e.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_Z1D
import Theorems.hex_32.hex_c4.Thm_Formalism_MainNotions_LiftingTheory_liftb_map_smul
import Theorems.hex_18.hex_a7.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_fix
import Theorems.hex_4d.hex_5c.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_N
import Theorems.hex_e5.hex_2d.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_avg___d1ce35831051
import Theorems.hex_30.hex_ba.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_avg___0fd02b2b6111
import Theorems.hex_84.hex_89.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_map
import Theorems.hex_ed.hex_34.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_smul
import Theorems.hex_2f.hex_54.Thm_Formalism_MainNotions_LiftingTheory_lifta_interN
import Theorems.hex_9d.hex_40.Thm_Formalism_MainNotions_LiftingTheory_lifta_inv_of_q
import Theorems.hex_05.hex_97.Thm_Formalism_MainNotions_LiftingTheory_lifta_X_eq
import Theorems.hex_0f.hex_18.Thm_Formalism_MainNotions_LiftingTheory_lifta_Qq
import Theorems.hex_25.hex_92.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta____X_7066e1baacf0
import Theorems.hex_f2.hex_8d.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_avg__N_7c1290df0878
import Theorems.hex_3a.hex_59.Thm_P2M_Formalism_MainNotions_LiftingTheory_invariant_smul_mem_invariants__b63d35cf2682


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA lifta_towZ
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (R : lifta_Ring W) (hs : W.s = 1)
    {T₀ T₁ T₂ : LocLat G Qp LL O}
    (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L) (hc₁ : IsCrys PD T₁.ρ) (hc₂ : IsCrys PD T₂.ρ) (M : ℕ)
    (hπι : ∀ x, W.map π (W.map ι x) = 0)
    (hses : IsSESLat (Qp := Qp) ι π) (hd : Formalism.MainNotions.DeltaInvariantLattices.p2d W ι π M)
    (d : O) (hd1 : d * (W.DelF.card : O) = 1) (h9 : P9π₀ W)
    (hm0 : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T₀ W.π₀)
    (y₁ m₁ : W.DD T₁) (hyQ : qp W ^ M • y₁ ∈ W.NΔ T₁) (hm₁ : m₁ ∈ W.NΔ T₁)
    (hw0 : ∃ w, W.map ι w = (W.γ T₁ y₁ - y₁) - (W.φD T₁ (W.π₀ • m₁) - W.π₀ • m₁)) :
    ∃ (k : ℕ) (Y₀ x' : W.DD T₀), qp W ^ M • Y₀ ∈ W.NΔ T₀ ∧ x' ∈ W.NΔ T₀ ∧
      W.map ι ((W.γ T₀ Y₀ - Y₀) - (W.φD T₀ (W.π₀ • x') - W.π₀ • x')) =
        (PD.p ^ k : ℕ) • ((W.γ T₁ y₁ - y₁) - (W.φD T₁ (W.π₀ • m₁) - W.π₀ • m₁)) := by
  obtain ⟨w0, hw0⟩ := hw0
  have hy₁Δ : ∀ δ ∈ W.DelF, W.γD T₁ δ y₁ = y₁ := lifta_inv_of_q W R T₁ M y₁ hyQ.2
  have hz₁Δ : ∀ δ ∈ W.DelF, W.γD T₁ δ (W.π₀ • m₁) = W.π₀ • m₁ :=
    (invariant_smul_mem_invariants' W T₁ W.π₀ R.πΔ m₁ hm₁).2
  obtain ⟨m₁X, hm₁X, hm₁Xe⟩ := lifta_π₀_X W R hs T₁ m₁ hm₁.1
  obtain ⟨w, hw, _, k, y₀, hy₀, z₀, hz₀, hk⟩ := hd hses (W.map π y₁) (W.map π (W.π₀ • m₁))
    (by
      change W.Q ^ M • W.map π y₁ ∈ W.N T₂
      rw [← liftb_map_smul]
      exact W.map_N π hc₁ hc₂ _ ((lifta_Qq W R hs T₁ M y₁).2 hyQ.1))
    ⟨W.map π m₁X, W.map_N π hc₁ hc₂ _ hm₁X, by
      change W.X • W.map π m₁X = _
      rw [← liftb_map_smul, hm₁Xe]⟩
    (by
      refine (liftb_mem_Z1D W T₂ _ _).2 ?_
      have hγ : W.γ T₂ (W.map π y₁) = W.map π (W.γ T₁ y₁) := (W.map_γ π W.gam y₁).symm
      have hφ : W.φD T₂ (W.map π (W.π₀ • m₁)) = W.map π (W.φD T₁ (W.π₀ • m₁)) :=
        (W.map_φ π _).symm
      rw [hγ, hφ, ← map_sub, ← map_sub, ← map_sub, ← hw0, hπι])
    y₁ (W.π₀ • m₁)
    (by
      change W.Q ^ M • y₁ ∈ W.N T₁
      exact (lifta_Qq W R hs T₁ M y₁).2 hyQ.1)
    ⟨m₁X, hm₁X, hm₁Xe⟩ rfl rfl
  have hy₀' : qp W ^ M • y₀ ∈ W.N T₀ := (lifta_Qq W R hs T₀ M y₀).1 hy₀
  obtain ⟨z₀', hz₀', hz₀e⟩ := hz₀
  have hz₀e' : z₀ = (letπ : LetA O n) • z₀' := by rw [← lifta_X_eq W hs]; exact hz₀e.symm
  have hk' : (PD.p ^ k : ℕ) • w = (W.γ T₀ y₀ - y₀) - (W.φD T₀ z₀ - z₀) := by
    rw [← hk, liftb_ns]
  set Y₀ := lifta_avg W T₀ d y₀ with hY₀
  set Z₀ := lifta_avg W T₀ d z₀ with hZ₀
  have hQY₀ : qp W ^ M • Y₀ ∈ W.NΔ T₀ := by
    rw [hY₀, ← lifta_avg_smul W T₀ d _ (W.AΔ.pow_mem (lifta_qΔ W R.πΔ) M)]
    exact lifta_avg_N W T₀ d _ hy₀'
  have hZ₀N : Z₀ ∈ W.NΔ T₀ :=
    lifta_avg_N W T₀ d _ (by rw [hz₀e']; exact (W.N T₀).smul_mem _ hz₀')
  obtain ⟨x', hx', hx'e⟩ := lifta_interN W T₀ h9 hm0 Z₀ hZ₀N
    (lifta_avg_πN W T₀ d z₀ ⟨z₀', hz₀', hz₀e'⟩)
  have havg : (PD.p ^ k : ℕ) • lifta_avg W T₀ d w = (W.γ T₀ Y₀ - Y₀) - (W.φD T₀ Z₀ - Z₀) := by
    rw [← map_nsmul, hk', map_sub, map_sub, map_sub, lifta_avg_φ]
    have : lifta_avg W T₀ d (W.γ T₀ y₀) = W.γ T₀ (lifta_avg W T₀ d y₀) := lifta_avg_γ W T₀ d W.gam y₀
    rw [this]
  have hιavg : W.map ι (lifta_avg W T₀ d w) =
      (W.γ T₁ y₁ - y₁) - (W.φD T₁ (W.π₀ • m₁) - W.π₀ • m₁) := by
    rw [lifta_avg_map, hw, map_sub, map_sub, map_sub, lifta_avg_φ]
    have h1 : lifta_avg W T₁ d (W.γ T₁ y₁) = W.γ T₁ (lifta_avg W T₁ d y₁) :=
      lifta_avg_γ W T₁ d W.gam y₁
    rw [h1, lifta_avg_fix W T₁ d hd1 y₁ hy₁Δ, lifta_avg_fix W T₁ d hd1 _ hz₁Δ]
  refine ⟨k, Y₀, x', hQY₀, hx', ?_⟩
  rw [← hx'e, ← havg, map_nsmul, hιavg]
end Formalism.MainNotions.LiftingTheory
