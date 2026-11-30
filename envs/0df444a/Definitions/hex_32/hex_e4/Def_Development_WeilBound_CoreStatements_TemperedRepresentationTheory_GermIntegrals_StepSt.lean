-- Prove2me | Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:37:10.64596+00:00
-- url     : https://prove2.me/theorems/32e44745-d7e2-5dcd-8d58-c60230d55de6
-- title:
--   Step St
-- statement:
--   Definitions and structural lemmas for Step St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/GermIntegrals/StepSt.lean

import Definitions.hex_fc.hex_35.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_IsGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
namespace PositivityTheory.Tls2.Ming3
def LocSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n r : ℕ) (P : Submodule ℂ (SB (Matrix (Fin n) (Fin r) k))) (Φ : SB (Matrix (Fin n) (Fin r) k)), (∀ x, Φ.1 x ≠ 0 → ∃ U : Set (Matrix (Fin n) (Fin r) k), IsOpen U ∧ x ∈ U ∧ ∀ Ψ : SB (Matrix (Fin n) (Fin r) k), (∀ y, Ψ.1 y ≠ 0 → y ∈ U ∧ Φ.1 y ≠ 0) → Ψ ∈ P) → Φ ∈ P
def BallSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n r : ℕ), (∀ (c : kˣ) (x₀ : Matrix (Fin n) (Fin r) k), IsOpen (ballM c x₀) ∧ IsCompact (ballM c x₀) ∧ (ballM c x₀).indicator (fun _ => (1 : ℂ)) ∈ SB (Matrix (Fin n) (Fin r) k) ∧ (∀ x ∈ ballM c x₀, ballM c x = ballM c x₀) ∧ ∀ h ∈ KO k (Fin n), ∀ g ∈ KO k (Fin r), ∀ x, h.val * x * g.val ∈ ballM c (h.val * x₀ * g.val) ↔ x ∈ ballM c x₀) ∧ (∀ (x₀ : Matrix (Fin n) (Fin r) k) (U : Set (Matrix (Fin n) (Fin r) k)), U ∈ nhds x₀ → ∃ c : kˣ, valuation k (c : k) < 1 ∧ ballM c x₀ ⊆ U) ∧ ∀ Ψ : SB (Matrix (Fin n) (Fin r) k), ∃ c₀ : kˣ, ∀ c : kˣ, valuation k (c : k) ≤ valuation k (c₀ : k) → ∃ S : Finset (Matrix (Fin n) (Fin r) k), (∀ x ∈ S, ∀ y ∈ ballM c x, Ψ.1 y = Ψ.1 x ∧ Ψ.1 x ≠ 0) ∧ Ψ.1 = ∑ x ∈ S, Ψ.1 x • (ballM c x).indicator (fun _ => (1 : ℂ))
def NfSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n r j : ℕ) (x : Matrix (Fin n) (Fin r) k), x.rank = j → (∃ (h : GL (Fin n) k) (g : GL (Fin r) k), x = h.val * idem k r n j * g.val) ∧ ∀ c : kˣ, valuation k (c : k) < 1 → x ∈ ballM c (idem k r n j) → ∃ h ∈ KO k (Fin n), ∃ g ∈ KO k (Fin r), x = h.val * idem k r n j * g.val
def RkSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n r j : ℕ), j ≤ n → j ≤ r → ∀ c : kˣ, valuation k (c : k) < 1 → ∀ x ∈ ballM c (idem k r n j), j ≤ x.rank
def CoreSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n r : ℕ) (μ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) V) (π : Representation ℂ (GL (Fin n) k) W) (B : SB (Matrix (Fin n) (Fin r) k) →ₗ[ℂ] W →ₗ[ℂ] V) (j : ℕ), j < r → 2 * j < n → IsUnitaryChar μ → IsUnitarisable σ → Equi μ σ π B → VanRk B (j + 1) → ∀ c : kˣ, valuation k (c : k) < 1 → ∀ Φ : SB (Matrix (Fin n) (Fin r) k), Φ.1 = (ballM c (idem k r n j)).indicator (fun _ => (1 : ℂ)) → B Φ = 0
def StepSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n r : ℕ) (μ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) V) (π : Representation ℂ (GL (Fin n) k) W) (B : SB (Matrix (Fin n) (Fin r) k) →ₗ[ℂ] W →ₗ[ℂ] V) (j : ℕ), j < r → 2 * j < n → IsUnitaryChar μ → IsUnitarisable σ → Equi μ σ π B → VanRk B (j + 1) → VanRk B j
def GermSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → ∀ (r t : ℕ) (μ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) V) (π : Representation ℂ (GL (Fin (r + t)) k) W) (B : SB (Matrix (Fin (r + t)) (Fin r) k) →ₗ[ℂ] W →ₗ[ℂ] V), IsSmoothChar μ → IsSmooth π → Equi μ σ π B → ∀ w, ∃ v, IsGerm ν B (GlobalTheory.GodementJacquet.eMat k r t) w v
def UniqSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → ∀ (n r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (B : SB (Matrix (Fin n) (Fin r) k) →ₗ[ℂ] W →ₗ[ℂ] V) (x₀ : Matrix (Fin n) (Fin r) k), (∀ w, ∃ v, IsGerm ν B x₀ w v) → ∃ ev : W →ₗ[ℂ] V, ∀ w v, IsGerm ν B x₀ w v ↔ v = ev w
def CovSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → ∀ (n r : ℕ) (h : GL (Fin n) k) (g : GL (Fin r) k) (Φ : Matrix (Fin n) (Fin r) k → ℂ), ∫ x, Φ (h.val * x * g.val) ∂volM ν (Fin n) (Fin r) = ((nabs k (Matrix.GeneralLinearGroup.det h) ^ (-(r : ℝ)) * nabs k (Matrix.GeneralLinearGroup.det g) ^ (-(n : ℝ)) : ℝ) : ℂ) * ∫ x, Φ x ∂volM ν (Fin n) (Fin r)
def LawSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → ∀ (r t : ℕ) (μ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) V) (π : Representation ℂ (GL (Fin (r + t)) k) W) (B : SB (Matrix (Fin (r + t)) (Fin r) k) →ₗ[ℂ] W →ₗ[ℂ] V), Equi μ σ π B → ∀ ev : W →ₗ[ℂ] V, (∀ w v, IsGerm ν B (GlobalTheory.GodementJacquet.eMat k r t) w v ↔ v = ev w) → ParLaw μ σ π ev
def NzSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → ∀ (r t : ℕ) (μ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) V) (π : Representation ℂ (GL (Fin (r + t)) k) W) (B : SB (Matrix (Fin (r + t)) (Fin r) k) →ₗ[ℂ] W →ₗ[ℂ] V), Equi μ σ π B → (∀ w, IsGerm ν B (GlobalTheory.GodementJacquet.eMat k r t) w 0) → VanRk B r
def FrobSt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (μ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) V) (π : Representation ℂ (GL (Fin (r + t)) k) W) (ev : W →ₗ[ℂ] V), IsSmooth π → ev ≠ 0 → ParLaw μ σ π ev → ∃ f : π.IntertwiningMap (prod₂ σ (detRep (Fin t) μ)), f.toLinearMap ≠ 0
end PositivityTheory.Tls2.Ming3


