-- Prove2me | Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:29:46.355962+00:00
-- url     : https://prove2.me/theorems/7c3aac38-0c69-5a23-b3e4-0448d922d73d
-- title:
--   Word Span
-- statement:
--   Definitions and structural lemmas for Word Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/WordSpan.lean

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_7e.hex_29.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_OneLeDiff
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
namespace PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC
def wordSpan {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ} (E : Fin m → Fin m → Module.End ℂ V) (L : ℕ) :
    Submodule ℂ (Module.End ℂ V) :=
  Submodule.span ℂ {T | ∃ w : List (Fin m × Fin m), w.length ≤ L ∧ T = (w.map fun p => E p.1 p.2).prod}
open Classical in

def ap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Submodule ℂ H} (T : Module.End ℂ S) (x : H) : H :=
  if hx : x ∈ S then (T ⟨x, hx⟩ : H) else 0
def phi {n : ℕ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {S : Submodule ℂ H} (E : Fin (n + 1) → Fin (n + 1) → Module.End ℂ S) (e : Fin n ⊕ Unit ≃ Fin (n + 1)) (P : H →L[ℂ] H')
    (η : H) : Fin n → H' :=
  fun c => P (ap (E (e (Sum.inl c)) (zi e)) η)
def AlgId : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (N : ℕ) (E : Fin (N + 2) → Fin (N + 2) → Module.End ℂ V)
    (ι : Fin (N + 1) → Fin (N + 2)) (z : Fin (N + 2)), GlRel E → Function.Injective ι → (∀ a, ι a ≠ z) →
    ∀ (u : ℂ) (v : V), qdet E u v = qdet (fun a b => E (ι a) (ι b)) (u - 1) (Tm E u z z v) -
      ∑ c, Th (fun a b => E (ι a) (ι b)) (u - 1) (fun l => E (ι l) z (E z (ι c) v)) c
def ThMap : Prop :=
  ∀ (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (N : ℕ)
    (E : Fin (N + 1) → Fin (N + 1) → Module.End ℂ V) (E' : Fin (N + 1) → Fin (N + 1) → Module.End ℂ V') (f : V →ₗ[ℂ] V'),
    (∀ a b x, f (E a b x) = E' a b (f x)) → ∀ (u : ℂ) (X : Fin (N + 1) → V) (x : Fin (N + 1)),
      f (Th E u X x) = Th E' u (fun l => f (X l)) x ∧ f (qdet E u (X x)) = qdet E' u (f (X x))
def KeyId : Prop :=
  ∀ (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (N : ℕ)
    (E : Fin (N + 2) → Fin (N + 2) → Module.End ℂ V) (E' : Fin (N + 1) → Fin (N + 1) → Module.End ℂ V')
    (ι : Fin (N + 1) → Fin (N + 2)) (z : Fin (N + 2)) (f : V →ₗ[ℂ] V'), GlRel E → Function.Injective ι → (∀ a, ι a ≠ z) →
    (∀ a b x, f (E (ι a) (ι b) x) = E' a b (f x)) → ∀ (w cG : ℂ), (∀ x, qdet E (w + 1) x = cG • x) → (∀ y, qdet E' w y = 0) →
    ∀ v, cG • f v = -∑ c, Th E' w (fun l => f (E (ι l) z (E z (ι c) v))) c
def Grow : Prop :=
  ∀ (m : ℕ) (ε : Fin m → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)) (S : Submodule ℂ H) (E : Fin m → Fin m → Module.End ℂ S), 1 ≤ m → IsSmMod ε σ S E → IsURepOn (UJset ε) σ →
    ∀ (L : ℕ) (T : Module.End ℂ S), T ∈ wordSpan E L → ∀ v : S, ∃ C : ℝ, ∀ g : UJ ε,
      ‖ap T (σ (um g) v)‖ ≤ C * hs (um g) ^ L
def Zero : Prop :=
  ∀ (n : ℕ) (ε : Fin (n + 1) → Bool) (ε' : Fin n → Bool) (e : Fin n ⊕ Unit ≃ Fin (n + 1)) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)) (S : Submodule ℂ H)
    (E : Fin (n + 1) → Fin (n + 1) → Module.End ℂ S), Fits ε ε' e → 1 ≤ n → IsSmMod ε π S E → IsURepOn (UJset ε) π → Dense (S : Set H) →
    ∀ (ν : Measure (UJ ε')), ν.IsHaarMeasure → ∀ (c : UJ ε' → ℂ) (L : ℕ) (C : ℝ), Continuous c →
    (∀ h, ‖c h‖ ≤ C * hs (um h) ^ (-((n : ℝ) ^ 2 + 1 + L))) →
    (∀ a b : H, ∫ h : UJ ε', c h * ⟪b, π (emb e (um h)) a⟫_ℂ ∂ν = 0) →
    ∀ T ∈ wordSpan E L, ∀ (η : S) (b : H), Integrable (fun h : UJ ε' => c h * ⟪b, ap T (π (emb e (um h)) η)⟫_ℂ) ν ∧
      ∫ h : UJ ε', c h * ⟪b, ap T (π (emb e (um h)) η)⟫_ℂ ∂ν = 0
def PhiEq : Prop :=
  ∀ (n : ℕ) (ε : Fin (n + 1) → Bool) (ε' : Fin n → Bool) (e : Fin n ⊕ Unit ≃ Fin (n + 1)) (H H' : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)) (σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H'))
    (S : Submodule ℂ H) (E : Fin (n + 1) → Fin (n + 1) → Module.End ℂ S) (P : H →L[ℂ] H'), Fits ε ε' e → IsSmMod ε π S E → IsURepOn (UJset ε) π →
    Intertw ε' e π σ P → ∀ η ∈ S, phi E e P η ∈ SmT ε' σ ∧
      ∀ h : UJ ε', phi E e P (π (emb e (um h)) η) = actT σ (um h) (phi E e P η)
def Irr : Prop :=
  ∀ (m : ℕ) (ε : Fin m → Bool) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (σ : Matrix (Fin m) (Fin m) ℂ → (K →L[ℂ] K)), IsURepOn (UJset ε) σ → IsIrredOn (UJset ε) σ →
    ∀ u w : K, u ≠ 0 → w ≠ 0 → ∃ g : UJ ε, ⟪w, σ (um g) u⟫_ℂ ≠ 0
end PositivityTheory.RgHe.SM


