-- Prove2me | Definitions.hex_3c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKTypeDatum
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKTypeDatum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:42:34.046929+00:00
-- url     : https://prove2.me/theorems/3c261cd8-c15b-58eb-abc9-b5ce37a25116
-- title:
--   Is KType Datum
-- statement:
--   Definitions and structural lemmas for Is KType Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsKTypeDatum.lean

import Mathlib
import Definitions.hex_97.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableOfCharOne
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_8e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportCharFn
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.KTypeTest
namespace GlobalTheory.KTypeDatum
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def InComp (π₀ y : IrrGL k) : Prop :=
  ∃ s : Multiset (IrrGL k), HasSupport y.rep s ∧ ∀ x ∈ s, IrrGL.Inert π₀ x
def IsSegFamily {r : ℕ} (y : Fin r → IrrGL k) : Prop :=
  (∀ j, (y j).IsEssSqInt) ∨ (∀ j, ∃ Δ : Segment k, IsLSeg Δ (y j).rep)
def IsJMap {N : ℕ} (J : Subgroup (KO k (Fin N))) {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
    [Module ℂ V] (τ : Representation ℂ J U) (ρ : Representation ℂ (GL (Fin N) k) V) (f : U →ₗ[ℂ] V) : Prop :=
  ∀ j : J, f ∘ₗ τ j = ρ ((j : KO k (Fin N)) : GL (Fin N) k) ∘ₗ f
def IsKTypeDatum (π₀ : IrrGL k) (t : ℕ) {N : ℕ} (J : Subgroup (KO k (Fin N))) {U : Type} [AddCommGroup U]
    [Module ℂ U] (τ : Representation ℂ J U) (S : Submodule ℂ (indSpace J τ))
    (hS : ∀ (κ : KO k (Fin N)), ∀ f ∈ S, ind J τ κ f ∈ S) : Prop :=
  (∃ K' : Subgroup (GL (Fin N) k), IsOpen (K' : Set (GL (Fin N) k)) ∧ K' ≤ KO k (Fin N) ∧
      (K'.subgroupOf (KO k (Fin N))).Normal ∧ (∀ κ : KO k (Fin N), (κ : GL (Fin N) k) ∈ K' → κ ∈ J) ∧
      ∀ j : J, ((j : KO k (Fin N)) : GL (Fin N) k) ∈ K' → τ j = 1) ∧
    FiniteDimensional ℂ S ∧
    (∀ (r : ℕ) (y : Fin r → IrrGL k) (hd : ∑ j, (y j).1 = N), IsSegFamily y → (∃ j, ¬ InComp π₀ (y j)) →
      ∀ f, IsJMap J τ (prodIrr y hd) f → f = 0) ∧
    (∀ (r : ℕ) (y : Fin r → IrrGL k) (hd : ∑ j, (y j).1 = N), IsSegFamily y → (∀ j, InComp π₀ (y j)) →
      (∃ j, ¬ IrrGL.Inert π₀ (y j)) → ∀ f, IsKMap (KO k (Fin N)) (sub (ind J τ) S hS) (prodIrr y hd) f → f = 0) ∧
    ∃ (hN : ∑ _i : Fin t, π₀.1 = N) (f : S →ₗ[ℂ] _), f ≠ 0 ∧
      IsKMap (KO k (Fin N)) (sub (ind J τ) S hS) (prodIrr (fun _ : Fin t => π₀) hN) f
end GlobalTheory.KTypeDatum


