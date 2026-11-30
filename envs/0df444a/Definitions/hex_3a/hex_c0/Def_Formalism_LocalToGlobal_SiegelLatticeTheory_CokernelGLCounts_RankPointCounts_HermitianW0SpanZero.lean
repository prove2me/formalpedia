-- Prove2me | Definitions.hex_3a.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianW0SpanZero
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianW0SpanZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:08:05.024288+00:00
-- url     : https://prove2.me/theorems/3ac019d4-6946-5830-ad83-d521bfe5267d
-- title:
--   Hermitian W0 Span Zero
-- statement:
--   Definitions and structural lemmas for Hermitian W0 Span Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianW0SpanZero.lean

import Mathlib
import Definitions.hex_0f.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MmIntOfGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
namespace Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
section Psi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ}
def psiSharp (t₁ t₂ : Term V M r) (ψ : ↥(H.W0 t₁.f t₁.f') ≃ₗ[E] ↥(H.W0 t₂.f t₂.f'))
    (hψ : ∀ x y, H.h (ψ x) (ψ y) = H.h x y) (N₁ N₂ : Submodule M.L.O V)
    (hN₁ : N₁ ≤ (H.W0 t₁.f t₁.f').restrictScalars M.L.O) (hN₂ : N₂ ≤ (H.W0 t₂.f t₂.f').restrictScalars M.L.O)
    (hN : ∀ x : ↥(H.W0 t₁.f t₁.f'), (x : V) ∈ N₁ ↔ (ψ x : V) ∈ N₂) :
    ↥(ThSharp H t₁ N₁) ≃ₗ[M.L.O] ↥(ThSharp H t₂ N₂) where
  toFun x := ⟨ψ ⟨x.1, x.2.1⟩, (ψ ⟨x.1, x.2.1⟩).2, fun n hn => by
    have hnW : n ∈ H.W0 t₂.f t₂.f' := hN₂ hn
    have e : ψ (ψ.symm ⟨n, hnW⟩) = ⟨n, hnW⟩ := ψ.apply_symm_apply _
    have h1 : ((ψ.symm ⟨n, hnW⟩ : ↥(H.W0 t₁.f t₁.f')) : V) ∈ N₁ := by
      rw [hN, e]; exact hn
    have h2 := x.2.2 _ h1
    have h3 := hψ ⟨x.1, x.2.1⟩ (ψ.symm ⟨n, hnW⟩)
    rw [e] at h3
    rw [h3]
    exact h2⟩
  invFun y := ⟨ψ.symm ⟨y.1, y.2.1⟩, (ψ.symm ⟨y.1, y.2.1⟩).2, fun n hn => by
    have hnW : n ∈ H.W0 t₁.f t₁.f' := hN₁ hn
    have h1 : ((ψ ⟨n, hnW⟩ : ↥(H.W0 t₂.f t₂.f')) : V) ∈ N₂ := (hN ⟨n, hnW⟩).1 hn
    have h2 := y.2.2 _ h1
    have h3 := hψ (ψ.symm ⟨y.1, y.2.1⟩) ⟨n, hnW⟩
    rw [ψ.apply_symm_apply] at h3
    rw [← h3]
    exact h2⟩
  map_add' x y := by
    apply Subtype.ext
    have e : (⟨((x + y : ↥(ThSharp H t₁ N₁)) : V), (x + y).2.1⟩ : ↥(H.W0 t₁.f t₁.f')) =
        ⟨x.1, x.2.1⟩ + ⟨y.1, y.2.1⟩ := Subtype.ext rfl
    change ((ψ ⟨((x + y : ↥(ThSharp H t₁ N₁)) : V), (x + y).2.1⟩ : ↥(H.W0 t₂.f t₂.f')) : V) =
      ((ψ ⟨x.1, x.2.1⟩ : ↥(H.W0 t₂.f t₂.f')) : V) + ((ψ ⟨y.1, y.2.1⟩ : ↥(H.W0 t₂.f t₂.f')) : V)
    rw [e, map_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    have e : (⟨((c • x : ↥(ThSharp H t₁ N₁)) : V), (c • x).2.1⟩ : ↥(H.W0 t₁.f t₁.f')) =
        (c : E) • ⟨x.1, x.2.1⟩ := Subtype.ext rfl
    change ((ψ ⟨((c • x : ↥(ThSharp H t₁ N₁)) : V), (c • x).2.1⟩ : ↥(H.W0 t₂.f t₂.f')) : V) =
      (c : E) • ((ψ ⟨x.1, x.2.1⟩ : ↥(H.W0 t₂.f t₂.f')) : V)
    rw [e, map_smul]
    rfl
  left_inv x := by
    apply Subtype.ext
    show ((ψ.symm ⟨(ψ ⟨x.1, x.2.1⟩ : V), _⟩ : ↥(H.W0 t₁.f t₁.f')) : V) = x.1
    rw [Subtype.coe_eta, ψ.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    show ((ψ ⟨(ψ.symm ⟨y.1, y.2.1⟩ : V), _⟩ : ↥(H.W0 t₂.f t₂.f')) : V) = y.1
    rw [Subtype.coe_eta, ψ.apply_symm_apply]
theorem psiSharp_val (t₁ t₂ : Term V M r) (ψ : ↥(H.W0 t₁.f t₁.f') ≃ₗ[E] ↥(H.W0 t₂.f t₂.f'))
    (hψ : ∀ x y, H.h (ψ x) (ψ y) = H.h x y) (N₁ N₂ : Submodule M.L.O V)
    (hN₁ : N₁ ≤ (H.W0 t₁.f t₁.f').restrictScalars M.L.O) (hN₂ : N₂ ≤ (H.W0 t₂.f t₂.f').restrictScalars M.L.O)
    (hN : ∀ x : ↥(H.W0 t₁.f t₁.f'), (x : V) ∈ N₁ ↔ (ψ x : V) ∈ N₂) (x : ↥(ThSharp H t₁ N₁)) :
    ((psiSharp H t₁ t₂ ψ hψ N₁ N₂ hN₁ hN₂ hN x : ↥(ThSharp H t₂ N₂)) : V) = (ψ ⟨x.1, x.2.1⟩ : V) := rfl
def psiTilde (t₁ t₂ : Term V M r) (ψ : ↥(H.W0 t₁.f t₁.f') ≃ₗ[E] ↥(H.W0 t₂.f t₂.f'))
    (hψ : ∀ x y, H.h (ψ x) (ψ y) = H.h x y) (N₁ N₂ : Submodule M.L.O V)
    (hN₁ : N₁ ≤ (H.W0 t₁.f t₁.f').restrictScalars M.L.O) (hN₂ : N₂ ≤ (H.W0 t₂.f t₂.f').restrictScalars M.L.O)
    (hN : ∀ x : ↥(H.W0 t₁.f t₁.f'), (x : V) ∈ N₁ ↔ (ψ x : V) ∈ N₂) :
    DDW H t₁ N₁ ≃ₗ[M.L.O] DDW H t₂ N₂ :=
  Submodule.Quotient.equiv _ _ (psiSharp H t₁ t₂ ψ hψ N₁ N₂ hN₁ hN₂ hN) (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show ((psiSharp H t₁ t₂ ψ hψ N₁ N₂ hN₁ hN₂ hN x : ↥(ThSharp H t₂ N₂)) : V) ∈ N₂
      rw [psiSharp_val]
      exact (hN _).1 hx
    · intro hy
      refine ⟨(psiSharp H t₁ t₂ ψ hψ N₁ N₂ hN₁ hN₂ hN).symm y, ?_, LinearEquiv.apply_symm_apply _ y⟩
      change ((ψ.symm ⟨y.1, y.2.1⟩ : ↥(H.W0 t₁.f t₁.f')) : V) ∈ N₁
      rw [hN (ψ.symm ⟨y.1, y.2.1⟩), ψ.apply_symm_apply]
      exact hy)
end Psi
end Formalism.L2.SG.LsDatumA


