-- Prove2me | Definitions.hex_15.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestHLTransport
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestHLTransport
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:18:23.975979+00:00
-- url     : https://prove2.me/theorems/15ee304c-39f7-5a66-a00a-f4f58c9e2de4
-- title:
--   Rest HLTransport
-- statement:
--   Definitions and structural lemmas for Rest HLTransport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RestHLTransport.lean

import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
structure RSIso {p n' : ℕ} (R₁ R₂ : RS p n') where
  φW : R₁.W ≃+* R₂.W
  φQ : R₁.Qq ≃+* R₂.Qq
  φO : R₁.O ≃+* R₂.O
  φK : R₁.Kf ≃+* R₂.Kf
  hWQ : ∀ x, φQ (algebraMap R₁.W R₁.Qq x) = algebraMap R₂.W R₂.Qq (φW x)
  hOK : ∀ x, φK (algebraMap R₁.O R₁.Kf x) = algebraMap R₂.O R₂.Kf (φO x)
  hι : ∀ x, φK (R₁.ι x) = R₂.ι (φQ x)
  hσ : ∀ x, φQ (R₁.σ x) = R₂.σ (φQ x)
  hj : ∀ x, φO (R₁.jO x) = R₂.jO (φW x)
  hw : φO R₁.w = R₂.w
def RestRSIso : Prop := ∀ (p n' : ℕ) (R₁ R₂ : RS p n'), Nonempty (RSIso R₁ R₂)
def RestHLTransport : Prop :=
  ∀ (p n' : ℕ) (R₁ R₂ : RS p n') (I : RSIso R₁ R₂) (m : ℕ) (lam0 : Fin n' → Fin (m + 1) → ℤ),
    ∃ (Φ : Submodule R₁.W (Fin (m + 1) → R₁.Qq) ≃ Submodule R₂.W (Fin (m + 1) → R₂.Qq))
      (Ψ : Vsp R₁.Kf lam0 ≃+ Vsp R₂.Kf lam0),
      (∀ (c : R₁.Kf) v, Ψ (c • v) = I.φK c • Ψ v) ∧
      (∀ L, IsLattice R₁.W L ↔ IsLattice R₂.W (Φ L)) ∧
      (∀ (r : ℕ) (e : Edge R₁.W R₁.Qq (m + 1)), IsEdge p n' r e ↔ IsEdge p n' r ⟨Φ e.src, Φ e.tgt⟩) ∧
      (∀ L x, x ∈ HL (O := R₁.O) R₁.ι R₁.σ lam0 L ↔ Ψ x ∈ HL (O := R₂.O) R₂.ι R₂.σ lam0 (Φ L)) ∧
      (∀ (e : Edge R₁.W R₁.Qq (m + 1)) x, x ∈ HLe p R₁.ι R₁.σ R₁.w lam0 e ↔
        Ψ x ∈ HLe p R₂.ι R₂.σ R₂.w lam0 ⟨Φ e.src, Φ e.tgt⟩) ∧
      dimV R₁.Kf lam0 = dimV R₂.Kf lam0
section Formal
variable {O₁ K₁ V₁ O₂ K₂ V₂ : Type*} [CommRing O₁] [Field K₁] [Algebra O₁ K₁] [AddCommGroup V₁] [Module K₁ V₁]
  [Module O₁ V₁] [IsScalarTower O₁ K₁ V₁] [CommRing O₂] [Field K₂] [Algebra O₂ K₂] [AddCommGroup V₂] [Module K₂ V₂]
  [Module O₂ V₂] [IsScalarTower O₂ K₂ V₂] (φO : O₁ ≃+* O₂) (φK : K₁ ≃+* K₂) (Ψ : V₁ ≃+ V₂)
theorem sl_symm (hΨ : ∀ (c : K₁) v, Ψ (c • v) = φK c • Ψ v) (c : K₂) (v : V₂) :
    Ψ.symm (c • v) = φK.symm c • Ψ.symm v := by
  apply Ψ.injective
  rw [hΨ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
def dT (hΨ : ∀ (c : K₁) v, Ψ (c • v) = φK c • Ψ v) (G : Module.Dual K₁ V₁) : Module.Dual K₂ V₂ where
  toFun v := φK (G (Ψ.symm v))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' c x := by
    rw [sl_symm φK Ψ hΨ, map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply, RingHom.id_apply, smul_eq_mul]
end Formal
end Formalism.MainNotions.flipOneThree.Pf
end


