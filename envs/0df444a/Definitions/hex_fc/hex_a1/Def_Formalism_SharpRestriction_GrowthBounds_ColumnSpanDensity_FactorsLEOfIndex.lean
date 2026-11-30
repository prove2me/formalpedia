-- Prove2me | Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:36:58.248163+00:00
-- url     : https://prove2.me/theorems/fca179eb-cfc8-52af-b08d-2a24969c1701
-- title:
--   Factors LEOf Index
-- statement:
--   Definitions and structural lemmas for Factors LEOf Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfIndex.lean

import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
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
def othW {n' m : ℕ} (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ) : Fin n' → Fin (m + 1) → ℤ :=
  fun s => if s ∈ TT then 0 else lam0 s
def Pr {O Kf V₁ V₂ V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V₁] [Module Kf V₁] [Module O V₁]
    [AddCommGroup V₂] [Module Kf V₂] [Module O V₂] [AddCommGroup V] [Module Kf V] [Module O V]
    (μ : V₁ →ₗ[Kf] V₂ →ₗ[Kf] V) (M : Submodule O V₁) (N : Submodule O V₂) : Submodule O V :=
  Submodule.span O {x | ∃ F ∈ M, ∃ r ∈ N, x = μ F r}
def RestTensor : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (m : ℕ) (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ), IsDominant lam0 →
    ∃ (μ : Vsp R.Kf (topW TT lam0) →ₗ[R.Kf] Vsp R.Kf (othW TT lam0) →ₗ[R.Kf] Vsp R.Kf lam0)
      (ν : Module.Dual R.Kf (Vsp R.Kf (topW TT lam0)) →ₗ[R.Kf] Module.Dual R.Kf (Vsp R.Kf (othW TT lam0)) →ₗ[R.Kf]
        Module.Dual R.Kf (Vsp R.Kf lam0)),
      (∀ G ρ F r, ν G ρ (μ F r) = G F * ρ r) ∧
      (∀ L : Submodule R.W (Fin (m + 1) → R.Qq), IsLattice R.W L →
        HL (O := R.O) R.ι R.σ lam0 L =
          Pr μ (HL (O := R.O) R.ι R.σ (topW TT lam0) L) (HL (O := R.O) R.ι R.σ (othW TT lam0) L)) ∧
      (∀ e : Edge R.W R.Qq (m + 1), IsEdge p n' 1 e →
        HLe p R.ι R.σ R.w lam0 e =
          Pr μ (HLe p R.ι R.σ R.w (topW TT lam0) e) (HLe p R.ι R.σ R.w (othW TT lam0) e)) ∧
      dimV R.Kf lam0 = dimV R.Kf (topW TT lam0) * dimV R.Kf (othW TT lam0)
def RestOrdBound : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (m : ℕ) (lamO : Fin n' → Fin (m + 1) → ℤ) (c : ℕ), IsDominant lamO →
    (∀ s i, |lamO s i| ≤ c) → ∀ e : Edge R.W R.Qq (m + 1), IsEdge p n' 1 e →
      Re p R.ι R.σ R.w 1 lamO e ≤
        scale (algebraMap R.O R.Kf R.w ^ (-((2 * n' * c : ℕ) : ℤ))) (HL R.ι R.σ lamO e.src) ∧
      Re' p R.ι R.σ R.w 1 lamO e ≤
        scale (algebraMap R.O R.Kf R.w ^ (-((2 * n' * c : ℕ) : ℤ)))
          (Formalism.GradedWeylDivisibility.dualLat R.O R.Kf (HL (O := R.O) R.ι R.σ lamO e.tgt))
section Formal
variable {O Kf V₁ V₂ V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V₁] [Module Kf V₁] [Module O V₁]
  [IsScalarTower O Kf V₁] [AddCommGroup V₂] [Module Kf V₂] [Module O V₂] [IsScalarTower O Kf V₂] [AddCommGroup V]
  [Module Kf V] [Module O V] [IsScalarTower O Kf V]
end Formal
end Formalism.MainNotions.flipOneThree.Pf
end


