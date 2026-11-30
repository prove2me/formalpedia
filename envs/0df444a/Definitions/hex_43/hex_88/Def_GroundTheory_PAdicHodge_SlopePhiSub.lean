-- Prove2me | Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
-- name    : GroundTheory_PAdicHodge_SlopePhiSub
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:21:53.300908+00:00
-- url     : https://prove2.me/theorems/43881481-b28d-5b98-9583-fdab6f53e1dc
-- title:
--   Slope Phi Sub
-- statement:
--   Definitions and structural lemmas for Slope Phi Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
def IsStable (Φ : M →ₛₗ[φ] M) (N : Submodule R M) : Prop := ∀ x ∈ N, Φ x ∈ N
def restrict (Φ : M →ₛₗ[φ] M) (N : Submodule R M) (h : IsStable Φ N) : N →ₛₗ[φ] N where
  toFun x := ⟨Φ (x : M), h _ x.2⟩
  map_add' x y := Subtype.ext (map_add Φ (x : M) y)
  map_smul' r x := Subtype.ext (Φ.map_smulₛₗ r (x : M))
def quot (Φ : M →ₛₗ[φ] M) (N : Submodule R M) (h : IsStable Φ N) :
    (M ⧸ N) →ₛₗ[φ] (M ⧸ N) :=
  N.mapQ N Φ h
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section Adapted
variable {N N' : Submodule R M} (hc : IsCompl N N') {κ κ' : Type*} [Fintype κ] [Fintype κ']
  [DecidableEq κ] [DecidableEq κ'] (bN : Basis κ R N) (bN' : Basis κ' R N')
def adaptedBasis : Basis (κ ⊕ κ') R M := (bN.prod bN').map (Submodule.prodEquivOfIsCompl N N' hc)
def quotBasis : Basis κ' R (M ⧸ N) := bN'.map (N.quotientEquivOfIsCompl N' hc).symm
end Adapted
section Bezout
variable [IsDomain R] [IsBezout R] [Module.Free R M] [Module.Finite R M]
end Bezout
section FullRank
end FullRank
section Equivariant
variable {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
def IsEquivariant (f : M →ₗ[R] M₂) (Φ : M →ₛₗ[φ] M) (Φ₂ : M₂ →ₛₗ[φ] M₂) : Prop :=
  ∀ x, f (Φ x) = Φ₂ (f x)
variable {f : M →ₗ[R] M₂} {Φ : M →ₛₗ[φ] M} {Φ₂ : M₂ →ₛₗ[φ] M₂}
theorem IsEquivariant.isStable_ker (hf : IsEquivariant f Φ Φ₂) : IsStable Φ (LinearMap.ker f) :=
  fun x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [hf, hx, map_zero]
theorem IsEquivariant.isStable_range (hf : IsEquivariant f Φ Φ₂) :
    IsStable Φ₂ (LinearMap.range f) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨Φ x, hf x⟩
end Equivariant
section Subquot
variable {Φ : M →ₛₗ[φ] M} {N N' : Submodule R M}
abbrev inSub (N N' : Submodule R M) : Submodule R N' := N.comap N'.subtype
theorem isStable_inSub (h : IsStable Φ N) (h' : IsStable Φ N') :
    IsStable (restrict Φ N' h') (inSub N N') := fun _ hx => h _ hx
def subquot (Φ : M →ₛₗ[φ] M) (N N' : Submodule R M) (h : IsStable Φ N) (h' : IsStable Φ N') :
    (N' ⧸ inSub N N') →ₛₗ[φ] (N' ⧸ inSub N N') :=
  quot (restrict Φ N' h') (inSub N N') (isStable_inSub h h')
end Subquot
end PhiModule
end GroundTheory.PAdicHodge


