-- Prove2me | Definitions.hex_4f.hex_6f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfIdentification
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfIdentification
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:49:17.975785+00:00
-- url     : https://prove2.me/theorems/4f6f2def-84da-591f-8b97-50e16ec02f0a
-- title:
--   Fibre Count Of Identification
-- statement:
--   Definitions and structural lemmas for Fibre Count Of Identification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfIdentification.lean

import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Mathlib
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
namespace Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Carry
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T' : E}
structure c3eqv_Carry (Λ : Submodule (𝓞 E) S.V) (φ : S.V ≃ₗ[E] S.V) (F₁ F₂ : LFlag S r T') : Prop where
  iso : φ ∈ Formalism.HermitianLatticesTheory.isom S.hT
  lam : ∀ y ∈ Λ, φ y ∈ Λ
  lam' : ∀ y ∈ Λ, φ.symm y ∈ Λ
  X : ∀ x ∈ Xsp F₁, φ x ∈ Xsp F₂
  X' : ∀ x ∈ Xsp F₂, φ.symm x ∈ Xsp F₁
  z : φ F₁.fl.z - F₂.fl.z ∈ Xsp F₂
variable {Λ : Submodule (𝓞 E) S.V} {φ ψ : S.V ≃ₗ[E] S.V} {F₁ F₂ F₃ : LFlag S r T'}
variable {T : E} {F : LFlag S r T}
end Carry
section D7
variable (D : D7)
end D7
section Main
variable (D : D7)
end Main
section Step4
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
def TermFlagLatticesCongruent (C' Cl Cg cb Cu cT CT C0 A : ℝ) : Prop :=
  Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A →
  ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u →
  ∀ Λ : LatV D, IsRowLat D F0 Λ → ∀ F' : FlagU D u', IsTermF D Λ (lf D F0) F' →
    (∀ x' ∈ Lrep Λ F', ∃ l ∈ Lrep Λ (lf D F0), l - x' ∈ NgX Λ (gS D) (lf D F0) F') ∧
    XLam Λ (lf D F0) ≤ Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ ⊔ XLam Λ F'
end Step4
end Formalism.MainNotions.BridgeLemma₂
end


