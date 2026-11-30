-- Prove2me | Definitions.hex_97.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemOfMemHeckeLevel
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemOfMemHeckeLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:12:16.171531+00:00
-- url     : https://prove2.me/theorems/97f1bf14-4a34-5614-b176-9146dd1048a9
-- title:
--   Conj Mem Of Mem Hecke Level
-- statement:
--   Definitions and structural lemmas for Conj Mem Of Mem Hecke Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjMemOfMemHeckeLevel.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.HeckeCorr
variable {Gf : Type*} [Group Gf]
def cosetTr (U' U : Subgroup Gf) (g : Gf) (h : ∀ u ∈ U', g⁻¹ * u * g ∈ U) : Gf ⧸ U' → Gf ⧸ U :=
  Quotient.map' (· * g) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have := h _ hab
    convert this using 1
    group
noncomputable def cosetTrace {U' U : Subgroup Gf} (h : U' ≤ U) {M : Type*} [AddCommMonoid M] (φ : Gf ⧸ U' → M)
    (c : Gf ⧸ U) : M :=
  ∑ᶠ y ∈ Subgroup.quotientMapOfLE h ⁻¹' {c}, φ y
def heckeLevel (U : Subgroup Gf) (g : Gf) : Subgroup Gf := U ⊓ U.map (MulAut.conj g).toMonoidHom
theorem heckeLevel_le (U : Subgroup Gf) (g : Gf) : heckeLevel U g ≤ U := inf_le_left
theorem conj_mem_of_mem_heckeLevel {U : Subgroup Gf} {g u : Gf} (hu : u ∈ heckeLevel U g) : g⁻¹ * u * g ∈ U := by
  obtain ⟨-, v, hv, rfl⟩ := hu
  simpa [MulAut.conj_apply, mul_assoc] using hv
noncomputable def heckeCorr (U : Subgroup Gf) (g : Gf) {M : Type*} [AddCommMonoid M] (φ : Gf ⧸ U → M) :
    Gf ⧸ U → M :=
  cosetTrace (heckeLevel_le U g)
    (φ ∘ cosetTr (heckeLevel U g) U g fun _ hu => conj_mem_of_mem_heckeLevel hu)
def dcoset (U : Subgroup Gf) (g : Gf) : Set Gf := {y | ∃ u ∈ U, ∃ u' ∈ U, y = u * g * u'}
end GlobalTheory.HeckeCorr


