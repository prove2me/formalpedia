-- Prove2me | Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:08.230461+00:00
-- url     : https://prove2.me/theorems/03444331-eb20-549b-9ad8-9c0a370e1ef1
-- title:
--   Host Pins
-- statement:
--   Definitions and structural lemmas for Host Pins, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/HostPins.lean

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.HD
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld NumberField IsDedekindDomain
def LevEx (D : D7) : Prop :=
  ∀ p, p ∈ D.host.levelPrimes ↔
    (∃ i, p = D.host.g i) ∨ p = D.host.pde ∨ p = D.host.pde' ∨ (∃ u, p = (D.mem u).A.T) ∨ p = q0Av D
def ExFld (B : Pre) (f : Fr B) (δ : FieldDat B) (F : IntermediateField ℚ ℂ) : Prop := F = listField δ f
def EvLgEx (p : Ctx → ∀ B : Base, Fr B.toPre → FieldDat B.toPre → TwDat B → Prop) : Prop := EvLgOn ExFld p
def qb (ι : Qb →+* ℂ) (M : IntermediateField ℚ ℂ) : Fld := M.comap ι.toRatAlgHom
abbrev KC (d : ℕ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {GlobalTheory.Published.sqrtNegNat d}
structure HostPins (D : D7) (nch : NChoice D) : Prop where
  Tu_g : ∀ u i, (D.mem u).A.T ≠ D.host.g i
  fin : {w | D.what₂.muAt w ≠ D.what₂.mu0}.Finite
  Qw_Tu : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → ∀ v ∈ nch.Q w, ∀ u, ¬ OverP D.host (D.mem u).A.T v
  gal : IsGalois ℚ D.what₂.LL
  hilb : ∃ M : IntermediateField ℚ ℂ, IsRayFieldIn D.host.φ₀ ⊤ M ∧
    ∀ z ∈ M, IsIntegral ℤ z → ∃ y : D.what₂.O, D.what₂.embLL (D.what₂.OtoLL y) = z
structure TupPins {D : D7} {C : CharFrame D} {nch : NChoice D} (Tp : TupTied D C nch) : Prop where
  ram : ∀ μ v, ¬ (Tp.xi μ).UnrAt v → IsSplitPl D.host v ∧ (Ideal.absNorm v.asIdeal).Prime ∧
    ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 D.host.E) ∉ v.asIdeal ^ 2 ∧ ∀ k, ¬ OverP D.host (D.host.g k) v
  atl : ∀ w v, OverP D.host (D.what₂.places.resChar w) v → (Tp.xi (D.what₂.muAt w)).UnrAt v
example (B : Base) (f : Fr B.toPre) (δ : FieldDat B.toPre) : ExFld B.toPre f δ B.KsC ↔ B.KsExact δ f := Iff.rfl
end GlobalTheory.Mem.HD
end


