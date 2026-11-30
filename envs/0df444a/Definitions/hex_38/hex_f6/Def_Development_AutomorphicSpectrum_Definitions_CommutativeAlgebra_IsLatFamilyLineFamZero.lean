-- Prove2me | Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
-- name    : Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:38:35.612404+00:00
-- url     : https://prove2.me/theorems/38f6fa74-7bbd-549a-8d53-8aac4e16b80c
-- title:
--   Is Lat Family Line Fam Zero
-- statement:
--   Definitions and structural lemmas for Is Lat Family Line Fam Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
section General
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
  [AddCommGroup V₂] [Module Ω V₂]
def idGraph (A B' : (∀ k, ι k) → AddSubgroup V) : (∀ k, ι k) → AddSubgroup (V × V) := fun s =>
  (A s).comap (AddMonoidHom.fst V V) ⊓
    (B' s).comap (AddMonoidHom.snd V V - AddMonoidHom.fst V V)
def lineFam (o : Type*) [CommRing o] [Algebra o Ω] (x : (Σ k, ι k) → Ω) (u : Ω) (a : K → ℤ) :
    (∀ k, ι k) → AddSubgroup Ω := fun s =>
  (chartRing o (mseg x) s).toSubring.toAddSubgroup.map (AddMonoidHom.mulRight (u * chartMon x s a))
end General
section Line
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
def pt (t : Ω) : (Σ _ : Unit, Fin 2) → Ω := fun p => ![1, t] p.2
end Line
section Concrete
open Polynomial
noncomputable def genT : FractionRing ℤ[X] := algebraMap ℤ[X] (FractionRing ℤ[X]) X
end Concrete
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel


