-- Prove2me | Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:41:15.61637+00:00
-- url     : https://prove2.me/theorems/c6bfba45-495e-584a-9691-e1c1325dc46d
-- title:
--   Dens GFC
-- statement:
--   Definitions and structural lemmas for Dens GFC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGFC.lean

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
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
namespace PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
namespace FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
end FC
namespace FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
structure RedData (ϖ : 𝒪[F]) (k : Type) [Field k] (r : M.L.O →+* k) (n : ℕ) (b : Fin n → V)
    (Λ : Submodule M.L.O V) : Prop where
  ker : ∀ x : M.L.O, r x = 0 ↔ ∃ z ∈ M.L.O, (x : E) = algebraMap F E ϖ * z
  surj : Function.Surjective r
  bΛ : ∀ j, b j ∈ Λ
  bind : LinearIndependent E b
  crd : ∀ x ∈ Λ, ∃ c : Fin n → E, (∀ j, c j ∈ M.L.O) ∧ x = ∑ j, c j • b j
variable {ϖ : 𝒪[F]} {k : Type} [Field k] {r : M.L.O →+* k} {n : ℕ} {b : Fin n → V}
  {Λ : Submodule M.L.O V}
def cO (hR : RedData ϖ k r n b Λ) (x : V) : Fin n → E :=
  if hx : x ∈ Λ then Classical.choose (hR.crd x hx) else 0
theorem cO_mem (hR : RedData ϖ k r n b Λ) (x : V) (j : Fin n) : cO hR x j ∈ M.L.O := by
  unfold cO
  split_ifs with hx
  · exact (Classical.choose_spec (hR.crd x hx)).1 j
  · exact M.L.O.zero_mem
def red (hR : RedData ϖ k r n b Λ) (x : V) : Fin n → k := fun j => r ⟨cO hR x j, cO_mem hR x j⟩
end FC
namespace FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
variable {ϖ : 𝒪[F]} {k : Type} [Field k] {r : M.L.O →+* k} {n : ℕ} {b : Fin n → V}
  {Λ : Submodule M.L.O V}
end FC
namespace FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
variable {ϖ : 𝒪[F]} {k : Type} [Field k] {r : M.L.O →+* k} {n : ℕ} {b : Fin n → V}
  {Λ : Submodule M.L.O V}
end FC
end PI.UnitaryGroupMassFormula.CntFormula


