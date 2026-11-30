-- Prove2me | Definitions.hex_14.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ExistsDenLattice
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ExistsDenLattice
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:41:58.589343+00:00
-- url     : https://prove2.me/theorems/143e81e8-92d0-5401-baa7-bc2a3685d9b0
-- title:
--   Exists Den Lattice
-- statement:
--   Definitions and structural lemmas for Exists Den Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/ExistsDenLattice.lean

import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Formalism.MainNotions.S
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "Af" => FiniteAdeleRing (𝓞 F) F
abbrev inclV (w : Fin n → E) : Fin n → E ⊗[F] Af := fun i => Formalism.UG.inclE (F := F) Af (w i)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end PI.IwaMeasEx.Wau
end
noncomputable section
namespace PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Formalism.MainNotions.S
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "Af" => FiniteAdeleRing (𝓞 F) F
def ohatL (L : Submodule (𝓞 E) (Fin n → E)) : AddSubgroup (Fin n → E ⊗[F] Af) :=
  AddSubgroup.closure {y | ∃ c ∈ Ohat F, ∃ l ∈ L, y = ((1 : E) ⊗ₜ[F] c) • fun i => Formalism.UG.inclE (F := F) Af (l i)}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end PI.IwaMeasEx.Wau
end
noncomputable section
namespace PI.IwaMeasEx.Wau
open IsDedekindDomain NumberField Formalism.MainNotions.S Topology
open scoped TensorProduct Matrix
section General
variable {F E : Type} [Field F] [Field E] [Algebra F E] {B : Type} [CommRing B] [Algebra F B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
end General
namespace Cpt
variable (I : AutInst)
abbrev ιb : Type := Fin (Module.finrank I.F I.E)
abbrev bs : Module.Basis (ιb I) I.F I.E := Module.finBasis I.F I.E
abbrev Co : Type := Fin I.n → Fin I.n → ιb I → Af I.F
def matOf (P : Co I) : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F) := fun i j => emb (bs I) (P i j)
end Cpt
end PI.IwaMeasEx.Wau
end


