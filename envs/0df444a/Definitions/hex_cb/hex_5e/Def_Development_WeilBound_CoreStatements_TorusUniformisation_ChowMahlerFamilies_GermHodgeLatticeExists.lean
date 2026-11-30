-- Prove2me | Definitions.hex_cb.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_GermHodgeLatticeExists
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_GermHodgeLatticeExists
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:03:45.02538+00:00
-- url     : https://prove2.me/theorems/cb5edce1-42d4-55c3-a9d2-adbd72cacb6d
-- title:
--   Germ Hodge Lattice Exists
-- statement:
--   Definitions and structural lemmas for Germ Hodge Lattice Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/GermHodgeLatticeExists.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_9d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalDataBaseChangeStatement
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Theorems.hex_cb.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsIso_refl
import Theorems.hex_c6.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace PositivityTheory.Xgn.GermHodgeLattice
section Alg
variable {R Ω : Type} [CommRing R] [Field Ω] {d : ℕ}
def mp (f : R →+* Ω) (y : (Fin d → R) × (Fin d → R)) : (Fin d → Ω) × (Fin d → Ω) :=
  (fun i => f (y.1 i), fun i => f (y.2 i))
def dd (Ω : Type) [Field Ω] (d : ℕ) : ((Fin d → Ω) × (Fin d → Ω)) ≃ₗ[Ω] (Fin d → Ω) × Module.Dual Ω (Fin d → Ω) :=
  (LinearEquiv.refl Ω _).prodCongr (dotProductEquiv Ω (Fin d))
end Alg
section Geo
open Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}}
variable (t : SAB H X0)
variable [StarRing (𝓞 E)] {t} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X0} {d : ℕ} {M : LieModel t.G ξ (Fin d → Ω)}
end Geo
end PositivityTheory.Xgn.GermHodgeLattice


