-- Prove2me | Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:23:04.991586+00:00
-- url     : https://prove2.me/theorems/cf91a6cf-f227-4167-bf51-842b27939bbc
-- title:
--   Derivation Vanishing Constants
-- statement:
--   Definitions and structural lemmas for Derivation Vanishing Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationVanishingConstants.lean

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
open GlobalTheory.HolHom
section Frame
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {g : ℕ}
def epsIso (R : Type) [CommRing R] : epsR R ⟶ epsAt (𝟙 (Sp R)) := Over.homMk (𝟙 _) (by simp [spMap])
def epsIsoInv (R : Type) [CommRing R] : epsAt (𝟙 (Sp R)) ⟶ epsR R := Over.homMk (𝟙 _) (by simp [spMap])
def frv (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (e : Fin g → R) : epsR R ⟶ G := epsIso R ≫ M.pt e
def frvHom (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) : Multiplicative (Fin g → R) →* (epsR R ⟶ G) :=
  MonoidHom.mk' (fun e => frv M e.toAdd) fun a b => by
    show epsIso R ≫ M.pt (a.toAdd + b.toAdd) = _
    rw [M.add]
    exact MonObj.comp_mul _ _ _
end Frame
section Jets
variable {g : ℕ}
abbrev J1 (g : ℕ) : Type := Chart.JetR ℂ (Fin g) 1
abbrev dl (c : Fin g → ℂ) : J1 g →+* DualNumber ℂ := (Chart.dualLift (R := ℂ) c : J1 g →ₐ[ℂ] DualNumber ℂ)
variable {X : Scheme.{0}} {x : Sp ℂ ⟶ X} {V : X.Opens} {ξ : Sp (J1 g) ⟶ X}
end Jets
section Main
open scoped CategoryTheory.Obj
end Main
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart


