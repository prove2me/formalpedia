-- Prove2me | Definitions.hex_8a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KisinInfGaloisActsThroughDescentDatum
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KisinInfGaloisActsThroughDescentDatum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:21:49.136595+00:00
-- url     : https://prove2.me/theorems/8a0906e2-6bdc-514b-8068-bad96a6e14df
-- title:
--   Kisin Inf Galois Acts Through Descent Datum
-- statement:
--   Definitions and structural lemmas for Kisin Inf Galois Acts Through Descent Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KisinInfGaloisActsThroughDescentDatum.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparisonStatement
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Theorems.hex_3f.hex_1a.Thm_GlobalTheory_BK_rot_S

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.TameAct
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  [TameDescentExponentData K l e a] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
variable (O) in

def actS (γ : TameGal K l e a) : (ZMod a → S O K e) →+* (ZMod a → S O K e) where
  toFun f τ := ⟨ringAct γ (fun σ => (f σ : K⟦X⟧)) τ, rot_S.ringAct_mem γ (fun σ => (f σ).2) τ⟩
  map_one' := funext fun τ => Subtype.ext (by
    change ringAct γ (fun _ => (1 : K⟦X⟧)) τ = 1
    rw [show (fun _ : ZMod a => (1 : K⟦X⟧)) = 1 from rfl, map_one]; rfl)
  map_mul' f g := funext fun τ => Subtype.ext (by
    change ringAct γ (fun σ => (f σ : K⟦X⟧) * g σ) τ =
      ringAct γ (fun σ => (f σ : K⟦X⟧)) τ * ringAct γ (fun σ => (g σ : K⟦X⟧)) τ
    rw [show (fun σ => (f σ : K⟦X⟧) * g σ) = (fun σ => (f σ : K⟦X⟧)) * (fun σ => (g σ : K⟦X⟧)) from rfl,
      map_mul]; rfl)
  map_zero' := funext fun τ => Subtype.ext (by
    change ringAct γ (fun _ => (0 : K⟦X⟧)) τ = 0
    rw [show (fun _ : ZMod a => (0 : K⟦X⟧)) = 0 from rfl, map_zero]; rfl)
  map_add' f g := funext fun τ => Subtype.ext (by
    change ringAct γ (fun σ => (f σ : K⟦X⟧) + g σ) τ =
      ringAct γ (fun σ => (f σ : K⟦X⟧)) τ + ringAct γ (fun σ => (g σ : K⟦X⟧)) τ
    rw [show (fun σ => (f σ : K⟦X⟧) + g σ) = (fun σ => (f σ : K⟦X⟧)) + (fun σ => (g σ : K⟦X⟧)) from rfl,
      map_add]; rfl)
end GlobalTheory.TameAct
end
namespace GlobalTheory.TameAct
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  [TameDescentExponentData K l e a] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
end GlobalTheory.TameAct
namespace GlobalTheory.TameAct
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  [TameDescentExponentData K l e a] {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e}
section Tensor
variable {G : Type} [Group G] [TopologicalSpace G]
end Tensor
end GlobalTheory.TameAct
namespace GlobalTheory.TameAct
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  [TameDescentExponentData K l e a] {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e}
end GlobalTheory.TameAct


