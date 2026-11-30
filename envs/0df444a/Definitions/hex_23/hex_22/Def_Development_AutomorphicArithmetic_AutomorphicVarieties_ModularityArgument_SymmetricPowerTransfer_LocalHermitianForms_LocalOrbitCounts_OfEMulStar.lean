-- Prove2me | Definitions.hex_23.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_OfEMulStar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_OfEMulStar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:27:00.25706+00:00
-- url     : https://prove2.me/theorems/232268e1-893e-4b12-b580-457d5ed2fc9f
-- title:
--   Of EMul Star
-- statement:
--   Definitions and structural lemmas for Of EMul Star, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LocalOrbitCounts/OfEMulStar.lean

import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_d2.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_NormEx
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_d1.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_HsNE
import Definitions.hex_68.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_DatLam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
noncomputable section
namespace UpperTheory.V.Z.Sym.Loc.CG
section Alg
variable {K : Type} [Field K] {Δ τ : K}
end Alg
section Int
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {Δ τ : K}
theorem int_of (a : O) : IsInt O (algebraMap K (Lsq K Δ) (algebraMap O K a)) := by
  rw [← IsScalarTower.algebraMap_apply]; exact isIntegral_algebraMap
variable (O) in

def IB (x : EL Δ τ) : Prop := IsInt O x.re ∧ IsInt O x.im
theorem IB.mul (hτ : τ ∈ (algebraMap O K).range) {x y : EL Δ τ} (hx : IB O x) (hy : IB O y) : IB O (x * y) := by
  obtain ⟨a, rfl⟩ := hτ
  exact ⟨(hx.1.mul hy.1).add ((isIntegral_one.neg.mul hx.2).mul hy.2),
    ((hx.1.mul hy.2).add (hx.2.mul hy.1)).add (((int_of a).mul hx.2).mul hy.2)⟩
theorem IB.neg {y : EL Δ τ} (hy : IB O y) : IB O (-y) := ⟨hy.1.neg, hy.2.neg⟩
theorem IB.star (hτ : τ ∈ (algebraMap O K).range) {y : EL Δ τ} (hy : IB O y) : IB O (star y) := by
  obtain ⟨a, rfl⟩ := hτ
  exact ⟨hy.1.add ((int_of a).mul hy.2), hy.2.neg⟩
theorem IB.ofE {y : Etau K τ} (h1 : y.re ∈ (algebraMap O K).range) (h2 : y.im ∈ (algebraMap O K).range) :
    IB O (ofE Δ y) := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨by simpa [Loc.ofE, ← ha] using int_of a, by simpa [Loc.ofE, ← hb] using int_of b⟩
variable (O Δ) in

def lat (r : K) (y : (Etau K τ)ˣ) : Set (Sp Δ τ) :=
  {x | IsInt O (algebraMap K (Lsq K Δ) r * x.1) ∧ IB O (ofE Δ ((y⁻¹ : (Etau K τ)ˣ) : Etau K τ) * x.2)}
end Int
section Lat
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {Δ τ : K}
end Lat
section Fix
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {Δ τ : K} {c : K} {d d' m : EL Δ τ} {S : Set (Sp Δ τ)}
end Fix
section Main
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type} [Field K] [Algebra O K] {Δ τ : K}
end Main
end UpperTheory.V.Z.Sym.Loc.CG


