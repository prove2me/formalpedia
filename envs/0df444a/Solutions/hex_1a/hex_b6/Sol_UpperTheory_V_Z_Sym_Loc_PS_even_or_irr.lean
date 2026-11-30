-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.even_or_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:26:30.506861+00:00
-- url     : https://prove2.me/submissions/a00cc323-9fbe-439d-8316-d23f874f4b59

import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_22.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticTorusFixedVerticesFinite
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_NotEvenIrr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution (L : IsLoc O Δ) {π : O} (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    EvenVal O x ∨ EvenVal O (x / algebraMap O K π) := by
  haveI := L.frac
  have h0 : algebraMap O K π ≠ 0 := by simpa using hπ.ne_zero
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · refine Or.inl ⟨u, algebraMap O K π ^ k, zpow_ne_zero _ h0, ?_⟩
    rw [Units.smul_def, Algebra.smul_def, mul_comm 2 k, zpow_mul, zpow_ofNat]
  · refine Or.inr ⟨u, algebraMap O K π ^ k, zpow_ne_zero _ h0, ?_⟩
    rw [Units.smul_def, Algebra.smul_def, mul_comm 2 k, zpow_add_one₀ h0, zpow_mul, zpow_ofNat]
    field_simp
end UpperTheory.V.Z.Sym.Loc.PS
