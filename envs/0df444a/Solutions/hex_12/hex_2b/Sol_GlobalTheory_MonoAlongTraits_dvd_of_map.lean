-- Prove2me | solution 1 for GlobalTheory.MonoAlongTraits.dvd_of_map
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T06:33:54.696053+00:00
-- url     : https://prove2.me/submissions/74cdefef-73ad-4845-86a5-3a7bc4694dba

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_fe.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSymmetricFormAlongDvr
import Definitions.hex_f0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizedFanTorsionRank
import Definitions.hex_99.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalOrderBoundaryFormEq
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_CompletionDVR
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_c8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationRefinedFanLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.MonoAlongTraits
variable {R : Type} [CommRing R]
theorem _root_.solution {V Wc : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing Wc] [IsDomain Wc]
    (φ : V →+* Wc) {π : V} (hπ : Irreducible π) (hϖ : Irreducible (φ π)) {x y : V} (hx : x ≠ 0) {M N : ℕ}
    (hM : Associated (φ x) (φ π ^ M)) (hN : Associated (φ y) (φ π ^ N)) (hMN : M ≤ N) : x ∣ y := by
  by_cases hy : y = 0
  · rw [hy]
    exact dvd_zero x
  obtain ⟨a, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  obtain ⟨b, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hπ
  have h0 : φ π ≠ 0 := hϖ.ne_zero
  have hnu : ¬ IsUnit (φ π) := hϖ.not_isUnit
  have ha : a = M := by
    have e : Associated ((φ π) ^ a) ((φ π) ^ M) := by
      refine Associated.trans ?_ hM
      rw [map_mul, map_pow]
      exact (associated_unit_mul_left (φ π ^ a) (φ ↑u) (u.isUnit.map φ)).symm
    exact le_antisymm ((_root_.pow_dvd_pow_iff h0 hnu).mp e.dvd) ((_root_.pow_dvd_pow_iff h0 hnu).mp e.symm.dvd)
  have hb : b = N := by
    have e : Associated ((φ π) ^ b) ((φ π) ^ N) := by
      refine Associated.trans ?_ hN
      rw [map_mul, map_pow]
      exact (associated_unit_mul_left (φ π ^ b) (φ ↑v) (v.isUnit.map φ)).symm
    exact le_antisymm ((_root_.pow_dvd_pow_iff h0 hnu).mp e.dvd) ((_root_.pow_dvd_pow_iff h0 hnu).mp e.symm.dvd)
  subst ha hb
  exact mul_dvd_mul u.isUnit.dvd (pow_dvd_pow π hMN)
