-- Prove2me | solution 1 for GlobalTheory.CompRat.Inertia.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:03:36.122967+00:00
-- url     : https://prove2.me/submissions/447c1f66-c534-4331-ba8a-f61da3799245

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmHostRootComplexEqPmSqrt
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_d3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsGrpPullbackOfLattice
import Theorems.hex_47.hex_41.Thm_GlobalTheory_CompRat_Weber_exists_wC_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.Inertia
open GlobalTheory.WeierstrassCurve GlobalTheory.UnifCoord GlobalTheory.PeriodicWeierstrass PeriodPair GlobalTheory.CompRat.Weber
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompRat.Inertia
theorem _root_.solution (C : Curve H) {L : PeriodPair} (hL : ∀ x, x ∈ L.lattice ↔ ∃ s, x = wC H s) (z : ℂ) :
    z ∈ L.lattice ↔ (fun _ => C.c * z : Fin C.P.g → ℂ) ∈ C.u.Λ := by
  have i : Fin C.P.g := ⟨0, by rw [C.g_eq]; omega⟩
  rw [hL, exists_wC_iff, C.lat]
  exact ⟨fun ⟨m, n, h⟩ => ⟨m, n, by rw [h]⟩, fun ⟨m, n, h⟩ => ⟨m, n, mul_left_cancel₀ C.c_ne (congrFun h i)⟩⟩
end GlobalTheory.CompRat.Inertia
