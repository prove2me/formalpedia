-- Prove2me | solution 1 for GlobalTheory.LineSummand.baseChange_mkQ_injective
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:24:48.050665+00:00
-- url     : https://prove2.me/submissions/a0481c00-0c5e-4c98-b8ed-1760f3d9d420

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_10.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TmulEqZeroOfMemSmulTop
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineSummand
variable {O X k : Type} [CommRing O] [AddCommGroup X] [Module O X] [Field k] {p : ℕ} [CharP k p]
variable (k)
theorem _root_.solution (P : Submodule O X) (hP : ∀ x ∈ P, ∀ c : k, c ⊗ₜ[ℤ] x = 0) :
    Function.Injective ((P.mkQ.restrictScalars ℤ).baseChange k) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hexact : Function.Exact ((P.restrictScalars ℤ).subtype) (P.mkQ.restrictScalars ℤ) := by
    rw [LinearMap.exact_iff]; ext y; simp
  have hex := _root_.lTensor_exact k hexact (Submodule.mkQ_surjective P)
  rw [LinearMap.baseChange_eq_ltensor] at hz
  obtain ⟨w, rfl⟩ := (hex z).mp hz
  clear hz
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c y => simpa using hP y.1 y.2 c
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
