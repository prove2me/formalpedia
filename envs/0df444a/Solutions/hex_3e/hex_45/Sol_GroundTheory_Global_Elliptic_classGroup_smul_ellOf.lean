-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.classGroup_smul_ellOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:51:15.030753+00:00
-- url     : https://prove2.me/submissions/8dc715cf-6cb5-40fe-9091-33d8f200b8d0

import Mathlib
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Theorems.hex_65.hex_14.Thm_GroundTheory_Global_Elliptic_idealLattice_mul_homothetic
import Theorems.hex_7b.hex_89.Thm_GroundTheory_Global_Elliptic_ellEquiv_mk
import Theorems.hex_05.hex_10.Thm_GroundTheory_Global_Elliptic_ellMulAction_smul
import Theorems.hex_fb.hex_80.Thm_GroundTheory_Global_Elliptic_exists_idealLattice_of_latticeEnd_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (K)
attribute [instance] CMCurve.isElliptic
variable {K}
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (L L' : PeriodPair) (hL : latticeEnd L = cmRing σ)
    (hL' : latticeEnd L' = cmRing σ) (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h : L'.lattice = idealLattice σ ↑𝔞⁻¹ * L.lattice) :
    (ellMulAction σ hK).smul (ClassGroup.mk K 𝔞) (ellOf σ L hL) = ellOf σ L' hL' := by
  obtain ⟨I, c, hc, hI⟩ := exists_idealLattice_of_latticeEnd_eq σ hK L hL
  have h' := idealLattice_mul_homothetic σ (I : FractionalIdeal (𝓞 K)⁰ K) (↑𝔞⁻¹) hI
  rw [← h, ← Units.val_mul] at h'
  have e1 : ellOf σ L hL = ellEquiv σ hK (ClassGroup.mk K I⁻¹) := by
    rw [ellEquiv_mk]; exact ellOf_eq_ellOfIdeal σ hK hL hc hI
  have e2 : ellOf σ L' hL' = ellEquiv σ hK (ClassGroup.mk K (𝔞⁻¹ * I)⁻¹) := by
    rw [ellEquiv_mk]; exact ellOf_eq_ellOfIdeal σ hK hL' hc h'
  rw [ellMulAction_smul, e1, e2, Equiv.symm_apply_apply]
  congr 1
  rw [mul_inv_rev, inv_inv, map_mul, mul_comm]
end GroundTheory.Global.Elliptic
