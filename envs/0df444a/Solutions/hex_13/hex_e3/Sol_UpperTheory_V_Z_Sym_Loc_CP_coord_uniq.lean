-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.coord_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:28:37.021957+00:00
-- url     : https://prove2.me/submissions/a7ee531c-6915-462d-a2dc-b8e23eae0842

import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution {y₁ y₂ : Etau K τ} (hg : (y₂ * star y₁).im ≠ 0) {a b a' b' : K} (h : a • y₁ + b • y₂ = a' • y₁ + b' • y₂) : a = a' ∧ b = b' := by
  have e1 := congrArg (fun z => (z * star y₁).im) h
  have e2 := congrArg (fun z => (z * star y₂).im) h
  simp only [add_mul, smul_mul_assoc, im_add, im_smul, smul_eq_mul] at e1 e2
  have n1 : (y₁ * star y₁).im = 0 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, QuadraticAlgebra.algebraMap_im]
  have n2 : (y₂ * star y₂).im = 0 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, QuadraticAlgebra.algebraMap_im]
  have h12 : (y₁ * star y₂).im = -(y₂ * star y₁).im := by
    rw [← im_star, star_mul, star_star]
  rw [n1] at e1
  rw [n2, h12] at e2
  constructor
  · have : (a - a') * (y₂ * star y₁).im = 0 := by linear_combination -e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hg)
  · have : (b - b') * (y₂ * star y₁).im = 0 := by linear_combination e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hg)
end UpperTheory.V.Z.Sym.Loc.CP
