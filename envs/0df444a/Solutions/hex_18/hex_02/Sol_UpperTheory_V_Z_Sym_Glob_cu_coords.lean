-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.cu_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:26:08.370409+00:00
-- url     : https://prove2.me/submissions/1e812308-aa7b-45c0-8843-b66188902d65

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_32.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzdLaw
import Definitions.hex_37.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_MemCenterSupExistsScalarMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Z.Sym.Loc QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
variable {K K' : Type} [Field K] [Field K'] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution (O : Type) [CommRing O] [Algebra O K] (hτ : IsIntegral O τ) (hu : ∃ u : Oˣ, algebraMap O K u = τ ^ 2 - 4)
    (h2 : IsUnit (2 : O)) {x : Etau K τ} (hx : IsIntegral O x) : IsIntegral O x.re ∧ IsIntegral O x.im := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨w, hw⟩ := h2.exists_right_inv
  let st : Etau K τ →ₐ[O] Etau K τ := { starRingEnd (Etau K τ) with
    commutes' := fun r => by ext <;> simp [QuadraticAlgebra.algebraMap_eq, IsScalarTower.algebraMap_apply O K (Etau K τ), starRingEnd_apply] }
  have hs : IsIntegral O (star x) := hx.map st
  have inj : Function.Injective (algebraMap K (Etau K τ)) := (algebraMap K _).injective
  have h1 : IsIntegral O (x.im ^ 2 * (τ ^ 2 - 4)) := by
    rw [← isIntegral_algebraMap_iff inj]
    convert (hx.sub hs).pow 2 using 1
    ext <;> simp [QuadraticAlgebra.algebraMap_eq, sq] <;> ring
  have h3 : IsIntegral O x.im := by
    refine IsIntegral.of_pow two_pos ?_
    have := h1.mul (isIntegral_algebraMap (R := O) (A := K) (x := (u⁻¹ : Oˣ)))
    rwa [← hu, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one] at this
  have h4 : IsIntegral O (2 * x.re + τ * x.im) := by
    rw [← isIntegral_algebraMap_iff inj]
    convert hx.add hs using 1
    ext <;> simp [QuadraticAlgebra.algebraMap_eq] <;> ring
  refine ⟨?_, h3⟩
  have := (h4.sub (hτ.mul h3)).mul (isIntegral_algebraMap (R := O) (A := K) (x := w))
  have e : (2 : K) * algebraMap O K w = 1 := by rw [← map_ofNat (algebraMap O K) 2, ← map_mul, hw, map_one]
  rwa [show (2 * x.re + τ * x.im - τ * x.im) * algebraMap O K w = x.re by linear_combination x.re * e] at this
end UpperTheory.V.Z.Sym.Glob
