-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.conj_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:31:17.490934+00:00
-- url     : https://prove2.me/submissions/75ce8d12-74a2-45c0-8ed2-1078c941af5f

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_32.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzdLaw
import Definitions.hex_37.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_MemCenterSupExistsScalarMul
import Theorems.hex_eb.hex_32.Thm_UpperTheory_V_Z_Sym_Glob_zd_scal
import Theorems.hex_b4.hex_88.Thm_UpperTheory_V_Z_Sym_Glob_scal_comm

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
theorem _root_.solution {J : Subgroup (DX Δ)} {f : DX Δ → ℂ} (h : ∀ u ∈ J, ∀ x, f (u⁻¹ * x * u) = f x) :
    ∀ u ∈ ZD Δ ⊔ J, ∀ x, f (u⁻¹ * x * u) = f x := by
  let A : Subgroup (DX Δ) :=
    { carrier := {u | ∀ x, f (u⁻¹ * x * u) = f x}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb x => by
        have := hb (a⁻¹ * x * a)
        rw [ha] at this
        simpa [mul_assoc] using this
      inv_mem' := fun {a} ha x => by
        have := ha (a * x * a⁻¹)
        simpa [mul_assoc] using this.symm }
  refine fun u hu => (sup_le (fun s hs x => ?_) h : ZD Δ ⊔ J ≤ A) hu
  obtain ⟨z, hz⟩ := zd_scal hs
  rw [mul_assoc, ← scal_comm hz, inv_mul_cancel_left]
end UpperTheory.V.Z.Sym.Glob
