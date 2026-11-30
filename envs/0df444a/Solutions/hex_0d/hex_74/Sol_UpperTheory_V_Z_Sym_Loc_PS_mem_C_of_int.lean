-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.mem_C_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:25:34.563146+00:00
-- url     : https://prove2.me/submissions/b1285bbd-cd57-4d42-b77f-94357c3adc47

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_e1.hex_13.Thm_UpperTheory_V_Z_Sym_Loc_PS_star_int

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
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution {z : (Etau K τ)ˣ} (h : IsIntegral O (z : Etau K τ))
    (h' : IsIntegral O ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ)) : z ∈ Cint O τ := by
  refine ⟨h.mul (star_int h'), ?_⟩
  show IsIntegral O (((z⁻¹ : (Etau K τ)ˣ) : Etau K τ) * star (((z⁻¹⁻¹ : (Etau K τ)ˣ)) : Etau K τ))
  rw [inv_inv]
  exact h'.mul (star_int h)
end UpperTheory.V.Z.Sym.Loc.PS
