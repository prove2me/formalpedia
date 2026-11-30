-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.gen_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:28:50.565047+00:00
-- url     : https://prove2.me/submissions/90f9326d-0a58-40b4-89be-1d5957ca8839

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_0d.hex_74.Thm_UpperTheory_V_Z_Sym_Loc_PS_mem_C_of_int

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
theorem _root_.solution {S : Set (Etau K τ)} {y y' : (Etau K τ)ˣ} (h : Gen O τ S y) (h' : Gen O τ S y') :
    y⁻¹ * y' ∈ Cint O τ := by
  apply mem_C_of_int
  · simpa using h.2 _ h'.1
  · simpa [mul_inv_rev] using h'.2 _ h.1
end UpperTheory.V.Z.Sym.Loc.PS
