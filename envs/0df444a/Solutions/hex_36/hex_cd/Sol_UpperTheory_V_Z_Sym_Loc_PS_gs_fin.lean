-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.gs_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:34:33.541124+00:00
-- url     : https://prove2.me/submissions/100ce0fc-e851-4a1a-b4bc-ea4b7f3ecff5

import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_22.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticTorusFixedVerticesFinite
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_NotEvenIrr
import Theorems.hex_33.hex_f1.Thm_UpperTheory_V_Z_Sym_Loc_PS_gs_ml
import Theorems.hex_50.hex_53.Thm_UpperTheory_V_Z_Sym_Loc_PS_cls_injOn
import Theorems.hex_86.hex_18.Thm_UpperTheory_V_Z_Sym_Loc_PS_cls_sub
import Theorems.hex_69.hex_e2.Thm_UpperTheory_quadraticTorus_fixedVertices_finite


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
theorem _root_.solution (L : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) (t : Kˣ) (a : (Etau K τ)ˣ) : (Gs O τ t a).Finite := by
  rw [gs_ml, ← Units.val_mul]
  exact (Set.Finite.of_finite_image ((UpperTheory.quadraticTorus_fixedVertices_finite O K Δ τ L hτ).subset (cls_sub L hτ _)) (cls_injOn L _)).image _
end UpperTheory.V.Z.Sym.Loc.PS
