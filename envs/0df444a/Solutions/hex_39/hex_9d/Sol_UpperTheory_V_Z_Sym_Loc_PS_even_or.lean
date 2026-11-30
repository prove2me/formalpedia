-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.even_or
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:30:17.130979+00:00
-- url     : https://prove2.me/submissions/4affeb3a-9b7f-472f-ba84-1e4a3a4142a9

import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_22.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticTorusFixedVerticesFinite
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_NotEvenIrr
import Theorems.hex_b5.hex_04.Thm_UpperTheory_V_Z_Sym_Loc_PS_even_mul
import Theorems.hex_98.hex_4c.Thm_UpperTheory_V_Z_Sym_Loc_PS_even_inv
import Theorems.hex_1a.hex_b6.Thm_UpperTheory_V_Z_Sym_Loc_PS_even_or_irr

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
theorem _root_.solution (L : IsLoc O Δ) {x p : K} (hx : x ≠ 0) (hp : p ≠ 0) (h : ¬ EvenVal O p) :
    EvenVal O x ∨ EvenVal O (x / p) := by
  haveI := L.frac
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h0 : algebraMap O K π ≠ 0 := by simpa using hπ.ne_zero
  refine (even_or_irr L hπ hx).imp_right fun h1 => ?_
  have := even_mul h1 (even_inv ((even_or_irr L hπ hp).resolve_left h))
  convert this using 1
  field_simp
end UpperTheory.V.Z.Sym.Loc.PS
