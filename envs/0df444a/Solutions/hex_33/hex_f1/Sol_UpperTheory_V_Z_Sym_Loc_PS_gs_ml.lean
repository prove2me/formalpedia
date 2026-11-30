-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.gs_ml
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:47.93591+00:00
-- url     : https://prove2.me/submissions/f06eb6b7-68ca-4075-861b-d5872dbe6650

import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_22.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticTorusFixedVerticesFinite
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_NotEvenIrr
import Theorems.hex_7c.hex_63.Thm_UpperTheory_V_Z_Sym_Loc_PS_fix_ml
import Theorems.hex_ac.hex_29.Thm_UpperTheory_V_Z_Sym_Loc_PS_gen_ml
import Theorems.hex_f9.hex_de.Thm_UpperTheory_V_Z_Sym_Loc_PS_ml_mul
import Theorems.hex_85.hex_0b.Thm_UpperTheory_V_Z_Sym_Loc_PS_ml_one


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
theorem _root_.solution (t : K) (a : (Etau K τ)ˣ) : Gs O τ t a = ml a '' Gs O τ (t * nU a) 1 := by
  ext S
  constructor
  · rintro ⟨h, c, hc, hg⟩
    refine ⟨ml a⁻¹ S, ⟨fix_ml _ ?_, c, hc, ?_⟩, by rw [← ml_mul, mul_inv_cancel, ml_one]⟩
    · rwa [mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]
    · simpa using gen_ml hg a⁻¹
  · rintro ⟨S, ⟨h, c, hc, hg⟩, rfl⟩
    exact ⟨fix_ml _ h, c, hc, by simpa using gen_ml hg a⟩
end UpperTheory.V.Z.Sym.Loc.PS
