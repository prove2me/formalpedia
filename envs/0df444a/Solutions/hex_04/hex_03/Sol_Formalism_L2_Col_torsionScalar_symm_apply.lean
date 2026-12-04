-- Prove2me | solution 1 for Formalism.L2.Col.torsionScalar_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:24:20.845206+00:00
-- url     : https://prove2.me/submissions/3684802e-7ad5-4259-bd19-9626ee1ec1de

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_9a.hex_52.Thm_Formalism_L2_Col_torsionScalar_apply
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) (n : ℕ)
    (ζ : NumberField.Units.torsion E) {z' : 𝓞 E} (hz' : z' * ((ζ : (𝓞 E)ˣ) : 𝓞 E) = 1) (x : Sp E n) :
    (v0sc hconj n ζ).1.symm x = z' • x := by
  apply (v0sc hconj n ζ).1.injective
  rw [LinearEquiv.apply_symm_apply, torsionScalar_apply, ← algebraMap_smul E z' x, smul_smul, ← map_mul, mul_comm, hz', map_one,
    one_smul]
end Formalism.L2.Col
