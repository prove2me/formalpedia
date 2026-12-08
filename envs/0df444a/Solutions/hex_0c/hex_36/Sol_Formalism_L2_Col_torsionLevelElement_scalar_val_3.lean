-- Prove2me | solution 3 for Formalism.L2.Col.torsionLevelElement_scalar_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:52:01.479681+00:00
-- url     : https://prove2.me/submissions/b4035a36-7432-4485-9904-871f66dabfe1

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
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
theorem solution (n : ℕ) (SG : Finset (HeightOneSpectrum (𝓞 E))) (ζ : NumberField.Units.torsion E) (w : SG) :
    Units.val (v0kG n SG ∅ 0 ζ w) = Matrix.diagonal fun _ => Ideal.Quotient.mk w.1.asIdeal ((ζ : (𝓞 E)ˣ) : 𝓞 E) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
