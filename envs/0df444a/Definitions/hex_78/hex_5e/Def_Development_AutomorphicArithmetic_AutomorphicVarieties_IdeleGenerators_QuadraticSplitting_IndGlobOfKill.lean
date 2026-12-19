-- Prove2me | Definitions.hex_78.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_IndGlobOfKill
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_IndGlobOfKill
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T14:48:49.918079+00:00
-- url     : https://prove2.me/theorems/785eb4b4-7b4d-5c94-a087-6a3ff4d29015
-- title:
--   Ind Glob Of Kill
-- statement:
--   Definitions and structural lemmas for Ind Glob Of Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/QuadraticSplitting/IndGlobOfKill.lean

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_d5.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MixMatrixResidueProperties
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S2 GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.HV
section
variable {K : Type} [NormedField K] [IsUltrametricDist K]
def Sh (M : M4 K) (x : Fin 4 → K) : Prop :=
  (∀ i j, ‖M i j‖ ≤ 1) ∧ (∀ i, ‖M i i - x i‖ < 1) ∧ ∀ i j, i ≠ j → wt i j ∉ vV → ‖M i j‖ < 1
end
section
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
end


