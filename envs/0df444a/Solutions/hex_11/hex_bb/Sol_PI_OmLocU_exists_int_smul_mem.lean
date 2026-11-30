-- Prove2me | solution 1 for PI.OmLocU.exists_int_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:20:59.803788+00:00
-- url     : https://prove2.me/submissions/b370c331-b34d-4ea8-b31a-6448d76cf9f0

import Mathlib
import Definitions.hex_83.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUniformizerHermitianIdeal
import Definitions.hex_c1.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementA
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Theorems.hex_35.hex_41.Thm_UpperTheory_Reformulated_B_FirstStatementA_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {n : ℕ} (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (x : Fin n → E)
    (hx : x ∈ Submodule.span E (L : Set (Fin n → E))) : ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ L :=
  _root_.UpperTheory.Reformulated.B.FirstStatementA.main L x hx
end PI.OmLocU
