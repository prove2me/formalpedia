-- Prove2me | Definitions.hex_f5.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousInfGL
-- name    : Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousInfGL
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:17:43.145643+00:00
-- url     : https://prove2.me/theorems/f510b9af-3efc-5ffd-946f-48a6fdd12314
-- title:
--   Continuous Inf GL
-- statement:
--   Definitions and structural lemmas for Continuous Inf GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/ContinuousInfGL.lean

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Rg.Cz
open NumberField Matrix GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def cu (M : Matrix (Fin a) (Fin a) (Cinf E)) (hM : M * M = 0) (t : ℝ) : GL (Fin a) (Cinf E) :=
  ⟨1 + t • M, 1 - t • M, by
    rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, hM, smul_zero, sub_zero]; abel,
   by rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, hM, smul_zero, add_zero]; abel⟩
omit [NumberField E] [IsTotallyComplex E] in

def sd (M : Matrix (Fin a) (Fin a) (Cinf E)) : Cinf E := ∑ p : Fin a × Fin a with (p.2 : ℕ) = p.1 + 1, M p.1 p.2
end PositivityTheory.Rg.Cz


