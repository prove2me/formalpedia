-- Prove2me | Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelOfMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelOfMem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:03.94043+00:00
-- url     : https://prove2.me/theorems/c70772aa-92c1-5edc-a15a-b522611822aa
-- title:
--   Exists Model Of Mem
-- statement:
--   Definitions and structural lemmas for Exists Model Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModelOfMem.lean

import Mathlib
import Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmDOne
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineAndJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.Per GlobalTheory.AdmBr
namespace GlobalTheory.CrysSubRep
variable {l : ℕ} [Fact l.Prime]
def entExt (L : FinExt l) {d a : ℕ} (M : Matrix (Fin d) (Fin a) (Om l)) : FinExt l :=
  ⟨L.1 ⊔ IntermediateField.adjoin ℚ_[l] (Set.range fun p : Fin d × Fin a => M p.1 p.2),
    haveI := L.2
    haveI : FiniteDimensional ℚ_[l]
        (IntermediateField.adjoin ℚ_[l] (Set.range fun p : Fin d × Fin a => M p.1 p.2)) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    IntermediateField.finiteDimensional_sup _ _⟩
end GlobalTheory.CrysSubRep
namespace GlobalTheory.CrysSubRep
end GlobalTheory.CrysSubRep


