-- Prove2me | Definitions.hex_62.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorCayleyCompatible
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorCayleyCompatible
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:34:13.629851+00:00
-- url     : https://prove2.me/theorems/62f79623-06c1-53fa-9e96-45b45fc31d7e
-- title:
--   Dual Tensor Cayley Compatible
-- statement:
--   Definitions and structural lemmas for Dual Tensor Cayley Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DualTensorCayleyCompatible.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_6f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorCapelliIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.RawTens
def lm {k r : ℕ} {R R' : Rep k r} {T : R.H → R'.H} (h : SmMap R R' T) : R.smSub →ₗ[ℂ] R'.smSub where
  toFun v := ⟨T v, h.mem v v.2⟩
  map_add' v w := Subtype.ext (h.add v v.2 w w.2)
  map_smul' a v := Subtype.ext (h.smul a v v.2)
section alg
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
end alg
end GlobalTheory.RawTens


