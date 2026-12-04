-- Prove2me | Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetTraceClassFunction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetTraceClassFunction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:12:47.562081+00:00
-- url     : https://prove2.me/theorems/dee823b1-0ddb-5923-8e22-0fb8281e4151
-- title:
--   Adjoint Det Trace Class Function
-- statement:
--   Definitions and structural lemmas for Adjoint Det Trace Class Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetTraceClassFunction.lean

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open GlobalTheory.PsCo.PcEG
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap Matrix
open Formalism.REAL (KG toMK)
namespace GlobalTheory.PsCo.PcEF.PhysicalMatrixDeterminant
variable {n : ℕ} {ε : Fin n → Bool}
def physM (ε : Fin n → Bool) (k : Matrix (Fin n) (Fin n) ℂ) :
    Matrix {x : Fin n × Fin n // IsPhys ε x} {x : Fin n × Fin n // IsPhys ε x} ℂ :=
  fun x y => k x.1.1 y.1.1 * star (k x.1.2 y.1.2)
end GlobalTheory.PsCo.PcEF.PhysicalMatrixDeterminant
namespace GlobalTheory.PsCo.PcEF
end GlobalTheory.PsCo.PcEF
end
end


