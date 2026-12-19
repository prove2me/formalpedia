-- Prove2me | Definitions.hex_7e.hex_da.Def_CVQKD_Discrete_Protocol_Smoothing
-- name    : CVQKD_Discrete_Protocol_Smoothing
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:06:38.468548+00:00
-- url     : https://prove2.me/theorems/7eda2137-292c-518c-8592-153d27664644
-- title:
--   CVQKD definitions for Discrete / Protocol / Smoothing
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Smoothing` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `smoothingCost`, `smoothingCosts`, `smoothing_nonempty`, `smoothing_witness` (4 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Smoothing` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Smoothing.lean#L21-L54

import Definitions.hex_b9.hex_fc.Def_CVQKD_Discrete_Protocol_Raw
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

variable {Z F Key H : Type*} [Fintype Z] [Fintype F] [Fintype Key]
  [DecidableEq Key] [Nonempty Key] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Distances to subnormalized raw-key blocks dominated by a common
trace-class operator of trace at most a. This depends on the state before
privacy amplification and does not depend on the extractor or key length. -/
def smoothingCosts (ω : Z → HermitianTC H) (a : ℝ) : Set ℝ :=
  {d | ∃ (W : Z → HermitianTC H) (S : HermitianTC H),
    (∀ z, Positive (W z)) ∧ (∑ z, realTrace (W z)) ≤ 1 ∧ Positive S ∧ realTrace S ≤ a ∧
    (∀ z, Positive (S - W z)) ∧ d = blockNorm (fun z => ω z - W z)}

def smoothingCost (ω : Z → HermitianTC H) (a : ℝ) : ℝ := sInf (smoothingCosts ω a)

theorem smoothing_nonempty (ω : Z → HermitianTC H) {a : ℝ} (ha : 0 ≤ a) :
    (smoothingCosts ω a).Nonempty := by
  refine ⟨blockNorm ω,fun _ => 0,0,fun _ => positive_zero,by simp,positive_zero,?_,?_,?_⟩
  · simpa only [map_zero] using ha
  · intro z
    rw [sub_zero]
    exact positive_zero
  · simp

theorem smoothing_witness (ω W : Z → HermitianTC H) (S : HermitianTC H) {a : ℝ}
    (hw : ∀ z, Positive (W z)) (ht : (∑ z, realTrace (W z)) ≤ 1)
    (hs : Positive S) (ha : realTrace S ≤ a) (hd : ∀ z, Positive (S - W z)) :
    smoothingCost ω a ≤ blockNorm (fun z => ω z - W z) := by
  apply csInf_le _ (show _ ∈ smoothingCosts ω a from ⟨W,S,hw,ht,hs,ha,hd,rfl⟩)
  refine ⟨0,?_⟩
  rintro d ⟨W',S',_,_,_,_,_,rfl⟩
  exact blockNorm_nonneg _

end CVQKD.Discrete


