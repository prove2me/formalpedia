-- Prove2me | Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
-- name    : CVQKD_Channels_Normal
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:18.878631+00:00
-- url     : https://prove2.me/theorems/d0f548a4-9fc7-5da7-8e82-aed943c8f680
-- title:
--   CVQKD definitions for Channels / Normal
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Channels.Normal` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Schrödinger channels on the actual complex trace class. Complete positivity means positivity of the explicitly assembled entrywise action at every finite ancillary size. No isometry, dilation, infinite amplification or source identity is a field. Trace-norm continuity on Hermitian inputs is derived from positivity and trace preservation. This is the Schrödinger convention: the corresponding Heisenberg adjoint is normal; normality is not continuity in operator norm on Schrödinger trace-class inputs. Specifically, it provides `SchrodingerCPTP`, `finiteAmplification_trace`, `hermitian`, `hermitianMap`, `hermitianMap_norm_le`, `hermitianMap_positive`, `hermitianMap_toTC`, `hermitianMap_trace`, `hermitian_apply`, `hermitian_positive`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the block-channel models for arbitrary separable adversarial quantum systems layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Channels.Normal` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Channels/Normal.lean#L23-L100

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_9d.hex_c3.Def_CVQKD_TraceClass_Tensor
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Schrödinger channels on the actual complex trace class. Complete positivity
means positivity of the explicitly assembled entrywise action at every finite
ancillary size. No isometry, dilation, infinite amplification or source identity
is a field. Trace-norm continuity on Hermitian inputs is derived from positivity
and trace preservation. This is the Schrödinger convention: the corresponding
Heisenberg adjoint is normal; normality is not continuity in operator norm on
Schrödinger trace-class inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
namespace CVQKD.Channels
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The actual finite ancillary action, defined from the map's entries. -/
def finiteAmplification (Φ : TC H →ₗ[ℂ] TC G) (I : Type*) [Fintype I] :
    TC (Blocks I H) →ₗ[ℂ] TC (Blocks I G) where
  toFun T := assemble (fun i j => Φ (block T i j))
  map_add' T S := by
    apply block_ext
    intro i j
    simp only [block_assemble, block_add, map_add]
  map_smul' c T := by
    apply block_ext
    intro i j
    simp only [block_assemble, block_smul, map_smul, RingHom.id_apply]

@[simp] theorem finiteAmplification_block (Φ : TC H →ₗ[ℂ] TC G)
    (I : Type*) [Fintype I] (T : TC (Blocks I H)) (i j : I) :
    block (finiteAmplification Φ I T) i j = Φ (block T i j) :=
  block_assemble _ i j

/-- Independent standard channel assumptions, with unrestricted infinite
trace-class input and output. The finite amplification is a defined operation. -/
structure SchrodingerCPTP (H G : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] where
  map : TC H →ₗ[ℂ] TC G
  completely_positive : ∀ (I : Type) [Fintype I] (T : TC (Blocks I H)),
    T.val.IsPositive → (finiteAmplification map I T).val.IsPositive
  trace_preserving : ∀ T : TC H, trace (map T) = trace T

namespace SchrodingerCPTP
variable (N : SchrodingerCPTP H G)

/-- Positivity follows from complete positivity at the singleton ancilla. -/
theorem positive (T : TC H) (hT : T.val.IsPositive) : (N.map T).val.IsPositive := by
  let X := tensorTC (1 : Matrix Unit Unit ℂ) T
  have hp := N.completely_positive Unit X (tensorTC_one_positive T hT)
  have hb := CVQKD.TraceClass.sandwich_positive (coord (F := G) ()) hp
  change (block (finiteAmplification N.map Unit X) () ()).val.IsPositive at hb
  simpa only [finiteAmplification_block, X, block_tensorTC, Matrix.one_apply_eq, one_smul] using hb

def hermitianMap : HermitianTC H →ₗ[ℝ] HermitianTC G := liftPositive N.map N.positive

@[simp] theorem hermitianMap_toTC (T : HermitianTC H) :
    toTC (N.hermitianMap T) = N.map (toTC T) := rfl

theorem hermitianMap_positive {T : HermitianTC H} (hT : Positive T) :
    Positive (N.hermitianMap T) := N.positive (toTC T) hT

@[simp] theorem hermitianMap_trace (T : HermitianTC H) :
    realTrace (N.hermitianMap T) = realTrace T :=
  congrArg Complex.re (N.trace_preserving (toTC T))

/-- The channel is bounded in the genuine Hermitian trace norm. -/
theorem hermitianMap_norm_le (T : HermitianTC H) : ‖N.hermitianMap T‖ ≤ ‖T‖ := by
  simpa only [one_mul] using positiveMap_norm_le N.hermitianMap
    (fun _ h => N.hermitianMap_positive h) (show (0 : ℝ) ≤ 1 by norm_num)
    (fun T _ => by rw [N.hermitianMap_trace, one_mul]) T

/-- Continuous Schrödinger action, with its trace-norm bound proved above. -/
def hermitian : HermitianTC H →L[ℝ] HermitianTC G :=
  N.hermitianMap.mkContinuous 1 (fun T => by simpa only [one_mul] using N.hermitianMap_norm_le T)

@[simp] theorem hermitian_apply (T : HermitianTC H) : N.hermitian T = N.hermitianMap T := rfl

@[simp] theorem hermitian_toTC (T : HermitianTC H) : toTC (N.hermitian T) = N.map (toTC T) := rfl

theorem hermitian_positive {T : HermitianTC H} (hT : Positive T) :
    Positive (N.hermitian T) := N.hermitianMap_positive hT

@[simp] theorem hermitian_trace (T : HermitianTC H) : realTrace (N.hermitian T) = realTrace T :=
  N.hermitianMap_trace T

/-- Finite ancillary amplification also preserves the actual total trace. -/
theorem finiteAmplification_trace (I : Type*) [Fintype I] (T : TC (Blocks I H)) :
    trace (finiteAmplification N.map I T) = trace T := by
  rw [trace_eq_sum_block, trace_eq_sum_block]
  simp only [finiteAmplification_block, N.trace_preserving]

end SchrodingerCPTP
end CVQKD.Channels


