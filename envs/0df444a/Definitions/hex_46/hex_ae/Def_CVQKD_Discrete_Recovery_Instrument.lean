-- Prove2me | Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
-- name    : CVQKD_Discrete_Recovery_Instrument
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:05.753753+00:00
-- url     : https://prove2.me/theorems/46aee791-6cc5-5b62-866c-bc5f9f2c2d14
-- title:
--   CVQKD definitions for Discrete / Recovery / Instrument
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Recovery.Instrument` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The fixed photon compression and actual physical recovery. A finite direct sum of Hilbert-space row norms represents the branch probabilities. Branch outputs themselves are trace-class operators on the original Eve. Specifically, it provides `Joint`, `branchState`, `branchState_positive`, `branchState_sum`, `canonicalInput`, `recoveryChannel`, `recoveryChannel_positive`, `recoveryChannel_trace` (8 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Recovery.Instrument` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Instrument.lean#L19-L100

import Definitions.hex_f9.hex_9a.Def_CVQKD_Discrete_Recovery_BranchForm
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery

/-! The fixed photon compression and actual physical recovery. A finite
direct sum of Hilbert-space row norms represents the branch probabilities.
Branch outputs themselves are trace-class operators on the original Eve. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution InnerProductSpace

variable {H J E : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def branchState (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (j : J) (z : H) : TC E :=
  block (Φ (rankOneTC z z)) j j

theorem branchState_positive (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive) (j : J) (z : H) :
    (branchState Φ j z).val.IsPositive :=
  (hp (rankOneTC z z) (isPositive_rankOne_self _)).conj_adjoint (coord j)

theorem branchState_sum (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (ht : ∀ T, trace (Φ T) = trace T) (z : H) :
    ∑ j, (trace (branchState Φ j z)).re = ‖z‖ ^ 2 := by
  unfold branchState
  rw [← Complex.re_sum, ← trace_eq_sum_block, ht, trace_rankOneTC]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm

abbrev Joint (n : ℕ) (H : Type*) [NormedAddCommGroup H] :=
  EveSpace (Occupation (ABModes n)) H

variable {n K : ℕ}

/-- The trace-preserving cutoff channel includes the vacuum fallback on
the complement. It is applied even to comparison vectors outside the cutoff. -/
def recoveryChannel (n K : ℕ) (ρ : TC (Joint n E)) (e₀ : E) :
    TC (CanonicalCopy n) →ₗ[ℂ] TC (Blocks (Flag n K) E) :=
  (physicalRecovery n K ρ e₀).comp (photonCompression (ABModes n) K)

theorem recoveryChannel_positive (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (T : TC (CanonicalCopy n)) (hT : T.val.IsPositive) :
    (recoveryChannel n K ρ e₀ T).val.IsPositive :=
  physicalRecovery_positive n K ρ hρ hs e₀ he₀ _ (photonCompression_positive _ _ T hT)

theorem recoveryChannel_trace (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (T : TC (CanonicalCopy n)) : trace (recoveryChannel n K ρ e₀ T) = trace T := by
  rw [recoveryChannel, LinearMap.comp_apply, (physicalRecovery_spec n K ρ hρ hs e₀ he₀).2.1,
    photonCompression_trace]

def canonicalInput (n K : ℕ) (ρ : TC (Joint n E)) : Joint n (CanonicalCopy n) :=
  physicalEveEquiv n (canonicalVector n K (inputMarginal n K ρ))

end CVQKD.Discrete


