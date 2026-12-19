-- Prove2me | Definitions.hex_f9.hex_9a.Def_CVQKD_Discrete_Recovery_BranchForm
-- name    : CVQKD_Discrete_Recovery_BranchForm
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:35.896283+00:00
-- url     : https://prove2.me/theorems/f99a0eca-2976-5849-8198-1fd74836e17f
-- title:
--   CVQKD definitions for Discrete / Recovery / BranchForm
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Recovery.BranchForm` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Quadratic realization of the probability of a recovery branch. The operator constructed here only represents its trace. The state-valued output is still the actual channel block. Specifically, it provides `branchForm` (1 declaration in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Recovery.BranchForm` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/BranchForm.lean#L19-L48

import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! Quadratic realization of the probability of a recovery branch. The
operator constructed here only represents its trace. The state-valued
output is still the actual channel block. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def branchForm (φ : TC H →ₗ[ℂ] ℂ) : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => φ (rankOneTC y x))
    (by
      intro x y z
      rw [← map_add]
      apply congrArg φ
      apply Subtype.ext
      change rankOne ℂ z (x + y) = rankOne ℂ z x + rankOne ℂ z y
      rw [map_add])
    (by
      intro c x y
      rw [← map_smul]
      apply congrArg φ
      apply Subtype.ext
      change rankOne ℂ y (c • x) = conj c • rankOne ℂ y x
      rw [map_smulₛₗ])
    (by
      intro x y z
      rw [← map_add]
      apply congrArg φ
      apply Subtype.ext
      change rankOne ℂ (y + z) x = rankOne ℂ y x + rankOne ℂ z x
      rw [map_add, _root_.add_apply])
    (by
      intro c x y
      rw [← map_smul]
      apply congrArg φ
      apply Subtype.ext
      change rankOne ℂ (c • y) x = c • rankOne ℂ y x
      rw [map_smul, _root_.smul_apply])

end CVQKD.Discrete


