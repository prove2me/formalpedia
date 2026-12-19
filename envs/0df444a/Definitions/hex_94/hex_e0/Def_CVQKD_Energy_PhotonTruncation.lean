-- Prove2me | Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
-- name    : CVQKD_Energy_PhotonTruncation
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:17.213502+00:00
-- url     : https://prove2.me/theorems/94e03ed7-97ad-5880-93c4-10dde4ede5ca
-- title:
--   CVQKD definitions for Energy / PhotonTruncation
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Energy.PhotonTruncation` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The established physical photon cutoff on the completed tensor with Eve. All bounds hold on arbitrary vectors and arbitrary positive trace-class inputs. Specifically, it provides `evePhotonComplement_apply`, `evePhotonCutoff_idempotent`, `evePhotonCutoff_norm_apply_le`, `evePhotonCutoff_norm_le`, `photonTruncate_positive`, `photonTruncate_supported`, `photonTruncate_trace_le` (7 declarations in total).
--
--   Mathematically, these definitions belong to the energy-test bounds and moment controls for continuous-variable optical signals layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Energy.PhotonTruncation` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Energy/PhotonTruncation.lean#L19-L69

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The established physical photon cutoff on the completed tensor with Eve.
All bounds hold on arbitrary vectors and arbitrary positive trace-class inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical ENNReal
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem evePhotonCutoff_idempotent (K : ℕ) :
    evePhotonCutoff (M := M) (E := E) K ∘L evePhotonCutoff K = evePhotonCutoff K := by
  ext v d
  simp only [comp_apply, evePhotonCutoff_apply]
  split_ifs <;> rfl

theorem evePhotonComplement_apply (K : ℕ) (v : EveSpace (Occupation M) E)
    (d : Occupation M) :
    (1 - evePhotonCutoff K : EveSpace (Occupation M) E →L[ℂ] EveSpace (Occupation M) E) v d =
      if d.degree ≤ K then 0 else v d := by
  simp only [sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, evePhotonCutoff_apply]
  split_ifs <;> simp

theorem evePhotonCutoff_norm_apply_le (K : ℕ) (v : EveSpace (Occupation M) E) :
    ‖evePhotonCutoff K v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro d
  rw [evePhotonCutoff_apply]
  split_ifs <;> simp

theorem evePhotonCutoff_norm_le (K : ℕ) :
    ‖evePhotonCutoff (M := M) (E := E) K‖ ≤ 1 :=
  opNorm_le_bound _ (by norm_num) (fun v => by
    simpa only [one_mul] using evePhotonCutoff_norm_apply_le K v)

theorem photonTruncate_positive (K : ℕ)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    Positive (photonTruncate K T) := sandwichMap_positive _ hT

theorem photonTruncate_trace_le (K : ℕ)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    realTrace (photonTruncate K T) ≤ realTrace T := by
  apply (sandwichMap_trace_le (evePhotonCutoff K) hT).trans
  have hp : ‖evePhotonCutoff (M := M) (E := E) K‖ ^ 2 ≤ 1 := by
    nlinarith [evePhotonCutoff_norm_le (M := M) (E := E) K,
      norm_nonneg (evePhotonCutoff (M := M) (E := E) K)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hT.trace_nonneg

theorem photonTruncate_supported (K : ℕ) (T : HermitianTC (EveSpace (Occupation M) E)) :
    sandwich (evePhotonCutoff K) (operator (photonTruncate K T)) =
      operator (photonTruncate K T) := by
  change operator (sandwichMap (evePhotonCutoff K) (sandwichMap (evePhotonCutoff K) T)) = _
  rw [sandwichMap_comp, evePhotonCutoff_idempotent]
  rfl

end CVQKD.Energy


