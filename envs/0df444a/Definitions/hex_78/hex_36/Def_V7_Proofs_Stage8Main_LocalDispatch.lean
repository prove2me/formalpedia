-- Prove2me | Definitions.hex_78.hex_36.Def_V7_Proofs_Stage8Main_LocalDispatch
-- name    : V7_Proofs_Stage8Main_LocalDispatch
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:16:01.583306+00:00
-- url     : https://prove2.me/theorems/78362977-4cf0-47d4-b64f-f5cdf4e5a6a5
-- title:
--   Local Dispatch
-- statement:
--   Definitions and structural lemmas for Local Dispatch, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/LocalDispatch.lean

import Definitions.hex_43.hex_d5.Def_V7_Proofs_Stage1E03_Proof
import Definitions.hex_b8.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Proof
import Definitions.hex_ac.hex_c5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Proof
import Definitions.hex_ab.hex_5b.Def_V7_Proofs_Stage2Resume_Closure
import Theorems.hex_93.hex_6f.Thm_V7_aboveTrial
import Theorems.hex_8e.hex_87.Thm_V7_belowTrial
import Theorems.hex_c3.hex_02.Thm_V7_euclideanTrial

set_option autoImplicit true
namespace V7.Stage8Main
noncomputable def belowTrialFor (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (eps M D : ℝ) (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) : LocalTrial d :=
  Classical.choose (V7.belowTrial p hp hp2 d eps M D heps hM hD x0 cached)
noncomputable def euclideanConstant : ℝ := Classical.choose V7.euclideanTrial
theorem euclideanTrial_exists (eps M D : ℝ)
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) :
    ∃ (m n : ℕ) (trial : LocalTrial d),
      m = Nat.ceil (2 * Real.sqrt (M * D / eps)) ∧ n = m ∧
      ∀ inst : PositiveInstance 2 d x0,
      cached.observation = inst.oracle.observe x0 →
      eps < lpNorm 2 (inst.oracle.gradient x0) →
      D ≥ lpNorm 2 (inst.oracle.gradient x0) / M →
      ∃ (report : TrialReport d)
        (phaseA : EuclideanGapData d m) (phaseB : OGMGData d n),
        trial.Executes M D cached inst.oracle report ∧
        TrialCertificate eps 2 M D inst.L inst.R cached inst.oracle report ∧
        EuclideanTrialOperationalContract x0 M D inst report phaseA phaseB ∧
        report.calls ≤ 2 * m + n + 1 ∧
        (report.calls : ℝ) ≤ euclideanConstant * Real.sqrt (M * D / eps) :=
  (Classical.choose_spec V7.euclideanTrial).2 d eps M D heps hM hD x0 cached
noncomputable def euclideanM (eps M D : ℝ)
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) : ℕ :=
  Classical.choose (euclideanTrial_exists eps M D heps hM hD x0 cached)
noncomputable def euclideanN (eps M D : ℝ)
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) : ℕ :=
  Classical.choose (Classical.choose_spec
    (euclideanTrial_exists eps M D heps hM hD x0 cached))
noncomputable def euclideanTrialFor (eps M D : ℝ)
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) : LocalTrial d :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (euclideanTrial_exists eps M D heps hM hD x0 cached)))
noncomputable def aboveConstant (p : ℝ) (hp : 2 < p) : ℝ :=
  Classical.choose (V7.aboveTrial p hp)
theorem aboveTrial_exists (p : ℝ) (hp : 2 < p)
    (eps M D : ℝ) (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) :
    ∃ trial : LocalTrial d,
      ∀ inst : PositiveInstance p d x0,
      cached.observation = inst.oracle.observe x0 →
      eps < lpNorm (conjugateExponent p) (inst.oracle.gradient x0) →
      D ≥ lpNorm (conjugateExponent p) (inst.oracle.gradient x0) / M →
      ∃ (report : TrialReport d) (w : AboveTrialWitness p d),
        trial.Executes M D cached inst.oracle report ∧
        TrialCertificate eps p M D inst.L inst.R cached inst.oracle report ∧
        AboveTrialOperationalContract p eps M D x0 cached inst.oracle report w ∧
        (report.calls : ℝ) ≤
          aboveConstant p hp * (M * D / eps) ^ (p / (p + 2)) :=
  (Classical.choose_spec (V7.aboveTrial p hp)).2 d eps M D heps hM hD x0 cached
noncomputable def aboveTrialFor (p : ℝ) (hp : 2 < p)
    (eps M D : ℝ) (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) : LocalTrial d :=
  Classical.choose (aboveTrial_exists p hp eps M D heps hM hD x0 cached)
end V7.Stage8Main


