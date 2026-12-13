-- Prove2me | Definitions.hex_72.hex_7b.Def_VSubmissionRecordOneNinthWordFamily
-- name    : VSubmissionRecordOneNinthWordFamily
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:38:10.678349+00:00
-- url     : https://prove2.me/theorems/727b7c48-30d5-502b-88d9-92115b766092
-- title:
--   Van der Waerden module Submission.Record.OneNinthWordFamily
-- statement:
--   Module `Submission.Record.OneNinthWordFamily` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_78.hex_08.Def_VSubmissionRecordOneNinthAdaptiveMesh
import Definitions.hex_8a.hex_95.Def_VSubmissionOAICombinatoricsProgressionColoringGlobalLabelWords
import Definitions.hex_de.hex_e6.Def_VSubmissionOAICombinatoricsProgressionColoringMeshPartitions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open scoped BigOperators

/-- The actual cyclic full-label word at an arbitrary first-system modulus and
mesh dilation. -/
noncomputable def oneNinthFullLabelWord {k : ℕ} (s : OneNinthPrimeScale k)
    (mesh : AdaptiveMesh) (lam n : ℕ) (hn : 0 < n)
    (a d : CyclicGroup s.q s.D) :
    Fin k → FullLabel s.D (Fin n) mesh.Label :=
  fun j => literalFullLabel mesh s.q s.D lam n hn
    (a + (j.val : CyclicGroup s.q s.D) * d)

/-- Count all actual progression label words by the two independent scalar
partition arrangements. This is the original source word-count theorem with
its dimension and adaptive mesh replaced by the actual one-ninth scale. -/
theorem exists_oneNinth_fullLabelWord_family {k : ℕ}
    (s : OneNinthPrimeScale k) (mesh : AdaptiveMesh) (lam n : ℕ)
    (hn : 0 < n) :
    ∃ words : Finset (Fin k → FullLabel s.D (Fin n) mesh.Label),
      (∀ a d : CyclicGroup s.q s.D,
        oneNinthFullLabelWord s mesh lam n hn a d ∈ words) ∧
      words.card ≤
        (16 * (3 * k ^ 2 * (n + Fintype.card mesh.Label) + 1) ^ 6) ^
          (2 * s.D) := by
  let U := uniformPartition n hn
  let V := adaptivePartition mesh
  have hq : 0 < s.q := by have h := s.two_le; omega
  obtain ⟨words, hwords, hcard⟩ := U.exists_fullWord_family V s.D k
  refine ⟨words, ?_, ?_⟩
  · intro a d
    have hword : oneNinthFullLabelWord s mesh lam n hn a d =
        U.fullWord V s.D k
          (xRep s.q s.D a) (xRep s.q s.D d)
          (fun i => yRep s.q s.D lam a i + 1 / 2)
          (yRep s.q s.D lam d) := by
      funext j
      dsimp [oneNinthFullLabelWord, literalFullLabel, CirclePartition.fullWord]
      apply Prod.ext
      · funext i
        change UniformMesh.label n hn
            (xRep s.q s.D (a + (j.val : CyclicGroup s.q s.D) * d) i) = _
        rw [← uniformPartition_label]
        obtain ⟨z, hz⟩ := xRep_ap_congr hq a d j.val i
        apply CirclePartition.label_eq_of_sub_int U z
        simpa only [nsmul_eq_mul, sub_sub] using hz
      · funext i
        change mesh.meshLabel
            (yRep s.q s.D lam (a + (j.val : CyclicGroup s.q s.D) * d) i) = _
        rw [← adaptivePartition_label]
        obtain ⟨z, hz⟩ := yRep_ap_congr hq lam a d j.val i
        simp only [nsmul_eq_mul] at hz
        apply CirclePartition.label_eq_of_sub_int V z
        linarith only [hz]
    rw [hword]
    exact hwords _ _ _ _
  · simpa only [Fintype.card_fin] using hcard

/-- The actual endpoint cutoff and its matching first-system alphabet give a
finite word family for the one-ninth scale itself. -/
theorem exists_oneNinth_source_fullLabelWord_family {k : ℕ}
    (s : OneNinthPrimeScale k) :
    ∃ words : Finset (Fin k → FullLabel s.D
        (Fin (k ^ 2 * OAI.QuantitativeVanDerWaerden.dilation
          (fixedScale k) k)) s.mesh.Label),
      (∀ a d : CyclicGroup s.q s.D,
        oneNinthFullLabelWord s s.mesh
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
          (k ^ 2 * OAI.QuantitativeVanDerWaerden.dilation
            (fixedScale k) k)
          (by
            have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
            exact Nat.mul_pos (pow_pos hk 2)
              (OAI.QuantitativeVanDerWaerden.dilation_pos _ _)) a d ∈ words) ∧
      words.card ≤
        (16 * (3 * k ^ 2 *
          (k ^ 2 * OAI.QuantitativeVanDerWaerden.dilation
            (fixedScale k) k + Fintype.card s.mesh.Label) + 1) ^ 6) ^
          (2 * s.D) := by
  let lam := OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
  have hlam : 0 < lam := by exact OAI.QuantitativeVanDerWaerden.dilation_pos _ _
  have hn : 0 < k ^ 2 * lam := Nat.mul_pos (pow_pos hk 2) hlam
  simpa only [lam] using
    (exists_oneNinth_fullLabelWord_family s s.mesh lam (k ^ 2 * lam) hn)

end OAI.QuantitativeVanDerWaerden


