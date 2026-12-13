-- Prove2me | solution 1 for MindUploadOpen.ShellableBalls.shellable_constructible
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T11:04:16.527747+00:00
-- url     : https://prove2.me/submissions/af812dad-ca95-4e1b-ba10-f65305649212

import Definitions.hex_cf.hex_0f.Def_MOP_ShellableBalls

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion
open MindUploadOpen.ShellableBalls

theorem shellable_to_constructible_rank {n : ℕ} {K : Code n} {r : ℕ}
    (h : ShellableRank K r) : ConstructibleRank K r := by
  induction h with
  | simplex s => exact ConstructibleRank.simplex s
  | attach hK hs hinter ihK ihinter =>
    exact ConstructibleRank.glue ihK (hs ▸ ConstructibleRank.simplex _) ihinter

theorem solution
    (n : ℕ) (K : Code n) (hK : MindUploadOpen.ShellableBalls.Shellable K) :
    MindUploadOpen.ShellableBalls.Constructible K := by
  obtain ⟨r, hr⟩ := hK
  exact ⟨r, shellable_to_constructible_rank hr⟩
