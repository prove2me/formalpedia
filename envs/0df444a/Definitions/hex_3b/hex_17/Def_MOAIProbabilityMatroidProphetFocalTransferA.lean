-- Prove2me | Definitions.hex_3b.hex_17.Def_MOAIProbabilityMatroidProphetFocalTransferA
-- name    : MOAIProbabilityMatroidProphetFocalTransferA
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T18:54:12.025584+00:00
-- url     : https://prove2.me/theorems/3b17a5b3-7227-59e5-8c80-cb7e77952c72
-- title:
--   Matroid prophet MOAIProbabilityMatroidProphetFocalTransferA
-- statement:
--   Part of the FocalTransfer module of the one-sample matroid prophet construction (mvp593/math, retargeted v4.33.1). Split for the 300s compile cap.
-- source:
--   mvp593/math matroid-prophet/crest/package FocalTransfer part (Apache-2.0), retargeted v4.34.1->v4.33.1.

import Definitions.hex_47.hex_a1.Def_MOAIProbabilityMatroidProphetResidualCappedError
import Definitions.hex_f9.hex_06.Def_MOAIProbabilityMatroidProphetGroupConditioning
import Definitions.hex_1f.hex_ec.Def_MOAIProbabilityMatroidProphetSafeParity

namespace OAI

namespace MatroidProphet.MainAlgorithm
open Finset Pivots
variable {n : ℕ}

noncomputable def listedTransferGap (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (κ : ℕ) (d : MainMasks n) (s : Fin n → Option ℤ) (i : ℤ)
    (Y : Set (Fin n)) (ε : Fin 2) : ℝ :=
  max ((listedSafeStatistic M hE κ d s i Y ε : ℝ) -
    (κ : ℝ) * listedRankStatistic M hE κ d s i ε) 0

lemma trueGroup_nonloop (M : Matroid (Fin n)) (d : MainMasks n)
    (s : Fin n → Option ℤ) (i : ℤ) :
    ∀ e ∈ trueGroup M d s i, e ∉ M.closure ∅ := by
  intro e he hl
  have hc := (mem_trueGroup M d s i e).mp he
  exact hc.1.2.2 (M.closure_mono (Set.empty_subset _) hl)


