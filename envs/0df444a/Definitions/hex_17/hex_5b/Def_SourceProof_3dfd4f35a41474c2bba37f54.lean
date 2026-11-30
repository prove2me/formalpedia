-- Prove2me | Definitions.hex_17.hex_5b.Def_SourceProof_3dfd4f35a41474c2bba37f54
-- name    : SourceProof_3dfd4f35a41474c2bba37f54
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T06:01:36.826477+00:00
-- url     : https://prove2.me/theorems/175b4ef2-a557-42da-8b5f-5236b68d999f
-- title:
--   Source proof: is Kolmogorov Process brownian
-- statement:
--   This module preserves the source proof of is Kolmogorov Process brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L470-L477

import Definitions.hex_5c.hex_92.Def_SourceProof_0f29aaba239ef0a7ac7e7510
import Definitions.hex_89.hex_37.Def_SourceProof_4f8d4f4f5a91366834597732
import Definitions.hex_77.hex_c1.Def_SourceProof_c3e5ceb869d4bf7c5ba854b1
import Definitions.hex_8c.hex_88.Def_SourceProof_e95e8e626a4f88c77ca80590

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/

@[expose] public section

open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

-- for blueprint

-- for blueprint

theorem _root_.Prove2MeSourceProof.h_3dfd4f35a41474c2bba37f54 {n : ℕ} (hn : 0 < n) :
    IsKolmogorovProcess brownian gaussianLimit (2 * n) n
      (Nat.doubleFactorial (2 * n - 1)) where
  measurablePair := _root_.Prove2MeSourceProof.h_4f8d4f4f5a91366834597732 _root_.Prove2MeSourceProof.h_e95e8e626a4f88c77ca80590
  kolmogorovCondition := (_root_.Prove2MeSourceProof.h_c3e5ceb869d4bf7c5ba854b1 hn).IsAEKolmogorovProcess.congr
    (fun t ↦ (_root_.Prove2MeSourceProof.h_0f29aaba239ef0a7ac7e7510 t).symm) |>.kolmogorovCondition
  p_pos := by positivity
  q_pos := by positivity
section Measure

end Measure

end ProbabilityTheory


