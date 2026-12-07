-- Prove2me | solution 2 for GlobalTheory.FullRankOnto.blkEquiv_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:36:49.277582+00:00
-- url     : https://prove2.me/submissions/7536e549-73e0-4571-90d8-411179a7b88e

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaStdMaxParab
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjective
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.FullRankOnto
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
local notation "Yo" => GlobalTheory.FullRankCoinv.Y0 k n d
theorem solution (hnd : n ≤ d) (a : Fin (d - n)) : ((blkEquiv hnd (Sum.inl a) : Fin d) : ℕ) = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
