-- Prove2me | solution 1 for GlobalTheory.LamRowCong.fIdx_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T14:36:22.914482+00:00
-- url     : https://prove2.me/submissions/1f2e540d-cd80-4f1c-b419-a8cbe8e5a819

import Mathlib
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedK1BlockDecomposition
import Definitions.hex_d7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowCharacterIdAddQSmulLatticePreservingEqOne
import Theorems.hex_0e.hex_e7.Thm_PI_OneCosetSharp_W_C2_fIdx_lt
import Theorems.hex_37.hex_88.Thm_PI_TwistedEisensteinNonvanishing_W_fIdx_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.LamRowCong
open GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
theorem solution {k₀ c n p : ℕ} (hk : k₀ ≤ n) (hp : p < n + c) : LocE.fIdx k₀ c n p < n + c := by
  unfold LocE.fIdx
  split_ifs <;> omega
