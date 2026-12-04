-- Prove2me | solution 1 for GlobalTheory.RowTypeInv.fPos_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:52:02.756356+00:00
-- url     : https://prove2.me/submissions/a50c9086-91d3-466b-ab18-024a4a4df7eb

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
open GlobalTheory.RowTypeInv
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
theorem solution (k₀ n l : ℕ) (hl : l < n) : fPos k₀ 0 n l = l := by
  unfold fPos
  split_ifs <;> omega
