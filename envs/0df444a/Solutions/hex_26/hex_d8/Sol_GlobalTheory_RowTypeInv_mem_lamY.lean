-- Prove2me | solution 1 for GlobalTheory.RowTypeInv.mem_lamY
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:15:24.438183+00:00
-- url     : https://prove2.me/submissions/c7785b75-b502-47ba-9a43-29a607cea243

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Theorems.hex_f6.hex_bb.Thm_GlobalTheory_RowTypeInv_mem_sclLat
import Theorems.hex_d3.hex_4b.Thm_GlobalTheory_RowTypeInv_scE_lt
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
theorem solution (n : ℕ) (ex : ℕ → ℕ) (v : Sp E (n + 0)) :
    v ∈ lamY P q n 0 ex ↔ ∀ l : Fin (n + 0), IntAt P (v l) := by
  unfold lamY
  rw [mem_sclLat]
  refine forall_congr' fun l => ?_
  rw [scE_lt n ex l.1 l.2]
  simp
