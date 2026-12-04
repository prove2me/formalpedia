-- Prove2me | solution 1 for GlobalTheory.RowTypeInv.intAt_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:30:11.866428+00:00
-- url     : https://prove2.me/submissions/704ae4a7-d908-4a45-a20b-2abdc8458936

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Theorems.hex_26.hex_d8.Thm_GlobalTheory_RowTypeInv_mem_lamY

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
variable {P q} {k₀ r t n : ℕ} {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)}
namespace GlobalTheory.RowTypeInv
theorem _root_.solution (hg : g ∈ JG P q k₀ r t n 0) (p p' : ℕ) : IntAt P (ent g.toLinearMap p p') := by
  have h1 : eN E (n + 0) p' ∈ lamY P q n 0 fun i => i + 1 := by
    rw [mem_lamY]
    intro l
    unfold eN
    split_ifs
    exacts [intAt_one P, intAt_zero P]
  have h2 := (mem_lamY P q n _ _).1 ((hg.1 _).2 h1)
  unfold ent atN
  split_ifs
  exacts [h2 _, intAt_zero P]
end GlobalTheory.RowTypeInv
