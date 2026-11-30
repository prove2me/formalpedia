-- Prove2me | solution 1 for GlobalTheory.ExportCompare.partA_of_partAT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:51:27.412217+00:00
-- url     : https://prove2.me/submissions/29a5484f-6cff-47e4-9f43-d0ae37c67f3a

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Theorems.hex_52.hex_43.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_mem_SigG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (bkP : BKPh X)
namespace GlobalTheory.ExportCompare
theorem _root_.solution {i : X.Tw} {Q : Finset (PlE D.host)} {k' : ℕ} {ψ' : X.RCG i Q →* (X.Ok i k')ˣ} {eps' : ℝ}
    (h : partAT bkP i Q k' ψ' eps') : partA bkP i Q k' ψ' eps' := by
  obtain ⟨e, h0, h1, h2⟩ := h
  have hi : (0 : ℝ) ≤ (nu X i : ℝ) := Nat.cast_nonneg _
  refine (Finset.sum_le_sum fun s hs => h2 s ((mem_SigG bkP i s).1 hs)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => add_nonneg hi (h0 s)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
end GlobalTheory.ExportCompare
