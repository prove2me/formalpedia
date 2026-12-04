-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.Bruhat.bruhatTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:38.869244+00:00
-- url     : https://prove2.me/submissions/6450f04a-5d91-4b91-8de8-2e39297504f2

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_d6.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatDecompositionTwoBlocks
import Theorems.hex_7e.hex_df.Thm_GlobalTheory_CompanionTheory_TyFin_Bruhat_bruhat_parab_parab
import Theorems.hex_dc.hex_ac.Thm_GlobalTheory_CompanionTheory_TyFin_Bruhat_bruhat_parab_uni

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin Formalism.IrreducibleCountingLemmas.TYPES GroundTheory.Automorphic
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.Bruhat
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TyFin.Bruhat
theorem _root_.solution : ReciprocityTheory.Ty.Fin.St.BruhatTwo :=
  fun _ _ _ _ _ => ⟨fun _ _ b b' g => bruhat_parab_parab b b' g,
    fun _ b g => bruhat_parab_uni b g⟩
end GlobalTheory.CompanionTheory.TyFin.Bruhat
