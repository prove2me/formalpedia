-- Prove2me | Definitions.hex_5b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TopMinorAndGramNumberLeMajorantLengths
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TopMinorAndGramNumberLeMajorantLengths
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:18:38.725535+00:00
-- url     : https://prove2.me/theorems/5b719d56-e8db-55e6-8ff3-c0712aae87e0
-- title:
--   Top Minor And Gram Number Le Majorant Lengths
-- statement:
--   Definitions and structural lemmas for Top Minor And Gram Number Le Majorant Lengths, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TopMinorAndGramNumberLeMajorantLengths.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_bf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramSchmidtLengths
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Theorems.hex_d0.hex_bf.Thm_GlobalTheory_Amp_GramFlag_eucl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.YBound
open GlobalTheory.Amp.GramFlag (eucl_eq)
def formE {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) →ₗ⋆[ℂ] ℂ :=
  (innerₛₗ ℂ).flip ∘ₗ Matrix.toEuclideanLin H
end GlobalTheory.Amp.YBound


