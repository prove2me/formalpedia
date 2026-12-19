-- Prove2me | Definitions.hex_d2.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_Blo
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_Blo
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:50:19.436484+00:00
-- url     : https://prove2.me/theorems/d2ee00f2-79b2-56da-8e76-65026bcfd9b7
-- title:
--   Blo
-- statement:
--   Definitions and structural lemmas for Blo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/Blo.lean

import Definitions.hex_f5.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatDatum
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace UpperTheory.ConvolutionTheory.BW.Dat
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)} {n : ℕ}
def On (d : Dat S n) (Λ : (E →+* ℂ) → Multiset ℂ) (t : Pl E → Multiset ℂ) : Prop :=
  ∃ z, Λ = msOf (d.ptL z) ∧ ∀ w ∉ S, t w = d.ptS z w
def blo : {n : ℕ} → (d : Dat S n) → Fin d.len → Σ r, Blo S r
  | _, nil => fun j => j.elim0
  | _, cons b d => fun j => Fin.cases (motive := fun _ => Σ r, Blo S r) ⟨_, b⟩ d.blo (j : Fin (d.len + 1))
end UpperTheory.ConvolutionTheory.BW.Dat


