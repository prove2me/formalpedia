-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PairMult.Asm.mem_down
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:23:46.578859+00:00
-- url     : https://prove2.me/submissions/ac2f6ca8-e109-4324-81f7-cf83ba569290

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_fb.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SumOfLevelSizesEqStatement
import Definitions.hex_18.hex_66.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSumStatement
import Definitions.hex_2a.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FreeAlgebraActionOnSubquotientStatement
import Definitions.hex_73.hex_53.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisSide
import Definitions.hex_ca.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarOnWeightSpace
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.Asm
open Formalism.REAL (GlRel qdet)
open GlobalTheory.CompanionTheory.PairMult
open GlobalTheory.CompanionTheory.RgCOBlock (sz shift fb)
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
variable {n : ℕ}
theorem solution {S : Finset (Fin n)} (hS : ∀ a b, b ≤ a → a ∈ S → b ∈ S) (a : Fin n) :
    a ∈ S ↔ (a : ℕ) < S.card := by 
  constructor
  · intro ha
    have hsub : Finset.Iic a ⊆ S := fun b hb => hS a b (Finset.mem_Iic.mp hb) ha
    have hcard : (Finset.Iic a).card ≤ S.card := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hlt
    by_contra ha
    have hsub : S ⊆ Finset.Iio a := by
      intro b hb
      rw [Finset.mem_Iio]
      by_contra hge
      exact ha (hS b a (not_lt.mp hge) hb)
    have hcard : S.card ≤ (Finset.Iio a).card := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega
