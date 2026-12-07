-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinStepC.reps_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:00.146232+00:00
-- url     : https://prove2.me/submissions/a0b615a7-91f4-46b3-ad72-c6e4cfcbf8ab

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Theorems.hex_94.hex_5c.Thm_GlobalTheory_CompanionTheory_RankinStepC_mem_inv_mul
import Theorems.hex_b4.hex_d1.Thm_GlobalTheory_CompanionTheory_RankinStepC_residue_eq_iff
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_ca.hex_92.Thm_GroundTheory_LocalField_residueCard_pos_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff uniformizer irreducible_uniformizer)
open ValuativeRel IsLocalRing
open scoped ValuativeRel
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinStepC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinStepC
theorem _root_.solution : ∃ (ϖ : Fˣ) (B : Finset F), Reps ϖ B := by
  classical
  have hfin : Finite (ResidueField 𝒪[F]) :=
    Nat.finite_of_card_ne_zero (Nat.cast_pos.1 (residueCard_pos_real (K := F))).ne'
  have := Fintype.ofFinite (ResidueField 𝒪[F])
  have hs := IsLocalRing.residue_surjective (R := 𝒪[F])
  let s := Function.surjInv hs
  have hu : ord ((unifUnit F : Fˣ) : F) = 1 := ord_unifUnit
  refine ⟨unifUnit F, Finset.univ.image (fun r => (s r : F)), ?_⟩
  unfold Ad3.R.Reps
  refine ⟨hu, ?_, ?_⟩
  · intro b hb
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hb
    exact (s r).2
  · intro x hx
    let xo : 𝒪[F] := ⟨x, hx⟩
    refine ⟨(s (residue 𝒪[F] xo) : F), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
    · rw [mem_inv_mul hu]
      exact (residue_eq_iff xo _).1 (Function.surjInv_eq hs _).symm
    · rintro b ⟨hb, hb'⟩
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hb
      rw [mem_inv_mul hu] at hb'
      have := (residue_eq_iff xo (s r)).2 hb'
      rw [Function.surjInv_eq hs] at this
      rw [this]
end GlobalTheory.CompanionTheory.RankinStepC
