-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinStepC.reps_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:50.68332+00:00
-- url     : https://prove2.me/submissions/fe2057bd-5b3a-470c-a2e1-3684de2ccf6a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Theorems.hex_b4.hex_d1.Thm_GlobalTheory_CompanionTheory_RankinStepC_residue_eq_iff
import Theorems.hex_db.hex_5d.Thm_GlobalTheory_CompanionTheory_RankinStepC_reps_eq
import Theorems.hex_7e.hex_fd.Thm_GlobalTheory_CompanionTheory_RankinStepC_reps_rep
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
theorem _root_.solution {ϖ : Fˣ} {B : Finset F} (h : Reps ϖ B) : B.card = residueCard F := by
  classical
  have h2 : ∀ b ∈ B, b ∈ 𝒪[F] := by
    obtain ⟨-, h2, -⟩ := h
    exact h2
  unfold residueCard
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective
    (fun b : B => residue 𝒪[F] (⟨b.1, h2 b.1 b.2⟩ : 𝒪[F])) ⟨?_, ?_⟩)
  · rintro ⟨b, hb⟩ ⟨b', hb'⟩ e
    exact Subtype.ext (reps_eq h hb hb' ((residue_eq_iff _ _).1 e))
  · intro r
    obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨b, hb, hv⟩ := reps_rep h t.2
    exact ⟨⟨b, hb⟩, ((residue_eq_iff t ⟨b, h2 b hb⟩).2 hv).symm⟩
end GlobalTheory.CompanionTheory.RankinStepC
