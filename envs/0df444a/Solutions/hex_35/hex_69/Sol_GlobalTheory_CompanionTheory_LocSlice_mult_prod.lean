-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocSlice.mult_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:27:57.826305+00:00
-- url     : https://prove2.me/submissions/21ae7256-afbd-426b-a1e7-0a9edcb22afa

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_10.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralCompactLe
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open scoped ENNReal GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocSlice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.LocSlice
theorem _root_.solution {A : Set (GA E a)} {B : Set (GA E b)} {n₁ n₂ : ℕ} (h₁ : Mult A n₁) (h₂ : Mult B n₂)
    (x : H E a b) : {γ : ratH E a b | (γ : H E a b) * x ∈ A ×ˢ B}.encard ≤ ((n₁ * n₂ : ℕ) : ℕ∞) := by
  let φ : ratH E a b → (ratGL E a).range × (ratGL E b).range := fun γ =>
    (⟨γ.1.1, γ.2.choose.1, congrArg Prod.fst γ.2.choose_spec⟩,
      ⟨γ.1.2, γ.2.choose.2, congrArg Prod.snd γ.2.choose_spec⟩)
  have hφ : Function.Injective φ := fun u v h => Subtype.ext (Prod.ext
    (congrArg (fun z => (z.1 : GA E a)) h) (congrArg (fun z => (z.2 : GA E b)) h))
  calc {γ : ratH E a b | (γ : H E a b) * x ∈ A ×ˢ B}.encard
      = (φ '' {γ : ratH E a b | (γ : H E a b) * x ∈ A ×ˢ B}).encard := (hφ.encard_image _).symm
    _ ≤ ({γ : (ratGL E a).range | (γ : GA E a) * x.1 ∈ A} ×ˢ
          {γ : (ratGL E b).range | (γ : GA E b) * x.2 ∈ B}).encard := by
        refine Set.encard_le_encard ?_
        rintro _ ⟨γ, hγ, rfl⟩
        exact ⟨hγ.1, hγ.2⟩
    _ = {γ : (ratGL E a).range | (γ : GA E a) * x.1 ∈ A}.encard *
          {γ : (ratGL E b).range | (γ : GA E b) * x.2 ∈ B}.encard := Set.encard_prod
    _ ≤ (n₁ : ℕ∞) * n₂ := mul_le_mul' (h₁ _) (h₂ _)
    _ = _ := by push_cast; rfl
end GlobalTheory.CompanionTheory.LocSlice
