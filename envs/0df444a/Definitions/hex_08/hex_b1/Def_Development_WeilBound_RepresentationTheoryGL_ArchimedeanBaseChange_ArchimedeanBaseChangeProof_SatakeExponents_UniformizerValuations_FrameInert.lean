-- Prove2me | Definitions.hex_08.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameInert
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameInert
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T13:39:23.701982+00:00
-- url     : https://prove2.me/theorems/08b1ac8f-9dac-5d4a-89b4-400665f797ff
-- title:
--   Frame Inert
-- statement:
--   Definitions and structural lemmas for Frame Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameInert.lean

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.Inert
def InertPlaceEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (π : Submodule ℂ (UA E n → ℂ)), IsAutRepU π →
    ∀ Sec : Set (Pl E), IsSection Sec → ∀ X : Finset (Pl E), ∃ w ∈ Sec, w ∉ X ∧ ¬ IsSplitAt w ∧ IsUnramU π w
def WittEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (w : Pl E), ¬ IsSplitAt w →
    ∃ b : GLw n w, IsWitt n w b
def UnifEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ w : Pl E, ¬ IsSplitAt w →
    ∃ (ϖ : (w.adicCompletion E)ˣ) (q : ℕ), IsUnifAt ϖ ∧ IsUnramInv (ϖ : w.adicCompletion E) (cj w) q
def SatEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E), ¬ IsSplitAt w →
    ∀ (b : GLw n w) (ϖ : (w.adicCompletion E)ˣ) (q : ℕ), IsWitt n w b → IsUnifAt ϖ →
    IsUnramInv (ϖ : w.adicCompletion E) (cj w) q → ∀ σ : SmIrr (UL n w), IsAdmissible σ.ρ → fixed σ.ρ (KL n w) ≠ ⊥ →
      ∃ α : Fin (n / 2) → ℂˣ, SatUL b (ϖ : w.adicCompletion E) q σ α
def UnifOf : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ w : Pl E, ¬ IsSplitAt w →
    ∀ ϖ : (w.adicCompletion E)ˣ, IsUnifAt ϖ → ∃ q : ℕ, IsUnramInv (ϖ : w.adicCompletion E) (cj w) q
def SatUniq : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E), ¬ IsSplitAt w →
    ∀ (b b' : GLw n w) (ϖ ϖ' : (w.adicCompletion E)ˣ) (q q' : ℕ) (σ : SmIrr (UL n w)) (α α' : Fin (n / 2) → ℂˣ),
    IsWitt n w b → IsWitt n w b' → IsUnifAt ϖ → IsUnifAt ϖ' → IsUnramInv (ϖ : w.adicCompletion E) (cj w) q →
    IsUnramInv (ϖ' : w.adicCompletion E) (cj w) q' → SatUL b (ϖ : w.adicCompletion E) q σ α →
    SatUL b' (ϖ' : w.adicCompletion E) q' σ α' → GlobalTheory.LGrp.WeylConjU α α'
end PositivityTheory.Rg.BcB.F.Inert
end


