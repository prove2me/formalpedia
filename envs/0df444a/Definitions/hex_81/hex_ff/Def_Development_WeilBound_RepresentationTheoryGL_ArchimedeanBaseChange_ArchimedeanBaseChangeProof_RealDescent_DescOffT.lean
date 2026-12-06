-- Prove2me | Definitions.hex_81.hex_ff.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_DescOffT
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_DescOffT
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:17:52.807745+00:00
-- url     : https://prove2.me/theorems/81ffe721-932c-54e5-9d56-78bd1856c8f6
-- title:
--   Desc Off T
-- statement:
--   Definitions and structural lemmas for Desc Off T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/DescOffT.lean

import Definitions.hex_50.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_ArchBaseChangeOfHyp
import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_87.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_FieldNOf
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.Desc
open PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def ExtExp (σ : Submodule ℂ (UA E n → ℂ)) (w : Pl E) (b : GLw n w) (ϖ : (w.adicCompletion E)ˣ) (β : Fin (n / 2) → ℂˣ) : Prop :=
  ∃ τ : SmIrr (UL n w), IsCompU σ w τ ∧ ∃ y ∈ fixed τ.ρ (iwU n w b), y ≠ 0 ∧ ∀ l : Fin (n / 2) → ℤ, Cone l →
    levOp τ.ρ (KL n w) (iwU n w b) (fU n w b ϖ l) LinearMap.id y =
      ((((iwU n w b).relIndex (KL n w) : ℕ) : ℂ)⁻¹ * dlt n w l * pw β l) • y
def IsExtOf (π : CuspSub E n) (w : Pl E) (β : Fin (n / 2) → ℂˣ) : Prop :=
  (∀ i j : Fin (n / 2), i ≤ j → ‖(β j : ℂ)‖ ≤ ‖(β i : ℂ)‖) ∧ (∀ i, 1 ≤ ‖(β i : ℂ)‖) ∧
    ∃ B, (CG.mk π).HasSat w B ∧ ∀ α : Fin (n / 2) → ℂˣ, GlobalTheory.LGrp.bcParam n α = B → GlobalTheory.LGrp.WeylConjU α β
def DescOffT : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, 1 ≤ n → ∀ π : CuspSub E n,
  (CG.mk π).IsRegAlg → GlobalTheory.ContraPair.DualIsConj π → (∀ w, ¬ IsSplitAt w → ∃ B, (CG.mk π).HasSat w B) →
  ∀ Z : Finset (Pl E), ∃ T : Finset (Pl E), Disjoint T Z ∧ (∀ w ∈ T, ¬ IsSplitAt w) ∧
    ∃ σ : Submodule ℂ (UA E n → ℂ), IsAutRepU σ ∧
      (∀ φ : E →+* ℂ, ∃ lam, HasWeightAt σ φ lam ∧ π.HasInfChar φ (infOfWeight lam)) ∧
      (∀ w, IsSplitAt w → ∀ τ, π.IsLocComp w τ → Comp σ w τ) ∧
      (∀ w, ¬ IsSplitAt w → w ∉ T → IsUnramU σ w) ∧
      ∀ w ∈ T, ∀ (b : GLw n w) (ϖ : (w.adicCompletion E)ˣ), IsWitt n w b → IsUnifAt ϖ → ∃ β, IsExtOf π w β ∧ ExtExp σ w b ϖ β
def RunExpT : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, 1 ≤ n →
  ∀ σ : Submodule ℂ (UA E n → ℂ), IsAutRepU σ → ∀ (T : Finset (Pl E)) (β : ∀ w : Pl E, Fin (n / 2) → ℂˣ)
    (b : ∀ w : Pl E, GLw n w) (ϖ : ∀ w : Pl E, (w.adicCompletion E)ˣ), (∀ w ∈ T, ¬ IsSplitAt w ∧ IsWitt n w (b w) ∧
      IsUnifAt (ϖ w) ∧ (∀ i j : Fin (n / 2), i ≤ j → ‖(β w j : ℂ)‖ ≤ ‖(β w i : ℂ)‖) ∧ (∀ i, 1 ≤ ‖(β w i : ℂ)‖) ∧
      ExtExp σ w (b w) (ϖ w) (β w)) →
    ∃ D : Pre E n, PositivityTheory.Rg.BcB.One.Base σ D ∧ (∀ w, IsSplitAt w → D.SplitAt σ w) ∧ D.ThetaStable ∧
      (∀ w ∈ T, ∀ α, GlobalTheory.LGrp.WeylConjU α (β w) → D.Sat w (GlobalTheory.LGrp.bcParam n α)) ∧
      ∀ w, ¬ IsSplitAt w → w ∉ T → IsUnramU σ w → PositivityTheory.Rg.BcB.One.InertAt σ D w
end PositivityTheory.Rg.BcB.Desc
end


