-- Prove2me | Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T17:07:48.054491+00:00
-- url     : https://prove2.me/theorems/cd3d0658-668b-5789-a8dd-f6658d5803a4
-- title:
--   Criterion Truncation
-- statement:
--   Definitions and structural lemmas for Criterion Truncation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalisationLadders/CriterionTruncation.lean

import Mathlib
import Definitions.hex_b2.hex_ac.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_TruncationHomExt
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_17.hex_16.Thm_CrystallineSemistableComparison_P_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory
namespace CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {d : ℕ}
namespace Cut
variable (E : Frame Φ (d + 1))
abbrev Φ1 : PDF R (Cut E) := Φ.res (U E)
def E1 : Frame (Φ1 E) d where
  D := ⟨E.D, 𝟙 E.D⟩
  ne Y := ⟨⟨Y.s, by rw [Category.id_comp]; exact E.τ_self 0 Y.s⟩⟩
  τ i {Y} σ σ' := E.τ i.succ σ.1 σ'.1
  mem i {Y} σ σ' := E.mem i.succ σ.1 σ'.1
  add i {Y} σ σ' σ'' := E.add i.succ σ.1 σ'.1 σ''.1
  nat i {Y Y'} σ σ' φ := E.nat i.succ σ.1 σ'.1 φ.1
  bij {Y} σ y hy := by
    have h0 : ∀ σ' : (⟨E.D, 𝟙 E.D⟩ : Cut E) ⟶ Y, E.τ 0 σ.1 σ'.1 = 0 := by
      intro σ'
      have a := σ.2
      have b := σ'.2
      simp only [Category.id_comp] at a b
      rw [E.add 0 _ Y.s, a, E.τ_swap, b, neg_zero, add_zero]
    obtain ⟨s', hs', hu⟩ := E.bij σ.1 (Fin.cons 0 y) (fun i => Fin.cases (Φ.J.S _).zero_mem hy i)
    refine ⟨⟨s', ?_⟩, fun i => by simpa using hs' i.succ, fun σ' h => Subtype.ext (hu σ'.1 fun i => ?_)⟩
    · change E.τ 0 (𝟙 E.D ≫ s') Y.s = 0
      have a := σ.2
      simp only [Category.id_comp] at a ⊢
      rw [E.add 0 _ σ.1, E.τ_swap, hs' 0, a]
      simp
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using h0 σ'
      · simpa using h i
variable {E} (Q : Poly Φ)
def Q1 : Poly (Φ1 E) where
  P Y := ⟨Q.P Y.T, Y.s ≫ Q.j Y.T⟩
  j Y := ⟨Q.j Y.T, E.τ_self 0 _⟩
  X Y := Q.X Y.T
  X_mem Y := Q.X_mem Y.T
  univ {Y Y'} φ x hx := by
    refine ⟨⟨Q.lift φ.1 x hx, ?_⟩, ⟨hom_ext (Q.lift_j φ.1 x hx), Q.lift_X φ.1 x hx⟩, fun ψ h => hom_ext ?_⟩
    · change E.τ 0 ((Y.s ≫ Q.j Y.T) ≫ Q.lift φ.1 x hx) Y'.s = 0
      rw [Category.assoc, Q.lift_j]
      exact φ.2
    · exact (Q.univ φ.1 x hx).unique ⟨congrArg Subtype.val h.1, h.2⟩ ⟨Q.lift_j φ.1 x hx, Q.lift_X φ.1 x hx⟩
  span Y z := Q.span Y.T z
def can (Y : Cut E) : (E1 E).D ⟶ Y := ⟨Y.s, by change E.τ 0 (𝟙 E.D ≫ Y.s) Y.s = 0; rw [Category.id_comp]; exact E.τ_self 0 Y.s⟩
end Cut
namespace Pt
variable {E : Frame Φ d}
def Sσ (σ : ∀ T : C, E.D ⟶ T) : C ⥤ Pt E where
  obj T := ⟨T, σ T⟩
  map f := f
def adjσ (σ : ∀ T : C, E.D ⟶ T) : Sσ σ ⊣ U E :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => Equiv.refl _
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }
end Pt
namespace Cut
variable {E : Frame Φ (d + 1)} (Q : Poly Φ)
abbrev Pσ (σ : ∀ T : C, E.D ⟶ T) : C ⥤ Cut E := Pt.Sσ σ ⋙ P0 Q
def adjPσ (σ : ∀ T : C, E.D ⟶ T) : Pσ Q σ ⊣ U E := (Pt.adjσ σ).comp (adj Q)
def jσ (σ : ∀ T : C, E.D ⟶ T) : 𝟭 C ⟶ Pσ Q σ ⋙ U E := Functor.whiskerLeft (Pt.Sσ σ) (jNat Q)
end Cut
end CrystallineSemistableComparison.Pb


