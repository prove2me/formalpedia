-- Prove2me | Definitions.hex_de.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_SFunOf
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_SFunOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:01:57.959138+00:00
-- url     : https://prove2.me/theorems/dec296f1-01bf-576f-884a-3d6291611823
-- title:
--   SFun Of
-- statement:
--   Definitions and structural lemmas for SFun Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaCellCovers/SFunOf.lean

import Definitions.hex_c8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
import Definitions.hex_47.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_VecClose
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E
open scoped ENNReal
namespace PositivityTheory.Rg.BcB.E1
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
def lInt {ι : Type} [Fintype ι] (D : Dom E a b) (k₁ k₂ : H E a b → ι → Hs (ι := ι) D) (τ : ℝ)
    (U : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (x : H E a b) : ℂ :=
  chiT τ x.1 * chiT τ x.2 * ∑ i, inner ℂ (k₁ x i) (U (k₂ x i))
structure IsVecs {ι : Type} [Fintype ι] (D : Dom E a b) (Φ₁ Φ₂ : Matrix ι ι (H E a b → ℂ))
    (T₁ T₂ : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (M : Matrix ι ι ℂ) (k₁ k₂ : H E a b → ι → Hs (ι := ι) D) : Prop where
  cont : ∀ i, Continuous (fun x => k₁ x i) ∧ Continuous fun x => k₂ x i
  rep₁ : ∀ x i (u : Hs (ι := ι) D), inner ℂ (k₁ x i) u = ∑ j, ∫ y, kerH (Φ₁ i j) x y * (u j : H E a b → ℂ) y ∂D.ν
  rep₂ : ∀ x i (u : Hs (ι := ι) D), inner ℂ u (k₂ x i) =
    ∑ j, ∑ l, ∫ y, starRingEnd ℂ ((u j : H E a b → ℂ) y) * kerH (Φ₂ j l) y (th x) * M l i ∂D.ν
  norm : ∃ (C : ℝ≥0∞) (Ω : Set (H E a b)), C ≠ ⊤ ∧ IsCompact Ω ∧ ∀ x i,
    ‖k₁ x i‖ₑ ^ 2 ≤ C * cnt (ratH E a b) Ω x ∧ ‖k₂ x i‖ₑ ^ 2 ≤ C * cnt (ratH E a b) Ω x
  diag : ∀ (U : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (Φ : Matrix ι ι (H E a b → ℂ)), IsTestM Φ → IsROp D Φ (T₁ * U * T₂) →
    ∀ x, kerTw2 (fun y => ∑ i, ∑ j, Φ i j y * M j i) x x = ∑ i, inner ℂ (k₁ x i) (U (k₂ x i))
def VecsEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (D : Dom E a b) (ι : Type) [Fintype ι]
  (Φ₁ Φ₂ : Matrix ι ι (H E a b → ℂ)) (T₁ T₂ : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (M : Matrix ι ι ℂ),
  IsTestM Φ₁ → IsTestM Φ₂ → IsROp D Φ₁ T₁ → IsROp D Φ₂ T₂ → ∃ k₁ k₂, IsVecs D Φ₁ Φ₂ T₁ T₂ M k₁ k₂
def LBound : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (D : Dom E a b) (ι : Type) [Fintype ι]
  (k₁ k₂ : H E a b → ι → Hs (ι := ι) D) (C₀ : ℝ≥0∞) (Ω : Set (H E a b)),
  (∀ i, Continuous (fun x => k₁ x i) ∧ Continuous fun x => k₂ x i) → C₀ ≠ ⊤ → IsCompact Ω →
  (∀ x i, ‖k₁ x i‖ₑ ^ 2 ≤ C₀ * cnt (ratH E a b) Ω x ∧ ‖k₂ x i‖ₑ ^ 2 ≤ C₀ * cnt (ratH E a b) Ω x) →
  ∃ (C : ℝ) (N : ℕ), ∀ τ : ℝ, 0 ≤ τ → ∀ U : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D,
    Integrable (lInt D k₁ k₂ τ U) D.ν ∧ ∫ x, ‖lInt D k₁ k₂ τ U x‖ ∂D.ν ≤ C * (1 + τ) ^ N * ‖U‖
def SFun : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (D : Dom E a b) (ι : Type) [Fintype ι]
  (Φ₁ Φ₂ : Matrix ι ι (H E a b → ℂ)) (T₁ T₂ : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (M : Matrix ι ι ℂ),
  IsTestM Φ₁ → IsTestM Φ₂ → IsROp D Φ₁ T₁ → IsROp D Φ₂ T₂ → ∃ k₁ k₂, IsVecs D Φ₁ Φ₂ T₁ T₂ M k₁ k₂ ∧
    ∃ (C : ℝ) (N : ℕ), ∀ τ : ℝ, 0 ≤ τ → ∀ U : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D,
      Integrable (lInt D k₁ k₂ τ U) D.ν ∧ ‖∫ x, lInt D k₁ k₂ τ U x ∂D.ν‖ ≤ C * (1 + τ) ^ N * ‖U‖ ∧
      ∀ Φ : Matrix ι ι (H E a b → ℂ), IsTestM Φ → IsROp D Φ (T₁ * U * T₂) →
        ∫ x, chiT τ x.1 * chiT τ x.2 * kerTw2 (fun y => ∑ i, ∑ j, Φ i j y * M j i) x x ∂D.ν = ∫ x, lInt D k₁ k₂ τ U x ∂D.ν
end PositivityTheory.Rg.BcB.E1
end


