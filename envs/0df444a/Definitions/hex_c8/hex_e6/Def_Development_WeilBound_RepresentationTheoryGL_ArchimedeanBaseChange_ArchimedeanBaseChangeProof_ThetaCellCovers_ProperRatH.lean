-- Prove2me | Definitions.hex_c8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T13:57:56.353451+00:00
-- url     : https://prove2.me/theorems/c8e66d7a-e25b-5890-a2d6-3033b0c061fc
-- title:
--   Proper Rat H
-- statement:
--   Definitions and structural lemmas for Proper Rat H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaCellCovers/ProperRatH.lean

import Definitions.hex_79.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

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
open scoped ENNReal Pointwise
namespace PositivityTheory.Rg.BcB.E1
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
theorem proper_ratH (h : RatProper) (C : Set (H E a b)) (hC : IsCompact C) : {γ : ratH E a b | (γ : H E a b) ∈ C}.Finite := by
  have h1 := (h E a).2.2 _ (hC.image continuous_fst)
  have h2 := (h E b).2.2 _ (hC.image continuous_snd)
  refine ((h1.prod h2).image ((ratGL E a).prodMap (ratGL E b)).rangeRestrict).subset ?_
  rintro ⟨_, γ, rfl⟩ hγ
  exact ⟨γ, ⟨⟨_, hγ, rfl⟩, ⟨_, hγ, rfl⟩⟩, rfl⟩
def ctx (h : RatProper) (D : Dom E a b) : Ctx :=
  haveI := CuspidalL2GL.t2Space_GA E a
  haveI := CuspidalL2GL.t2Space_GA E b
  haveI := CuspidalL2GL.locallyCompactSpace_GA E a
  haveI := CuspidalL2GL.locallyCompactSpace_GA E b
  haveI := CuspidalL2GL.secondCountableTopology_GA E a
  haveI := CuspidalL2GL.secondCountableTopology_GA E b
  haveI := (h E a).2.1
  haveI := (h E b).2.1
  haveI := D.haar.1
  haveI := D.haar.2.2.1
  haveI := D.haar.2.2.2
  { G := H E a b
    ms := borelH E a b
    bs := ⟨rfl⟩
    μ := D.μ
    haar := {}
    Γ := ratH E a b
    cn := (((ratGL E a).prodMap (ratGL E b)).rangeRestrict_surjective).countable
    proper := proper_ratH h
    F := D.F
    fd := D.fd }
def th (x : H E a b) : H E a b := (thetaA E a x.1, thetaA E b x.2)
def CntPair : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ),
  (∀ (Ω : Set (H E a b)) x, cnt (ratH E a b) Ω (th x) = cnt (ratH E a b) (th '' Ω) x) ∧
  Continuous (th : H E a b → H E a b) ∧ ∀ (φ : H E a b → ℂ) x y, kerTw2 φ x y = kerH φ x (th y)
def WtCount : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (D : Dom E a b) (Ω : Set (H E a b)),
  IsCompact Ω → ∀ M : ℕ, 2 * (a + b) ≤ M →
    ∫⁻ x, ENNReal.ofReal (wt x ^ (-(2 * M : ℤ))) * cnt (ratH E a b) Ω x ∂D.ν ≠ ⊤
def CutCount : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (D : Dom E a b) (Ω : Set (H E a b)),
  IsCompact Ω → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ →
    ∫⁻ x, (cutSet E a τ ×ˢ cutSet E b τ).indicator (cnt (ratH E a b) Ω) x ∂D.ν ≤ ENNReal.ofReal (C * (1 + τ) ^ N)
def WtDiag : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (D : Dom E a b) (φ : H E a b → ℂ),
  IsTestH φ → ∀ M : ℕ, 2 * (a + b) ≤ M → ∫⁻ x, ENNReal.ofReal (wt x ^ (-(2 * M : ℤ))) * ‖kerH φ x x‖ₑ ∂D.ν < ⊤
def SB : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (D : Dom E a b) (ι : Type) [Fintype ι]
  (Φ₁ Φ₂ : Matrix ι ι (H E a b → ℂ)) (T₁ T₂ : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (M : Matrix ι ι ℂ),
  IsTestM Φ₁ → IsTestM Φ₂ → IsROp D Φ₁ T₁ → IsROp D Φ₂ T₂ → ∃ (C : ℝ) (N : ℕ), ∀ (τ : ℝ)
    (U : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (Φ : Matrix ι ι (H E a b → ℂ)), 0 ≤ τ → IsTestM Φ →
    IsROp D Φ (T₁ * U * T₂) →
    ‖∫ x, chiT τ x.1 * chiT τ x.2 * kerTw2 (fun y => ∑ i, ∑ j, Φ i j y * M j i) x x ∂D.ν‖ ≤ C * (1 + τ) ^ N * ‖U‖
def ProdDom : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ)
  [MeasurableSpace (GA E a)] [BorelSpace (GA E a)] [MeasurableSpace (GA E b)] [BorelSpace (GA E b)]
  (μ₁ : Measure (GA E a)) [μ₁.IsHaarMeasure] (μ₂ : Measure (GA E b)) [μ₂.IsHaarMeasure] (F₁ : Set (GA E a))
  (F₂ : Set (GA E b)), IsFundamentalDomain (ratGL E a).range F₁ μ₁ → IsFundamentalDomain (ratGL E b).range F₂ μ₂ →
  ∃ D : Dom E a b, D.F = F₁ ×ˢ F₂ ∧ ∀ f : GA E a × GA E b → ℂ,
    ∫ x, f x ∂D.ν = @integral _ _ _ _ Prod.instMeasurableSpace ((μ₁.prod μ₂).restrict (F₁ ×ˢ F₂)) f
end PositivityTheory.Rg.BcB.E1
end


