-- Prove2me | Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:19:20.393715+00:00
-- url     : https://prove2.me/theorems/417ee61a-5774-5692-8e9f-ff3ffe50e496
-- title:
--   Local Density Ratio Formula
-- statement:
--   Definitions and structural lemmas for Local Density Ratio Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
namespace GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
section Core
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF
def Ge (v : HeightOneSpectrum (𝓞 F)) (i : ℕ) (s : Fv F v) : Prop :=
  s ≠ 0 ∧ Valued.v s ≤ ((Multiplicative.ofAdd (-(i : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
def Good (w : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ) : Prop :=
  ∀ v, (∀ s s', Valued.v s = Valued.v s' → w v s = w v s') ∧ (∀ s, Valued.v s = 1 → w v s = 1) ∧ (∀ s, 0 ≤ w v s) ∧
    ∀ s, w v s ≤ rv v 1 s
abbrev Off (S : Finset (HeightOneSpectrum (𝓞 F))) := {v : HeightOneSpectrum (𝓞 F) // v ∉ S}
def rest (S : Finset (HeightOneSpectrum (𝓞 F))) (G : Ainf F → ℝ) (g w : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ)
    (x₀ : Off S) (a : (AF F)ˣ) : ℝ :=
  G (a : AF F).1 * (∏ v ∈ S, g v ((a : AF F).2 v)) * ∏ᶠ (x : Off S) (_ : x ≠ x₀), w x.1 ((a : AF F).2 x.1)
abbrev emb (v : HeightOneSpectrum (𝓞 F)) (u : (Fv F v)ˣ) : (AF F)ˣ := IdeleGroup.finiteEmbedding v u
section Step
variable {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g w W : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
end Step
section Limit
variable {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
  {e : HeightOneSpectrum (𝓞 F) → ℝ}
open Classical in

def wT (e : HeightOneSpectrum (𝓞 F) → ℝ) (S : Finset (HeightOneSpectrum (𝓞 F))) (T : Finset (Off S))
    (v : HeightOneSpectrum (𝓞 F)) : Fv F v → ℝ :=
  if ∃ hv : v ∉ S, (⟨v, hv⟩ : Off S) ∈ T then rv v (e v) else rv v 0
end Limit
end Core
end GlobalTheory.CompanionTheory.RatioBase
end


