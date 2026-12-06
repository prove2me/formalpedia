-- Prove2me | Definitions.hex_80.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_CuspOrTwoAlt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_CuspOrTwoAlt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:11:54.653587+00:00
-- url     : https://prove2.me/theorems/8034b356-f761-5711-897d-03fce96622a7
-- title:
--   Cusp Or Two Alt
-- statement:
--   Definitions and structural lemmas for Cusp Or Two Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL1SpectralBounds/CuspOrTwoAlt.lean

import Definitions.hex_a8.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_GalStepOfHyp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
namespace UpperTheory.V.Z.Tf.GOne
def One {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (D : Pre E n) (π : CuspSub E n) : Prop :=
  D.c = 1 ∧ ∀ i, ∃ e : D.N i = n, e ▸ D.V i = π.V
def CuspOrTwo : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ), 1 ≤ N →
  ∀ V : Submodule ℂ (Sm E N), IsDiscrete V → ∀ τ, RegInt V τ →
    (∃ P : CuspSub E N, P.V = V) ∨ ∃ (a d : ℕ) (P : CuspSub E a), 1 ≤ a ∧ 2 ≤ d ∧ P.IsUnitary ∧ IsNormalised P ∧ AscEmb V P d
def NotTwo : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N a d : ℕ) (V : Submodule ℂ (Sm E N))
  (P : CuspSub E a) (π : CuspSub E N), 1 ≤ a → 2 ≤ d → IsDiscrete V → AscEmb V P d →
  ¬ ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ (σ : SmIrr (GL (Fin N) (w.adicCompletion E))) (B : Multiset ℂˣ),
    IsLocCompGL V w σ ∧ GlobalTheory.LFun.HasSatGL w σ.ρ B ∧ (CG.mk π).HasSat w B
def CsdDisc : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ π : CuspSub E n,
  GlobalTheory.ContraPair.DualIsConj π → IsDiscrete π.V
def OnePre : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ π : CuspSub E n,
  (CG.mk π).IsRegAlg → IsDiscrete π.V → ∃ D : Pre E n, One D π ∧ D.Reg
def OneSat : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (π : CuspSub E n) (D : Pre E n),
  One D π → ∀ w B, (CG.mk π).HasSat w B ↔ D.Sat w B
def CsdSat : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ π : CuspSub E n,
  GlobalTheory.ContraPair.DualIsConj π → ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ B, (CG.mk π).HasSat w B ∧
    ∀ u, ConjPl w u → (CG.mk π).HasSat u (B.map (·⁻¹))
def OnlyOne : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (π : CuspSub E n)
  (D D' : Pre E n) (e : Fin D.c ≃ Fin D'.c), D.Reg → One D' π → (∀ i w, D.cls i w = D'.cls (e i) w) → One D π
end UpperTheory.V.Z.Tf.GOne
end


