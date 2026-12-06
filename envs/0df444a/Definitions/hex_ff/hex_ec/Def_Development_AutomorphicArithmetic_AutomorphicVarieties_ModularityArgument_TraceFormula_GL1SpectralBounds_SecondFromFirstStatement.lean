-- Prove2me | Definitions.hex_ff.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_SecondFromFirstStatement
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_SecondFromFirstStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T23:03:13.256579+00:00
-- url     : https://prove2.me/theorems/ffec50d7-6308-5ae5-90d5-113e65f4f95c
-- title:
--   Second From First Statement
-- statement:
--   Definitions and structural lemmas for Second From First Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL1SpectralBounds/SecondFromFirstStatement.lean

import Definitions.hex_80.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_CuspOrTwoAlt
import Definitions.hex_e2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_IntegralityGoodReduction
import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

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
def Temp {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (π : CG E n) : Prop :=
  ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ B, π.HasSat w B ∧ ∀ z ∈ B, ‖(z : ℂ)‖ = 1
def TempOf : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ π : CuspSub E n,
  (CG.mk π).IsRegAlg → GlobalTheory.ContraPair.DualIsConj π → Temp (CG.mk π)
def UnitOf : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ π : CuspSub E n,
  GlobalTheory.ContraPair.DualIsConj π → (CG.mk π).IsUnitary
def Thin : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
  (Summable fun w : {w : HeightOneSpectrum (𝓞 E) // ¬ IsSplitAt w} => ((Ideal.absNorm w.1.asIdeal : ℕ) : ℝ)⁻¹) ∧
    {w : HeightOneSpectrum (𝓞 E) | IsSplitAt w}.Infinite
def SplitCore : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ π : CG E n, π.IsUnitary → Temp π →
  ∀ (J : Type) [Fintype J] (a : J → ℕ) (P : ∀ j, CG E (a j)), (∀ j, 1 ≤ a j) → (∀ j, (P j).IsUnitary) →
    (∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, IsSplitAt w →
      ∃ b : J → Multiset ℂˣ, (∀ j, (P j).HasSat w (b j)) ∧ π.HasSat w (∑ j, b j)) →
    ∃ j, (⟨a j, P j⟩ : Σ m, CG E m) = ⟨n, π⟩
def StrSat : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N a d : ℕ) (V : Submodule ℂ (Sm E N))
  (P : CuspSub E a) (σ : ∀ w : HeightOneSpectrum (𝓞 E), SmIrr (GL (Fin N) (w.adicCompletion E))), 1 ≤ N → IsDiscrete V →
  P.IsUnitary → IsNormalised P → AscEmb V P d → (∀ w, IsLocCompGL V w (σ w)) →
  ∀ ν : Fin d → Formalism.L2.Host.HChar E, (∀ k, (ν k).IsAbsPow (spehExp d k)) →
  ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ b : Fin d → Multiset ℂˣ,
    (∀ k, (CG.mk (P.twist (ν k))).HasSat w (b k)) ∧ GlobalTheory.LGrp.IsSpherical (σ w).ρ (GlobalTheory.LFun.KGL w N) ∧
      GlobalTheory.LFun.HasSatGL w (σ w).ρ (∑ k, b k)
def SplitAll : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ π : CuspSub E n,
  (CG.mk π).IsUnitary → Temp (CG.mk π) → ∀ D : Pre E n, D.Reg →
    (∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, IsSplitAt w → ∃ B, D.Sat w B ∧ (CG.mk π).HasSat w B) →
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ B, D.Sat w B ∧ (CG.mk π).HasSat w B
end UpperTheory.V.Z.Tf.GOne
end


