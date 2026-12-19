-- Prove2me | Definitions.hex_a9.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_CmbPiA
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_CmbPiA
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:43:25.165664+00:00
-- url     : https://prove2.me/theorems/a94ff69c-4a09-5fb7-849f-e203668646af
-- title:
--   Cmb Pi A
-- statement:
--   Definitions and structural lemmas for Cmb Pi A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/CmbPiA.lean

import Definitions.hex_67.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_SphComm2
import Definitions.hex_97.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_StableBlockGA
import Definitions.hex_8a.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_Places
import Definitions.hex_f4.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_VcStHolds
import Definitions.hex_c3.hex_c2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_PositionTest
import Definitions.hex_d1.hex_b6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_LocAlg
import Definitions.hex_fa.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_EntEmpty
import Definitions.hex_0a.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_ImportsAlt
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_61.hex_ea.Thm_GlobalTheory_FiltrationEquivalenceRelation_blk
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
namespace UpperTheory.Zero.ConvolutionTheory.EB
attribute [local instance] borelG borelF borelA borelH
def CmbPiA : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ n : ℕ, 1 ≤ n →
  ∀ (l₁ : InfinitePlace E → DomWeight n) (l₂ : InfinitePlace E → DomWeight 0) (D : Dom E n 0) (A : Ar l₁ l₂ D)
    (u₁ : GL (Fin n) E) (u₂ : GL (Fin 0) E), IsTransl u₁ → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ π : CuspSub E n, (CG.mk π).IsRegAlg → GlobalTheory.ContraPair.DualIsConj π → (∀ v, π.HasInfChar v.embedding (infOfWeight (l₁ v))) →
    ∀ S : Set (Pl E), IsSection S →
    ∀ Z : Finset (Pl E), SplitIn S Z → ∀ (B : Pl E → Multiset ℂˣ) (τ : ∀ w : Pl E, SmIrr (GLw n w)),
    (∀ w, Off Z w → (CG.mk π).HasSat w (B w)) → (∀ w ∈ Z, π.IsLocComp w (τ w)) → ∃ c : ℂ, ‖c‖ = c₀ ∧
    ∀ (L : Lv n 0 Z) φ T (e₁ e₂ : Pl E → Ex (Fin (n + 1) × Fin (0 + 1))) (C : Cmb A.blk) (R : ℝ), L.Fix φ → TEv S T e₂ →
      Disjoint T Z → C.Ok (rt u₁ u₂ (A.fx S L T φ e₁ e₂)) R → IsTwTr D.μ π (trM C.Φ A.tw)
        (c * C.val (chi l₁) (chi l₂) * (∏ w ∈ Z, trc (τ w).ρ (KGL w n) fun g => φ w (g, 1)) * val T e₁ e₂ B 0)
end UpperTheory.Zero.ConvolutionTheory.EB


