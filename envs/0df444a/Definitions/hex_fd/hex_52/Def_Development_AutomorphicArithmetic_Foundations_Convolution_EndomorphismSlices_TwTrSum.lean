-- Prove2me | Definitions.hex_fd.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_TwTrSum
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_TwTrSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:52:20.622451+00:00
-- url     : https://prove2.me/theorems/fd5219f5-5c6e-552e-ae3f-214f770b644e
-- title:
--   Tw Tr Sum
-- statement:
--   Definitions and structural lemmas for Tw Tr Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/EndomorphismSlices/TwTrSum.lean

import Definitions.hex_c8.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_StableBlock
import Definitions.hex_93.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameA
import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_e0.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RGrowthPiJ
import Definitions.hex_6d.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ThetaFixedGlobalCharacter
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_5e.hex_97.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_one
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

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
namespace UpperTheory.Zero.ConvolutionTheory.EB
attribute [local instance] borelG borelF borelA borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}
def intersection_update_fsHerm_neg_one (Z T : Finset (Pl E)) (φ : ∀ w : Pl E, LF a b w) (e : Pl E → Ex (Fin (a + 1) × Fin (b + 1))) (w : Pl E) : LF a b w :=
  if w ∈ Z then φ w else if w ∈ T then fn2 a b w (e w) else (K2 a b w : Set _).indicator 1
def finU (S : Set (Pl E)) (u : GL (Fin n) E) (φ₁ φ₂ : ∀ w : Pl E, LF n 0 w) (g : GL (Fin n) (Af E)) : ℂ :=
  finFn S φ₁ φ₂ (g * (ratF E n u)⁻¹, 1)
def TIn (S : Set (Pl E)) (T : Finset (Pl E)) (e₂ : Pl E → Ex (Fin (a + 1) × Fin (b + 1))) : Prop :=
  (∀ w ∈ T, w ∈ S) ∧ ∀ w ∈ T, ¬ IsSplitAt w → e₂ w = .one
def TEv (S : Set (Pl E)) (T : Finset (Pl E)) (e₂ : Pl E → Ex (Fin (a + 1) × Fin (b + 1))) : Prop :=
  (∀ w ∈ T, w ∈ S) ∧ ∀ w ∈ T, ¬ IsSplitAt w → ∀ x, (e₂ w).ev x = 1
def PiTerm : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ n : ℕ, 1 ≤ n → ∀ π : CuspSub E n,
  (CG.mk π).IsRegAlg → GlobalTheory.ContraPair.DualIsConj π → ∃ l : InfinitePlace E → DomWeight n,
    (∀ v, π.HasInfChar v.embedding (infOfWeight (l v))) ∧
    ∀ S : Set (Pl E), IsSection S → ∀ Z : Finset (Pl E), SplitIn S Z →
    ∀ (B : Pl E → Multiset ℂˣ) (τ : ∀ w : Pl E, SmIrr (GLw n w)), (∀ w, Off Z w → (CG.mk π).HasSat w (B w)) →
    (∀ w ∈ Z, π.IsLocComp w (τ w)) → ∀ u : GL (Fin n) E, IsTransl u →
    ∀ (μC : Measure (G n)) (μ : Measure (H E n 0)), μC.IsHaarMeasure → μ.IsHaarMeasure → ∃ c : ℂ, c ≠ 0 ∧
    ∀ φ₁ φ₂ : ∀ w : Pl E, LF n 0 w, (∀ w ∈ Z, Lc (K2 n 0 w) (φ₁ w) ∧ Lc (K2 n 0 w) (φ₂ w)) →
    ∀ T : Finset (Pl E), Disjoint T Z → ∀ (e₁ e₂ : Pl E → Ex (Fin (n + 1) × Fin (0 + 1)))
      (k : ∀ v, Mat n → ((lefE n (l v).w).V →L[ℂ] (lefE n (l v).w).V)) (vl : InfinitePlace E → Inf n → ℂ) (R : ℝ),
      TEv S T e₂ → (∀ v, IsMult μC (lefE n (l v).w) (k v) (vl v) R) →
      IsTwTr μ π (phiProd (fun v => (l v).w) k (finU S u (intersection_update_fsHerm_neg_one Z T φ₁ e₁) (intersection_update_fsHerm_neg_one Z T φ₂ e₂)))
        (c * (∏ v, vl v (infOf (l v).w)) * (∏ w ∈ Z, trc (τ w).ρ (KGL w n) fun g => seen φ₁ φ₂ w (g, 1)) * val T e₁ e₂ B 0)
def PiFin : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (D : Dom E n 0) (π : CuspSub E n),
  ThetaFix π → ∀ (μa : Measure (G n)) (μb : Measure (G 0)), μa.IsHaarMeasure → μb.IsHaarMeasure →
  ∀ (Ma : Mods E n) (Mb : Mods E 0) (κ : Type) (ka : Kers Ma) (kb : Kers Mb) va vb (R : ℝ) (ψ : Matrix κ κ (Hf E n 0 → ℂ))
    (U : Subgroup (Hf E n 0)), IsMults μa ka va R → IsMults μb kb vb R → IsFinM ψ → IsOpen (U : Set (Hf E n 0)) →
    (∀ x y, ∀ u ∈ U, ∀ h, ψ x y (u * h) = ψ x y h) → ∀ i j, FinOn D.μ π (tens ka kb ψ i j)
def PiAdm : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (π : CuspSub E n), ThetaFix π →
  ∀ (K : Subgroup (GL (Fin n) (Af E))) (W : Submodule ℂ (Kinf E n → ℂ)), IsOpen (K : Set (GL (Fin n) (Af E))) →
    FiniteDimensional ℂ W → ∃ Y : Submodule ℂ (Sm E n), Y ≤ π.V ∧ FiniteDimensional ℂ Y ∧ ∀ ψ ∈ π.V, TypeB K W ψ → ψ ∈ Y
def TwTrSum : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (D : Dom E n 0) (π : CuspSub E n) (J : Type)
  (s : Finset J) (c : J → ℂ) (φ : J → H E n 0 → ℂ) (t : J → ℂ), (∀ j ∈ s, IsTestH (φ j) ∧ IsTwTr D.μ π (φ j) (t j)) →
    IsTwTr D.μ π (∑ j ∈ s, c j • φ j) (∑ j ∈ s, c j * t j)
end UpperTheory.Zero.ConvolutionTheory.EB


