-- Prove2me | Definitions.hex_22.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_MeasureConditions_Cnd
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_MeasureConditions_Cnd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:47:41.029504+00:00
-- url     : https://prove2.me/theorems/226fba31-8bb3-54dd-9b0d-0ea2a0a6844f
-- title:
--   Cnd
-- statement:
--   Definitions and structural lemmas for Cnd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/MeasureConditions/Cnd.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
noncomputable section
namespace UpperTheory.ConvolutionTheory.GM.TE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
def Cnd (S : Finset (Pl F)) (q : Pl F) (κ : Finset (Pl E)) : Set (AdelicGLn.FiniteAdelicGL E n) :=
  {x | ∀ w : Pl E, w ∉ κ → w.under (𝓞 F) ∉ S → w.under (𝓞 F) ≠ q →
    cf w x ∈ GLnLocal.integralGL (w.adicCompletion E) n}
open Classical in

def rF (S : Finset (Pl F)) {q : Pl F} (w₀ : PlacesOver E q) (ψ : ∀ v : Pl F, GL (Fin n) (CompletionsOver E v) → ℂ)
    (κ : Finset (Pl E)) (x : AdelicGLn.FiniteAdelicGL E n) : ℂ :=
  (∏ v ∈ S, ψ v (mapGL n (atFin v) (finEmb E n x))) *
    (∏ᶠ w : PlacesOver E q, if w = w₀ then 1 else (iwCoset w.1 (0 : Fin n → ℤ)).indicator 1 (cf w.1 x)) *
    (Cnd S q κ).indicator 1 x
end UpperTheory.ConvolutionTheory.GM.TE


