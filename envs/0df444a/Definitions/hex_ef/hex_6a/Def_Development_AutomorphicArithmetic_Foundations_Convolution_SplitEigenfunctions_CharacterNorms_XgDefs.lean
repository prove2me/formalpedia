-- Prove2me | Definitions.hex_ef.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_XgDefs
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_XgDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:54:18.65048+00:00
-- url     : https://prove2.me/theorems/ef6a98bf-4225-54e5-9ecb-fd2a4a0d33a4
-- title:
--   Xg Defs
-- statement:
--   Definitions and structural lemmas for Xg Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/XgDefs.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.Xg
def Oh (K : Type) [Field K] [NumberField K] : Set (A K) := {c | c.1 = 0 ∧ ∀ v : H.P K, Valued.v (c.2 v) ≤ 1}
def iota (L : ℕ) : A ℚ := (0, algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (L : ℚ)⁻¹)
variable {E : Type} [Field E] [NumberField E]
def nu (D : Dat ℚ E) (x : A ℚ) : GL (Fin 2) (A E) := nE D ![0, x]
def CongE (M : ℕ) (κ : GL (Fin 2) (A E)) : Prop :=
  ∀ i j, (∃ c ∈ Oh E, κ.val i j - (1 : Matrix (Fin 2) (Fin 2) (A E)) i j = (M : A E) * c) ∧
    ∃ c ∈ Oh E, (κ⁻¹).val i j - (1 : Matrix (Fin 2) (Fin 2) (A E)) i j = (M : A E) * c
end UpperTheory.ConvolutionTheory.RankTwoDescent.Xg
end


