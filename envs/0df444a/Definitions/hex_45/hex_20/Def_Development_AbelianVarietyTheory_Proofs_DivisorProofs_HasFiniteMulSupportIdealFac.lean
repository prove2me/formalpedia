-- Prove2me | Definitions.hex_45.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFiniteMulSupportIdealFac
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFiniteMulSupportIdealFac
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:03:34.671486+00:00
-- url     : https://prove2.me/theorems/45204fb2-590f-5250-a067-f0d7ababfcd7
-- title:
--   Has Finite Mul Support Ideal Fac
-- statement:
--   Definitions and structural lemmas for Has Finite Mul Support Ideal Fac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasFiniteMulSupportIdealFac.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EulerIdeal
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.L2.Host (aboveF)
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def idealFac (χ : Chr F E) (𝔪 𝔞 : FractionalIdeal (𝓞 E)⁰ E) (s : ℕ) (w : HeightOneSpectrum (𝓞 E)) : ℂ :=
  (val χ w : ℂ) ^ FractionalIdeal.count E w 𝔪 *
    ((((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ FractionalIdeal.count E w 𝔞) ^ s)⁻¹
section Constants
variable {K : Type} [Field K] [NumberField K]
variable (K) in

def diffK : FractionalIdeal (𝓞 K)⁰ K := (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)
end Constants
def kaLoc (𝔟 𝔠 : FractionalIdeal (𝓞 E)⁰ E) (a' d : ℕ) (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  (∏ w ∈ aboveF (L := E) F v, ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ FractionalIdeal.count E w 𝔟) ^ (-(d : ℝ) / 2) *
    ((∏ w ∈ aboveF (L := E) F v, ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ FractionalIdeal.count E w 𝔠) *
      ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ FractionalIdeal.count F v (diffK F)) ^ (-((a' : ℝ) - 2) / 2)
def kaGlob (𝔟 𝔠 : FractionalIdeal (𝓞 E)⁰ E) (a' d : ℕ) : ℝ :=
  (FractionalIdeal.absNorm 𝔟 : ℝ) ^ (-(d : ℝ) / 2) *
    ((FractionalIdeal.absNorm 𝔠 : ℝ) * |(discr F : ℝ)|) ^ (-((a' : ℝ) - 2) / 2)
open GlobalTheory.ThK
variable {σ : E →ₐ[F] E}
end GlobalTheory.EulerIdeal


