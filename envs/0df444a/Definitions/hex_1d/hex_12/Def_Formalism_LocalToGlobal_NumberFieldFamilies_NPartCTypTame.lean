-- Prove2me | Definitions.hex_1d.hex_12.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCTypTame
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_NPartCTypTame
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T07:36:34.916128+00:00
-- url     : https://prove2.me/theorems/1d1221b6-a3f0-572b-8f60-89710d8e8531
-- title:
--   NPart CTyp Tame
-- statement:
--   Definitions and structural lemmas for NPart CTyp Tame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCTypTame.lean

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual
namespace Formalism.L2.Fam.NPCTyp
open Formalism.BasicNotions Formalism.L2.NT
def zetaC (g : ℕ) [Fact g.Prime] : ℕ → Formalism.CyclotomicNorms.Fbar g :=
  Classical.epsilon fun ζ : ℕ → Formalism.CyclotomicNorms.Fbar g => IsGenSys ζ
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
def TgSpec (A : ValuationSubring Ω) (g : ℕ) [Fact g.Prime] (σ : G E Ω) : Prop :=
  TameGenAt A σ ∧ ∃ κ : IsLocalRing.ResidueField A ≃+* Formalism.CyclotomicNorms.Fbar g, TameCoupled A κ σ (zetaC g)
def tgC (A : ValuationSubring Ω) (g : ℕ) [Fact g.Prime] : G E Ω :=
  @Classical.epsilon _ ⟨1⟩ (TgSpec A g)
def gamG {R : Ranks} (H : Host R) {Om : Type} [Field Om] [Algebra H.E Om] (plOm : Formalism.GaloisCohomology.Places H.E Om)
    (dflt : HeightOneSpectrum (𝓞 H.E) → G H.E Om) (v : HeightOneSpectrum (𝓞 H.E)) : G H.E Om :=
  open Classical in
  if v ∈ placesOver H.E (H.g 0) then (haveI : Fact (H.g 0).Prime := ⟨H.g_prime 0⟩; tgC (plOm.1 v) (H.g 0))
  else if v ∈ placesOver H.E (H.g 1) then (haveI : Fact (H.g 1).Prime := ⟨H.g_prime 1⟩; tgC (plOm.1 v) (H.g 1))
  else dflt v
end Formalism.L2.Fam.NPCTyp


