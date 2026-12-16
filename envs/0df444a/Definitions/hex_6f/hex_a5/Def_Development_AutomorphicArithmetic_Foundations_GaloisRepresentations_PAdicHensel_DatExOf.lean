-- Prove2me | Definitions.hex_6f.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_DatExOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_DatExOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:50:30.79484+00:00
-- url     : https://prove2.me/theorems/6fa5e9b7-3ad0-5763-afb9-2486a6f14532
-- title:
--   Dat Ex Of
-- statement:
--   Definitions and structural lemmas for Dat Ex Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/DatExOf.lean

import Mathlib
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_AuxiliaryInertOddPrime
import Definitions.hex_7e.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_PrimeProj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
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
open NumberField IsDedekindDomain UpperTheory.Gal.W2.Seed UpperTheory.Gal.Int.Geo GlobalTheory.CongL
namespace UpperTheory.Gal.G1
def CjMem : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (w : HeightOneSpectrum (𝓞 E)) (y : 𝓞 E),
  y ∈ (CertificateRingHomMap.cj w).asIdeal ↔ A.bar y ∈ w.asIdeal
def DiscInt : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (y : 𝓞 E),
  (y : E) ∈ IntermediateField.adjoin ℚ {(A.ω : E)} →
  ∃ a b : ℤ, ((A.tr ^ 2 - 4 * A.nm : ℤ) : 𝓞 E) * y = (a : 𝓞 E) + (b : 𝓞 E) * A.ω
def BarAdj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (y : 𝓞 E),
  (y : E) ∈ IntermediateField.adjoin ℚ {(A.ω : E)} → ((A.bar y : 𝓞 E) : E) ∈ IntermediateField.adjoin ℚ {(A.ω : E)}
def KeyK : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (q : ℕ), q.Prime →
  ¬ (q : ℤ) ∣ A.tr ^ 2 - 4 * A.nm → ∀ (r : ℤ) (u w : HeightOneSpectrum (𝓞 E)), (q : 𝓞 E) ∈ u.asIdeal → (q : 𝓞 E) ∈ w.asIdeal →
  A.ω - (r : 𝓞 E) ∈ u.asIdeal → A.ω - (r : 𝓞 E) ∈ w.asIdeal →
  ∀ y : 𝓞 E, (y : E) ∈ IntermediateField.adjoin ℚ {(A.ω : E)} → (y ∈ u.asIdeal ↔ y ∈ w.asIdeal)
end UpperTheory.Gal.G1


