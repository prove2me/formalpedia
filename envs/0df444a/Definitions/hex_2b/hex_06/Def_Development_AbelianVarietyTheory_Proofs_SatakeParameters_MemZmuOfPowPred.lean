-- Prove2me | Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:30:44.394523+00:00
-- url     : https://prove2.me/theorems/2b0650cb-c82a-5204-a018-501701b568d5
-- title:
--   Mem Zmu Of Pow Pred
-- statement:
--   Definitions and structural lemmas for Mem Zmu Of Pow Pred, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
namespace GlobalTheory.LastSteps
section Values
variable {K : Type} [Field K]
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
end Values
section Congr
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
end Congr
section Good
variable {E K : Type} [Field E] [NumberField E] [Field K]
def Good (P : HeightOneSpectrum (𝓞 E)) {V : Type} [AddCommGroup V] [Module E V] (H : Set V) (Φ : V → K) : Prop :=
  (∀ x, Φ x ≠ 0 → x ∈ H) ∧ (∀ x z, z ∈ H → Φ (x + (qOf P : E) • z) = Φ x) ∧ ∀ x, Φ x ∈ Zmu K (qOf P)
variable {P : HeightOneSpectrum (𝓞 E)} {V W U : Type} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
  [AddCommGroup U] [Module E U]
def homS {a b : ℕ} (A : Submodule (𝓞 E) (Sp E a)) (B : Submodule (𝓞 E) (Sp E b)) : Set (HomE E a b) := {x | ∀ y ∈ A, x y ∈ B}
end Good
section Lat
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
end Lat
section Data
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
  (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
end Data
end GlobalTheory.LastSteps


