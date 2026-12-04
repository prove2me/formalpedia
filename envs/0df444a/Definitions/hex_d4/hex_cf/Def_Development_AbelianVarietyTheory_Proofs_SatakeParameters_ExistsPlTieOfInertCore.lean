-- Prove2me | Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:07:25.351082+00:00
-- url     : https://prove2.me/theorems/d4cf550e-6408-59f0-ae28-8981060ee7d9
-- title:
--   Exists Pl Tie Of Inert Core
-- statement:
--   Definitions and structural lemmas for Exists Pl Tie Of Inert Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlTieOfInertCore.lean

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionRingFrobeniusAlgebraMap
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option linter.style.haveILetI false
noncomputable section
namespace GlobalTheory.GO.PlWitt
section Global
variable {E : Type} [Field E] [NumberField E]
def intAlg {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (f : A →+* B) : A →ₐ[ℤ] B :=
  { f with commutes' := fun r => RingHom.congr_fun (RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)) r }
end Global
section Local
variable {E : Type} [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
abbrev Wn (n : ℕ) : Type := WittVector p (GaloisField p n)
abbrev Qn (n : ℕ) : Type := FractionRing (Wn p n)
abbrev Fr (n : ℕ) : Qn p n ≃+* Qn p n := WittVector.FractionRing.frobenius p (GaloisField p n)
variable {p} {n : ℕ}
def Good (Q : HeightOneSpectrum (𝓞 E)) (i : E →+* Qn p n) : Prop :=
  ∃ g : 𝓞 E →+* Wn p n, (∀ x : 𝓞 E, i x = algebraMap _ _ (g x)) ∧
    Function.Surjective (fun x => WittVector.constantCoeff (g x)) ∧
    ∀ x, x ∈ Q.asIdeal ↔ WittVector.constantCoeff (g x) = 0
variable {Q : HeightOneSpectrum (𝓞 E)} {i : E →+* Qn p n}
variable {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [IsFractionRing O Kf]
variable (O) in

def Ov (ψ : E →+* Kf) (Q : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ x : 𝓞 E, x ∈ Q.asIdeal ↔ ∃ y ∈ maximalIdeal O, algebraMap O Kf y = ψ x
variable {ι : Qn p n →+* Kf} {j : Wn p n →+* O}
end Local
section Types
variable {X : Fields} {Kf : Type} [Field Kf] (eK : X.K →+* Kf)
end Types
end GlobalTheory.GO.PlWitt
namespace GlobalTheory.GO
open PlWitt
end GlobalTheory.GO


