-- Prove2me | Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T09:51:26.057517+00:00
-- url     : https://prove2.me/theorems/4182facd-f7df-50a4-8f29-b92f601420f4
-- title:
--   Exists Common Field
-- statement:
--   Definitions and structural lemmas for Exists Common Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCommonField.lean

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_6f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExists
import Definitions.hex_5c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberFieldStatement
import Definitions.hex_e7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValuesStatement
import Definitions.hex_c6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBaseDataAdmissibleStatement
import Definitions.hex_22.hex_c1.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuProdtameeqone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
noncomputable section
namespace GlobalTheory.Mem.DatHecke
open Formalism.L2.Host (HChar embPsi)
open GlobalTheory.Mem.Chr (ConjPl CMData)
section Host
variable {R : Ranks} (H : Host R)
def IsAnti (S : Finset (HeightOneSpectrum (𝓞 H.E))) (e : Tau R → ℚ)
    (θ : ∀ w : {w // w ∈ S}, (𝓞 H.E ⧸ w.1.asIdeal)ˣ →* ℂˣ) (χ : HChar H.E) : Prop :=
  χ.IsUnitary ∧ χ.TrivOn H.F ∧ χ.HasInfQ (embPsi H) (fun τ => -e τ) ∧
    (∀ v : HeightOneSpectrum (𝓞 H.E), (∀ i, ((H.g i : ℕ) : 𝓞 H.E) ∉ v.asIdeal) → χ.UnrAt v) ∧ (∀ v, χ.TameAt v) ∧
    ∀ (w : {w // w ∈ S}) (x : H.Eˣ) (y : 𝓞 H.E) (c : (𝓞 H.E ⧸ w.1.asIdeal)ˣ), (x : H.E) = (y : H.E) →
      (c : 𝓞 H.E ⧸ w.1.asIdeal) = Ideal.Quotient.mk w.1.asIdeal y → χ.locK w.1 x = θ w c
end Host
open Classical in

def typePlaces (B : Pre) (X : PreX B) : Finset (HeightOneSpectrum (𝓞 B.host.E)) :=
  letI := B.host.cmStar
  divs (RingOfIntegers.mapRingHom (starRingEnd B.host.E) (X.piG 0)) ∪
    divs (RingOfIntegers.mapRingHom (starRingEnd B.host.E) (X.piG 1))
section PrimesOk
variable {X : Fields} {Pr : Primes X}
end PrimesOk
end GlobalTheory.Mem.DatHecke
end


