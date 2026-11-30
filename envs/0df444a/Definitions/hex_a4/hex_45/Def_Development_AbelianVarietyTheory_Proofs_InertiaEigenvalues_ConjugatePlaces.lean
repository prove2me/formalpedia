-- Prove2me | Definitions.hex_a4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatePlaces
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatePlaces
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T21:04:46.986553+00:00
-- url     : https://prove2.me/theorems/a4451e89-1a7a-5153-a97a-c4c1066f2c63
-- title:
--   Conjugate Places
-- statement:
--   Definitions and structural lemmas for Conjugate Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugatePlaces.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_e4.hex_65.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlacesEmbeddingType
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotDvdDiscrHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
namespace GlobalTheory.Proof.ConjugatePlaces
open GlobalTheory.IndefiniteRowSideFullHecke
section Host
variable {R : Ranks} (H : Host R)
variable {H}
variable (H)
end Host
section Loc
variable (D : D7) (i : D.nd.Loc)
section Pl
variable (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
end Pl
def PairBody (ep : Bool) : Prop :=
  (∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)),
    SplitPlacesEmbeddingType.UnramPlace D i w hw ∧
    ∃ (wc : HeightOneSpectrum (𝓞 D.host.E)) (hwc : wc ∈ placesOver D.host.E (D.nd.l i)),
      IsConjPl D.host w wc ∧ wc ≠ w ∧
      ((SplitPlacesEmbeddingType.PlaceType D i w hw ep ∧ SplitPlacesEmbeddingType.PlaceType D i wc hwc (!ep)) ∨
        (SplitPlacesEmbeddingType.PlaceType D i w hw (!ep) ∧ SplitPlacesEmbeddingType.PlaceType D i wc hwc ep))) ∧
  ∃ col : Finset (HeightOneSpectrum (𝓞 D.host.E)), SplitPlacesEmbeddingType.IsTypeCol D i ep col ∧
    ∀ w ∈ placesOver D.host.E (D.nd.l i), ∀ wc, IsConjPl D.host w wc → (w ∈ col ↔ wc ∉ col)
end Loc
def OnLoc_at (D : D7) : Prop :=
  ∀ i : D.nd.Loc, SplitPlaceTypes.SplitRowPrime D.host (D.nd.l i) →
    SplitPlaceTypes.PlacesSplit D.host (D.nd.l i) ∧ SplitPlaceTypes.TypesPair (N := D.nd) D.nbr i
def OffLoc_at (D : D7) : Prop :=
  ∀ l : ℕ, (∀ i : D.nd.Loc, D.nd.l i ≠ l) → SplitPlaceTypes.SplitRowPrime D.host l → SplitPlaceTypes.PlacesSplit D.host l
end GlobalTheory.Proof.ConjugatePlaces
end


