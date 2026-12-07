-- Prove2me | Definitions.hex_0a.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_ConstituentConditionAtDistinguishedPrime
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_ConstituentConditionAtDistinguishedPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:07.80504+00:00
-- url     : https://prove2.me/theorems/0aca5eff-e50f-5725-b52d-7aedbb0fc7a5
-- title:
--   Constituent Condition At Distinguished Prime
-- statement:
--   Definitions and structural lemmas for Constituent Condition At Distinguished Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/ConstituentConditionAtDistinguishedPrime.lean

import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimension
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeights
import Definitions.hex_98.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeightsDeRham
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GoodRCongr
import Definitions.hex_b9.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SplitBCOfGalIso
import Definitions.hex_bb.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_DistinctAbsIrredConstituents
import Definitions.hex_ac.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TraceOfCharpoly
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
namespace UpperTheory.GalS.Parts
open UpperTheory.GalS GlobalTheory.NRows GlobalTheory.AbsIrrConstituents Pointwise
def large₂ (D : D7) : Prop := ∀ (i : D.nd.Loc) (x : D.nd.X i) (P : D.naut.AV i) (Pa : List (Part D.naut.CG)), D.naut.ptV i P = some x → IsBCV D.nd D.naut i P Pa → ∀ ρ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin D.R.nV) (Qbar (D.nd.l i)), SumRepresentations.At.IsHeckeGaloisQ D.nd D.naut i x ρ → (∀ w, w ∉ placesOver D.host.E (D.nd.l i) → RelW D.nd D.naut (D.naut.wdOf i ρ w) (D.naut.lpTw (isoLoc D.nd D.naut Pa w) ((1 - (D.R.nV : ℝ)) / 2))) ∧ ∀ w ∈ placesOver D.host.E (D.nd.l i), Nc D.nd D.naut (isoLoc D.nd D.naut Pa w) → D.naut.IsdRW i ρ w ∧ UpperTheory.GalN.RelA D.nd D.naut (D.naut.wdOf i ρ w) (D.naut.lpTw (isoLoc D.nd D.naut Pa w) ((1 - (D.R.nV : ℝ)) / 2)) ∧ ∀ τ, InducesW D.nd i τ w → D.naut.jumpsW i ρ τ = D.naut.locAutHodgeTateWeightsLevelZero i τ
def HeckeGaloisFamilyProperties (D : D7) : Prop := ∀ i : D.nd.Loc,
  ((∃ rq : D.nd.X i → (G D.host.E D.nd.Om →* GL (Fin D.R.nV) (Qbar (D.nd.l i))), ∀ x, SumRepresentations.At.IsHeckeGaloisQ D.nd D.naut i x (rq x)) ∧
    ∃ r, GoodR D.nd i r) ∧
  (∀ P P' : D.naut.AV i, D.naut.ptV i P ≠ none → D.naut.ptV i P = D.naut.ptV i P' →
    (∀ Pa Pa', IsBCV D.nd D.naut i P Pa → IsBCV D.nd D.naut i P' Pa' → Pa.Perm Pa') ∧
    ∀ w, w ∉ D.nd.S i → w ∉ D.nd.Q i →
      (IsSplitPl D.host w → D.naut.locV i P w = D.naut.locV i P' w) ∧
      (¬ IsSplitPl D.host w → ubc D.R.nV (D.naut.satV i P w) = ubc D.R.nV (D.naut.satV i P' w))) ∧
  ∀ r, GoodR D.nd i r → SumRepresentations.At.G1 D.nd i r ∧ G2a D.nd D.naut i r ∧ G3 D.nd i r ∧ SumRepresentations.At.G4 D.nd i r
end UpperTheory.GalS.Parts


