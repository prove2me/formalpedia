-- Prove2me | Definitions.hex_00.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ForcedContentSupportPrimes
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ForcedContentSupportPrimes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:40:53.237044+00:00
-- url     : https://prove2.me/theorems/00bf3663-e76f-5c6c-b0e6-06d12d6f9475
-- title:
--   Forced Content Support Primes
-- statement:
--   Definitions and structural lemmas for Forced Content Support Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ForcedContentSupportPrimes.lean

import Mathlib
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_0f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AuxiliaryPlacesEqUnionThreeParts
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.NonzeroPlacesOverPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def Guard (K : Ctx) (B : Base) (f : Top.Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (hX : B.fields.Ok)
    (Wt : Set B.places.Pl) (z : R3.Dat (w.st Z) w.I hX T Wt) : Prop :=
  K.Over B.toPre ∧ KPx B f ∧ Forced K B T ∧ Pinned K B f T w ∧ GrpTrue Z.N f ∧ R3.GrpAt (w.st Z) w.I ∧ DV.KapDef (w.D Z) ∧
    R3.Holds z.R z.F
def idxPrimes (K : Ctx) (P : Pre) (f : Top.Fr P) (F F₀ : IntermediateField ℚ ℂ) : Set ℕ :=
  {p | ∃ (B : Base) (f' : Top.Fr B.toPre) (T : TwDat B) (w : ColW B f' T) (Z : w.Lt) (hX : B.fields.Ok) (Wt : Set B.places.Pl)
    (z : R3.Dat (w.st Z) w.I hX T Wt), B.toPre = P ∧ HEq f' f ∧ B.KsC = F ∧ B.fixedCoefficientFieldInComplex = F₀ ∧ Guard K B f' T w Z hX Wt z ∧
      ∃ v ∈ z.IwasawaPlaceIndex ∪ z.W1jw, B.places.resChar v = p}
def forcedContentSupportPrimes (K : Ctx) (P : Pre) : Finset ℕ :=
  {P.host.g 0, P.host.g 1, P.host.d} ∪ Finset.range (⌊K.s.X'' P.R.n⌋₊ + 1)
end GlobalTheory.Mem.NonzeroPlacesOverPrimes
end


