-- Prove2me | Definitions.hex_67.hex_f5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_EMtLevel
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_EMtLevel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:11:20.651166+00:00
-- url     : https://prove2.me/theorems/67f5bb33-58dc-56a9-863f-54722d0a7ebf
-- title:
--   EMt Level
-- statement:
--   Definitions and structural lemmas for EMt Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/EMtLevel.lean

import Definitions.hex_ec.hex_f4.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_NormalizedHeckeData
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_2c.hex_5b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
import Definitions.hex_d5.hex_87.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ValLeOneOfIsIntegral
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
import Definitions.hex_35.hex_72.Def_Formalism_LocalToGlobal_LocalInduction_BridgeInd
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_5e.hex_0b.Def_Formalism_LocalToGlobal_GaloisLevelStructure_LinkChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
open Formalism.L2.NT
namespace Formalism.L2
set_option synthInstance.maxHeartbeats 400000 in

structure NormalizedTwistCompatibility (D : D7) (C : NChoice D) (I : TwIn D) where

  gal : NGalTied D

  n : NormalizedHeckeDataPlaceholder D

  loc : LocTied D

  data : NormalizedDataCompatibility D

  cover : NormalizedLocalCompatibility D gal.mt

  chiD : NC.NChiData D
  chi : NC.NormalizedCharacterCompatibility D chiD

  rho : NR.NRhoTied D

  types : NormalizedTypesCompatibility D gal.fr.jE

  twF : TwFrame D
  tw : NTwTied D twF

  nct : NChTie D C

  exp : NExpTied D

  choice : NChoiceTied D C I (avDesign D)

  eMt_level : ∀ (w : D.what₂.places.Pl) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (hw : TwistedAt D w) (hA : NX.AdmTw D (C.twI w) (C.k' w) (C.Q w) ((C.psi' w).comp (D.ntw.art (C.twI w) (C.Q w)))),
    ∃ ι : FractionRing (C.Oe w) →+* ℂ, (∀ x : D.what₂.LL, ι (C.embW w x) = D.what₂.embLL x) ∧
      (gal.mt (D.what₂.muTw w) j h1 h2).J =
        (exp.mtV (C.twI w) j (C.sd w) (C.k' w) (C.Q w) ((C.psi' w).comp (D.ntw.art (C.twI w) (C.Q w))) h1 h2 hA).J ∧
      ∀ (κ : Formalism.AUTREP.GAf D.host.E D.R.nV) (h : κ ∈ (gal.mt (D.what₂.muTw w) j h1 h2).J)
        (h' : κ ∈ (exp.mtV (C.twI w) j (C.sd w) (C.k' w) (C.Q w)
          ((C.psi' w).comp (D.ntw.art (C.twI w) (C.Q w))) h1 h2 hA).J),
        (((gal.mt (D.what₂.muTw w) j h1 h2).χ ⟨κ, h⟩ : ℂˣ) : ℂ) =
          ι (C.kMapE w (((exp.mtV (C.twI w) j (C.sd w) (C.k' w) (C.Q w)
            ((C.psi' w).comp (D.ntw.art (C.twI w) (C.Q w))) h1 h2 hA).χ ⟨κ, h'⟩ : (NX.Kk D (C.twI w) (C.k' w))ˣ) :
              NX.Kk D (C.twI w) (C.k' w)))

  cf : Host.CharFrame D
  tp : Host.TupTied D cf C

  tupLink : gal.TupLink tp

  eta_eq : ∀ x, chiD.etaT.χ x = cf.eta.1 x
  ringSpec_normalisedCharacter_eq : ∀ (j : Fin D.R.m) x, (chiD.mu0 (j.1 + 1)).χ x = (cf.mu0 j).1 x
  del_eq : ∀ s x, (chiD.del s).χ x = (cf.delAt (D.ntw.l s)).1 x
  psi_eq : ∀ a x, (chiD.psi a).χ x = (tp.psi (D.nd.w a)).1 x

  plB : D.what₂.places.Pl → ValuationSubring ℂ
  plκ : ∀ w, haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    IsLocalRing.ResidueField (plB w) ≃+* Formalism.CyclotomicNorms.Fbar (D.what₂.places.resChar w)

  plB_loc : ∀ (i : D.nd.Loc) (y : D.nd.O i),
    haveI : Fact (D.what₂.places.resChar (D.nd.w i)).Prime := ⟨D.what₂.places.resChar_prime (D.nd.w i)⟩
    ∃ h : iotaOC D i y ∈ plB (D.nd.w i),
      fbCast (D.nd.w_l i) (D.what₂.places.resChar_prime (D.nd.w i)) (D.nd.lPrime i).out
        (plκ (D.nd.w i) (IsLocalRing.residue (plB (D.nd.w i)) ⟨_, h⟩)) =
        D.naut.kFbar i (IsLocalRing.residue (D.nd.O i) y)

  plB_iota : ∀ (i : D.nd.Loc) k v x,
    haveI : Fact (D.what₂.places.resChar (D.nd.w i)).Prime := ⟨D.what₂.places.resChar_prime (D.nd.w i)⟩
    D.ntypes.iota k v (D.nd.w i) x = redThrough (plB (D.nd.w i)) (plκ (D.nd.w i)) (D.ntypes.teichC k x)

  etaT_link : ∀ (w : PlE D.host) (α : ℂ), chiD.etaT.At w α →
    D.naut.frobEig (D.naut.locG D.naut.etaT w) = {α⁻¹}

  muC_link : ∀ i : D.nd.Loc, ∀ᶠ w in Filter.cofinite, ∀ α : ℂ,
    (chiD.mu0 (D.nd.j i) * chiD.del (D.ntw.twOf i) * chiD.psi i).At w α →
    D.naut.frobEig (D.naut.locG (D.naut.muC i) w) = {α⁻¹}

  iCq_embO : ∀ s (x : ↥D.LL0), twF.iCq s (chiD.embO s true x) = D.what₂.embLL (x : D.what₂.LL)

  embO_star : ∀ s (x y : ↥D.LL0), (y : D.what₂.LL) = star (x : D.what₂.LL) → chiD.embO s false x = chiD.embO s true y
end Formalism.L2


