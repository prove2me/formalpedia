-- Prove2me | Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T19:22:02.692141+00:00
-- url     : https://prove2.me/theorems/b3b7cb1b-769a-49af-aaa9-d6343941917d
-- title:
--   Global Datum Regularity Of Types Compatibility
-- statement:
--   Definitions and structural lemmas for Global Datum Regularity Of Types Compatibility, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/GlobalDatumRegularityOfTypesCompatibility.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_5e.hex_5a.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLabWD
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.N NumberField Polynomial
namespace Formalism.L2
open Formalism.L2.NT Formalism.L2.Host
variable (D : D7)
def KQbar (jE : D.host.E →+* Qb) : Fld := D.host.K.map jE.toRatAlgHom
def MrayC (jE : D.host.E →+* Qb) : Fld := rayField (KQbar D jE) (D.host.QS * D.host.q * D.host.d)
def RegParts (Sig : List (Part D.naut.CG)) : Prop :=
  ∀ p ∈ Sig, ∀ τ, (D.naut.infG p.π τ).Nodup ∧
    ∀ z ∈ D.naut.infG p.π τ, ∃ k : ℤ, z = (k : ℂ) + ((D.R.r : ℂ) - (p.d : ℂ)) / 2
def IsBcRow (i : D.nd.Loc) (σ : D.what₂.FT) (Sig : List (Part D.naut.CG)) : Prop :=
  HasParamW D.nd D.naut i σ Sig ∧ (∀ p ∈ Sig, D.naut.csd p.π) ∧ RegParts D Sig
def msOf (Sig : List (Part D.naut.CG)) : Multiset (ℕ × ℕ) :=
  Multiset.ofList (Sig.map fun p => (p.a, p.d))
def BcUnique : Prop :=
  ∀ (i i' : D.nd.Loc) (σ : D.what₂.FT) (Sig Sig' : List (Part D.naut.CG)),
    IsBcRow D i σ Sig → IsBcRow D i' σ Sig' → msOf D Sig = msOf D Sig'
def BcExists : Prop := ∀ (σ : D.what₂.FT) (i : D.nd.Loc), ∃ Sig, IsBcRow D i σ Sig
def ParC : Type :=
  {Sig : List (Part D.naut.CG) //
    (∀ p ∈ Sig, 1 ≤ p.a ∧ 1 ≤ p.d ∧ D.naut.csd p.π) ∧
    (Sig.map fun p => ((⟨p.a, p.π⟩ : Σ a, D.naut.CG a), p.d)).Nodup ∧
    rankIso D.nd D.naut Sig = D.R.r ∧
    ∀ (k : Fin 2) (v : D.nd.PlG k),
      (D.naut.items₂ k (D.naut.plGw k v) (isoLoc D.nd D.naut Sig (D.naut.plGw k v))).Monic ∧
      (D.naut.items₂ k (D.naut.plGw k v) (isoLoc D.nd D.naut Sig (D.naut.plGw k v))).natDegree = D.R.r}
def RayLarger (jE : D.host.E →+* Qb) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (∃ π : 𝓞 D.host.E, (π : D.host.E) ∈ D.host.K ∧
    (π : D.host.E) * D.host.conj (π : D.host.E) = (p : D.host.E)) ∧ ¬ SplitsIn (MrayC D jE) p
def RedCompat (i : D.nd.Loc) (B : ValuationSubring ℂ) {p : ℕ} (hp : p.Prime) (hpl : p = D.nd.l i)
    (κ : IsLocalRing.ResidueField B ≃+* Fb p hp) : Prop :=
  ∀ y : D.nd.O i, ∃ h : D.naut.iotaQC i (D.naut.iotaQ i (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) y)) ∈ B,
    fbCast hpl hp (D.nd.lPrime i).out (κ (IsLocalRing.residue B ⟨_, h⟩)) =
      D.naut.kFbar i (IsLocalRing.residue (D.nd.O i) y)
def LocCompat : Prop :=
  ∀ w : D.what₂.places.Pl, ∃ (B : ValuationSubring ℂ)
    (κ : IsLocalRing.ResidueField B ≃+* Fb (D.what₂.places.resChar w) (D.what₂.places.resChar_prime w)),
    ∀ (i : D.nd.Loc) (h : D.nd.w i = w), RedCompat D i B (D.what₂.places.resChar_prime w) (h ▸ D.nd.w_l i) κ
structure NormalizedTypesCompatibility (jE : D.host.E →+* Qb) where

  eM : D.ntypes.Mray ≃+* MrayC D jE
  eM_K : ∀ x : D.host.K, ((eM (algebraMap D.host.K D.ntypes.Mray x) : MrayC D jE) : Qb) = jE x

  tA : Fin 2 → ValuationSubring ℂ
  tκ : ∀ k, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    IsLocalRing.ResidueField (tA k) ≃+* Formalism.CyclotomicNorms.Fbar (D.host.g k)
  teichC_def : ∀ k, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    IsTeich (tA k) (tκ k) (D.ntypes.teichC k)

  iota_loc : ∀ i : D.nd.Loc, haveI : Fact (D.what₂.places.resChar (D.nd.w i)).Prime :=
      ⟨D.what₂.places.resChar_prime (D.nd.w i)⟩
    ∃ (B : ValuationSubring ℂ) (κ : IsLocalRing.ResidueField B ≃+* Formalism.CyclotomicNorms.Fbar (D.what₂.places.resChar (D.nd.w i))),
      (∀ y : D.nd.O i, ∃ h : D.naut.iotaQC i (D.naut.iotaQ i (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) y)) ∈ B,
        fbCast (D.nd.w_l i) (D.what₂.places.resChar_prime (D.nd.w i)) (D.nd.lPrime i).out
          (κ (IsLocalRing.residue B ⟨_, h⟩)) = D.naut.kFbar i (IsLocalRing.residue (D.nd.O i) y)) ∧
      ∀ k v x, D.ntypes.iota k v (D.nd.w i) x = redThrough B κ (D.ntypes.teichC k x)

  ζ : ∀ k, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    ℕ → Formalism.CyclotomicNorms.Fbar (D.host.g k)
  ζ_gen : ∀ k, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    IsGenSys (ζ k)

  O : ∀ k, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    Formalism.IrreducibleCountingLemmas.TYPES.LabelMap (ZMod (D.host.g k)) (convC (D.ntypes.teichC k) (D.ntypes.teichC_inj k) (ζ k) (ζ_gen k))
  eSer_def : ∀ k f, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    D.ntypes.eSer k f = eSerO (O k) D.R.r f

  kv : ∀ k (v : D.nd.PlG k), haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    IsLocalRing.ResidueField (D.nd.plOm.1 (D.naut.plGw k v)) ≃+* Formalism.CyclotomicNorms.Fbar (D.host.g k)

  tg_tame : ∀ k (v : D.nd.PlG k), haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    TameCoupled (D.nd.plOm.1 (D.naut.plGw k v)) (kv k v) (D.ntypes.tg k v) (ζ k)

  O_equiv : ∀ k, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    Formalism.IrreducibleCountingLemmas.TYPES.LabelMapEquivariant (O k)

  O_tw : ∀ k, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    LabTwLawO (O k)

  eP : D.ntypes.Par ≃ ParC D
  locPar_def : ∀ σ w, D.ntypes.locPar σ w = isoLoc D.nd D.naut (eP σ).1 w
variable {D}
variable {jE : D.host.E →+* Qb}
namespace NT
def RayCFTImQ : Prop :=
  ∀ (K : Fld) (d m : ℕ), Module.finrank ℚ K = 2 → ∀ z ∈ K, z ^ 2 = -(d : Qb) → 0 < d → 0 < m → 2 * d ∣ m →
    RayCFT K m
end NT
variable (D) in

def TameSurj : Prop :=
  ∀ (k : Fin 2) (v : D.nd.PlG k), haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    ∀ (κ : IsLocalRing.ResidueField (D.nd.plOm.1 (D.naut.plGw k v)) ≃+* Formalism.CyclotomicNorms.Fbar (D.host.g k))
      (ζ : ℕ → Formalism.CyclotomicNorms.Fbar (D.host.g k)), IsGenSys ζ →
      ∃ σ : D.nd.Om ≃ₐ[D.host.E] D.nd.Om, TameGenAt (D.nd.plOm.1 (D.naut.plGw k v)) σ ∧
        TameCoupled (D.nd.plOm.1 (D.naut.plGw k v)) κ σ ζ
variable (D)
variable {D}
section Deg
variable {G : Type} [Group G] {g : ℕ} (f₀ : (ZMod g)[X])
end Deg
end Formalism.L2


