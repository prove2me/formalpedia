-- Prove2me | Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T04:30:29.455936+00:00
-- url     : https://prove2.me/theorems/5081026d-ca67-5c3f-98cf-35a23ec8a90b
-- title:
--   Charpoly Smul Of Prod
-- statement:
--   Definitions and structural lemmas for Charpoly Smul Of Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CharpolySmulOfProd.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TameGeneratorProjectors
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6a.hex_36.Thm_Formalism_HC_HostRaw_artin
import Theorems.hex_32.hex_95.Thm_GlobalTheory_GalChar_IsGal_side

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Triple
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.L2.Host (HChar CharFrame embLL0 eExp ValLL0)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ block)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE toFb)
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary (embOver)
variable {D : D7}
section Reading
variable (X : NTw D.R D.host D.what₂ D.LL0 D.nd)
def embSide (i : X.Tw) (b : Bool) : ↥D.LL0 →+* FractionRing (X.O0 i) := if b then X.emb0 i else X.emb0b i
structure Reading (i : X.Tw) (b : Bool) where

  κ : FractionRing (X.O0 i) →+* Qbar (X.l i)

  ι : Qbar (X.l i) ≃+* ℂ
  κ_alg : ∀ z : ℤ_[X.l i], κ (algebraMap (X.O0 i) (FractionRing (X.O0 i)) (algebraMap ℤ_[X.l i] (X.O0 i) z)) =
    algebraMap ℚ_[X.l i] (Qbar (X.l i)) (z : ℚ_[X.l i])
  read : ∀ x : ↥D.LL0, ι (κ (embSide X i b x)) = embLL0 D x
variable {X} {i : X.Tw} {b : Bool}
def Reading.toC (ρ : Reading X i b) : X.O0 i →+* ℂ := ρ.ι.toRingHom.comp (toQ ρ.κ)
def Reading.Induces (ρ : Reading X i b) (w : D.what₂.places.Pl) : Prop :=
  ∀ x : D.what₂.LL, 0 ≤ D.what₂.places.val w x ↔ ‖ρ.ι.symm (D.what₂.embLL x)‖ ≤ 1
end Reading
def muBase (C : CharFrame D) (l : ℕ) (j : Fin D.R.m) : HChar D.host.E := C.mu0 j * C.delAt l
def blockChar (C : CharFrame D) (l : ℕ) (j : Fin D.R.m) : HChar D.host.E := block (muBase C l j) C.eta D.R.r
def shiftChar (C : CharFrame D) : HChar D.host.E := block 1 C.eta D.R.t
def rowPar {R : Ranks} (P : HCParam R) : Multiset ℚ :=
  (Finset.univ : Finset (Fin (R.k - 1))).val.map P.v + (Finset.univ : Finset (Fin R.m)).val.map fun a => -P.b a
def satake (μ : HChar D.host.E) (π : D.naut.CG D.R.r) (P : PlE D.host) : Multiset ℂ :=
  (D.naut.frobEig (D.naut.locG π P)).map fun a =>
    a⁻¹ * ((μ.val P : ℂˣ) : ℂ)⁻¹ * (((normV P : ℕ) : ℂ) ^ (D.R.nV / 2))⁻¹
def heckeVal (μ : HChar D.host.E) (π : D.naut.CG D.R.r) (k : ℕ) (P : PlE D.host) : ℂ :=
  ((normV P : ℕ) : ℂ) ^ (k * (D.R.r - k) / 2) * (satake μ π P).esymm k
abbrev FbAt (D : D7) (w : D.what₂.places.Pl) : Type :=
  Fb (D.what₂.places.resChar w) (D.what₂.places.resChar_prime w)
structure IsParam (σ : D.what₂.FT) (π : D.naut.CG D.R.r) : Prop where
  csd : D.naut.csd π
  ralg : D.naut.ralg π
  inf : ∀ τ : D.what₂.Tau, D.naut.infG π (embOver D τ false) = (rowPar (D.hc τ)).map (fun p => ((p : ℚ) : ℂ)) ∧
    D.naut.infG π (embOver D τ true) = (rowPar (D.hc τ)).map fun p => ((-p : ℚ) : ℂ)
  unr : ∀ w, (∀ k, w ∉ placesOver D.host.E (D.host.g k)) → D.naut.unr (D.naut.locG π w)
  lab : ∀ k v, D.nd.lab k σ v = D.naut.items₂ k (D.naut.plGw k v) (D.naut.locG π (D.naut.plGw k v))
  cusp : D.ntypes.cuspidal σ
structure IsResidual {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (r : GalE D →* GL (Fin D.R.r) (Qbar l)) (σ : D.what₂.FT)
    (w : D.what₂.places.Pl) (red : Zbar l →+* FbAt D w) : Prop where
  ss : IsSSRep (D.ntypes.rbar σ w)
  charpoly : ∀ g, ∃ p : (Zbar l)[X],
    p.map (Zbar l).subtype = ((r g : GL (Fin D.R.r) (Qbar l)) : Matrix (Fin D.R.r) (Fin D.R.r) (Qbar l)).charpoly ∧
    p.map red = ((D.ntypes.rbar σ w g : GL (Fin D.R.r) (FbAt D w)) : Matrix (Fin D.R.r) (Fin D.R.r) (FbAt D w)).charpoly
  teich : ∀ k, l ≠ D.host.g k → ∀ (v : D.nd.PlG k) x, x ≠ 0 → ∀ z : Zbar l,
    (z : Qbar l) = ι.symm (D.ntypes.teichC k x) → red z = D.ntypes.iota k v w x
section Comparison₂
variable (C : CharFrame D) (art : Ideles D.host.E →* Gab D.host.E D.nd.Om) {X : NTw D.R D.host D.what₂ D.LL0 D.nd}
def jIdx {i : X.Tw} (s : X.Sig i) : Fin D.R.m := ⟨X.jS i s - 1, by have := X.jS_range i s; omega⟩
structure IsChars {i : X.Tw} {b : Bool} (ρ : Reading X i b) : Prop where
  chi : ∀ j : Fin D.R.m, ∃ n, IsGal art ρ.κ ρ.ι (blockChar C (X.l i) j) n (X.chi1 i (j.1 + 1) b)
  tame : ∀ (j : Fin D.R.m) (k : Fin 2), X.l i ≠ D.host.g k → ∀ v : D.nd.PlG k, ∃ u : (ZMod (D.host.g k))ˣ,
    (u = D.nd.chiT k v j ∨ u = (D.nd.chiT k v j)⁻¹) ∧
    ρ.toC ((X.chi1 i (j.1 + 1) b (D.ntypes.tg k v) : (X.O0 i)ˣ) : X.O0 i) = D.ntypes.teichC k (toFb D k u)
structure IsTripleWith {i : X.Tw} {b : Bool} (ρ : Reading X i b) (s : X.Sig i) (σ : D.what₂.FT) (π : D.naut.CG D.R.r)
    (r : GalE D →* GL (Fin D.R.r) (Qbar (X.l i))) (ν : GalE D →* (X.O0 i)ˣ) (w : D.what₂.places.Pl)
    (red : Zbar (X.l i) →+* FbAt D w) : Prop where
  good : D.nd.goodRow σ
  occurs : D.what₂.isot (X.jS i s) σ ≠ ⊥
  param : IsParam σ π
  gal : IsGaloisRepOf D π (X.l i) ρ.ι r
  shift : ∃ n, IsGal art ρ.κ ρ.ι (shiftChar C) n ν
  rho : ∀ g, ((X.rhoS i s g : GL (Fin D.R.r) (X.O0 i)) : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i)).map (toQ ρ.κ) =
    toQ ρ.κ ((ν g : (X.O0 i)ˣ) : X.O0 i) •
      ((r g : GL (Fin D.R.r) (Qbar (X.l i))) : Matrix (Fin D.R.r) (Fin D.R.r) (Qbar (X.l i)))
  hecke : ∀ k P, k ≤ D.R.r → IsSplitPl D.host P → P ∉ X.S0 i → ∃ x : X.O0 i,
    algebraMap (X.O0 i) (X.O i) x = X.hEig i s k P ∧ ρ.toC x = heckeVal (muBase C (X.l i) (jIdx s)) π k P
  induces : ρ.Induces w
  residual : IsResidual ρ.ι r σ w red
def IsTripleAt {i : X.Tw} {b : Bool} (ρ : Reading X i b) (s : X.Sig i) : Prop :=
  ∃ σ π r ν w red, IsTripleWith C art ρ s σ π r ν w red
structure IsTripleFor (Y : NExp D.R D.host D.what₂ D.LL0 D.nd X) : Prop where
  artin : IsGlobalArtin art
  evidence : ∀ i, X.NonzeroIndexPlace i → ∀ b : Bool, ∃ ρ : Reading X i b, IsChars C art ρ ∧
    ∀ s : X.Sig i, X.side i s = b → IsTripleAt C art ρ s
  vec : ∀ i, X.NonzeroIndexPlace i → ∀ s : X.Sig i, Formalism.MainNotions.BlochKatoReduction.Gen.goodE Y i s
  all : Y.sig_all
end Comparison₂
def IsTripleOf {X : NTw D.R D.host D.what₂ D.LL0 D.nd} (Y : NExp D.R D.host D.what₂ D.LL0 D.nd X) : Prop :=
  ∃ (C : CharFrame D) (art : Ideles D.host.E →* Gab D.host.E D.nd.Om), IsTripleFor C art Y
def IsTriple (D : D7) : Prop := IsTripleOf D.nexp
section ReadingAPI
variable {X : NTw D.R D.host D.what₂ D.LL0 D.nd} {i : X.Tw} {b : Bool}
end ReadingAPI
section Chars
variable (C : CharFrame D)
def hframe : GlobalTheory.Mem.Chr.HFrame D.host (fun j => eExp D j) :=
  ⟨C.P, C.W, C.mu0, C.eta, C.chiPsi, C.del, C.del', C.isMu0, C.isEta, C.isChi, C.isDel, C.isDel'⟩
variable {C} {X : NTw D.R D.host D.what₂ D.LL0 D.nd} {i : X.Tw} {b : Bool} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om}
end Chars
section Values
variable (μ : HChar D.host.E) (π : D.naut.CG D.R.r) (P : PlE D.host)
end Values
section API
variable {C : CharFrame D} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} {X : NTw D.R D.host D.what₂ D.LL0 D.nd}
  {i : X.Tw} {b : Bool} {ρ : Reading X i b} {s : X.Sig i} {σ : D.what₂.FT} {π : D.naut.CG D.R.r}
  {r : GalE D →* GL (Fin D.R.r) (Qbar (X.l i))} {ν : GalE D →* (X.O0 i)ˣ} {w : D.what₂.places.Pl}
  {red : Zbar (X.l i) →+* FbAt D w}
variable {Y : NExp D.R D.host D.what₂ D.LL0 D.nd X}
end API
end GlobalTheory.Triple
end


