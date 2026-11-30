-- Prove2me | Definitions.hex_bc.hex_e0.Def_Formalism_LocalToGlobal_UnitaryNorms_CharGal
-- name    : Formalism_LocalToGlobal_UnitaryNorms_CharGal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:10:42.703657+00:00
-- url     : https://prove2.me/theorems/bce0d9ca-f013-4614-8a02-4c2f1f6e125d
-- title:
--   Char Gal
-- statement:
--   Definitions and structural lemmas for Char Gal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharGal.lean

import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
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
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
namespace Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.ConjugateSelfDual ReciprocityTheory.Gal
def toC (D : D7) (i : D.nd.Loc) : D.nd.O i →+* ℂ :=
  ((D.naut.iotaQC i).toRingHom.comp (D.naut.iotaQ i)).comp (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)))
def IsGalOf (D : D7) (i : D.nd.Loc) (U : Set (PlE D.host)) (r : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* (D.nd.O i)ˣ) (χ : HChar D.host.E)
    (s : ℝ) : Prop :=
  ∀ w ∈ U, w ∉ placesOver D.host.E (D.nd.l i) → χ.UnrAt w →
    ∀ (B : ValuationSubring D.nd.Om) (σ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om), IsPlaceOver (F := D.host.E) B w →
      IsFrob (F := D.host.E) B (normV w) σ →
      toC D i ((r σ : (D.nd.O i)ˣ) : D.nd.O i) = ((χ.val w)⁻¹ : ℂˣ).1 * ((normV w : ℕ) : ℂ) ^ ((s : ℝ) : ℂ)
def DeltaRead (D : D7) (C : CharFrame D) : Prop :=
  ∀ (s : D.ntw.Tw) (w : PlE D.host), w ∉ placesOver D.host.E (D.ntw.l s) → (C.delAt (D.ntw.l s)).UnrAt w →
    ∀ (B : ValuationSubring D.nd.Om) (σ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om), IsPlaceOver (F := D.host.E) B w →
      IsFrob (F := D.host.E) B (normV w) σ →
      ∃ x : D.LL0, D.what₂.embLL (x : D.what₂.LL) = (((C.delAt (D.ntw.l s)).val w)⁻¹ : ℂˣ).1 ∧
        algebraMap (D.ntw.O0 s) (FractionRing (D.ntw.O0 s)) ((D.ntw.delta s σ : (D.ntw.O0 s)ˣ) : D.ntw.O0 s) = D.ntw.emb0 s x
structure NGalChrTied (D : D7) (C : CharFrame D) (nch : NChoice D) (Tp : TupTied D C nch) where

  psi_is : ∀ a, IsPsi (D.nd.l a) (D.nd.Q a) (Tp.psi (D.nd.w a))

  psiL : ∀ a, IsGalOf D a Set.univ (D.ntw.psiL a) (Tp.psi (D.nd.w a)) 0

  deltaRead : DeltaRead D C
def PsiChoiceCompatible (D : D7) (C : CharFrame D) (nch : NChoice D) (Tp : TupTied D C nch) : Prop :=
  ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → ∀ v : PlE D.host, v ∉ nch.Q w → v ∉ placesOver D.host.E (D.what₂.places.resChar w) →
    ∀ (B : ValuationSubring D.nd.Om) (σ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om), IsPlaceOver (F := D.host.E) B v →
      IsFrob (F := D.host.E) B (normV v) σ → ∀ y : D.what₂.LL, D.what₂.embLL y = (((Tp.psi w).val v)⁻¹ : ℂˣ).1 →
      nch.embW w y = algebraMap (nch.Oe w) (FractionRing (nch.Oe w)) (algebraMap (D.ntw.Ok (nch.twI w) (nch.k' w)) (nch.Oe w)
        ((nch.psi' w (D.ntw.art (nch.twI w) (nch.Q w) σ) : (D.ntw.Ok (nch.twI w) (nch.k' w))ˣ) : D.ntw.Ok (nch.twI w) (nch.k' w)))
structure CharacterChoiceData' (D : D7) (nch : NChoice D) where
  C : CharFrame D
  val : ValLL0 D C
  tp : TupTied D C nch
  dt : DtTied D C
  n : NCharTied D C nch tp
  gal : NGalChrTied D C nch tp
  psi' : PsiChoiceCompatible D C nch tp
end Formalism.L2.Host


