-- Prove2me | Definitions.hex_d5.hex_87.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ValLeOneOfIsIntegral
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_ValLeOneOfIsIntegral
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:25:14.389255+00:00
-- url     : https://prove2.me/theorems/d5874a72-6640-4537-ad1a-1fbd6b1b5c62
-- title:
--   Val Le One Of Is Integral
-- statement:
--   Definitions and structural lemmas for Val Le One Of Is Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ValLeOneOfIsIntegral.lean

import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_37.hex_8d.Thm_Formalism_L2_NR_rowSig_csd_ralg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open scoped Pointwise
namespace Formalism.L2.NR
def RowPolLL (D : D7) : Prop :=
  ∀ (i : D.nd.Loc) (σ : D.what₂.FT) (Sig : List (Part D.naut.CG)), Formalism.MainNotions.N.HasParamW D.nd D.naut i σ Sig →
    ∀ᶠ w in Filter.cofinite, ∃ p : Polynomial D.what₂.LL, p.map D.what₂.embLL =
      Formalism.MainNotions.N.galPol D.naut (D.naut.lpTw (Formalism.MainNotions.N.isoLoc D.nd D.naut Sig w) ((1 - (D.R.r : ℝ)) / 2))
structure NRhoTied (D : D7) : Prop where
  rbarSS : ∀ (σ : D.what₂.FT) (lam : D.what₂.places.Pl), (∃ a : D.nd.Loc, D.nd.w a = lam) →
    Formalism.MainNotions.N.IsSSRep (D.ntypes.rbar σ lam)
  rbar : ∀ (i : D.nd.Loc) (σ : D.what₂.FT), D.what₂.isot (D.nd.j i) σ ≠ ⊥ → D.nd.goodRow σ →
    ∀ (Sig : List (Part D.naut.CG)) (ρ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin D.R.r) (D.nd.O i)),
      Formalism.MainNotions.N.HasParamW D.nd D.naut i σ Sig → Formalism.MainNotions.N.IsRepOfSig D.nd D.naut i Sig ρ →
      ∀ g, (((D.ntypes.rbar σ (D.nd.w i) g : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) _).charpoly).map
          (Formalism.MainNotions.N.fbCast (D.nd.w_l i) (D.what₂.places.resChar_prime (D.nd.w i)) (D.nd.lPrime i).out).toRingHom =
        ((ρ g : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i)).charpoly.map
          ((D.naut.kFbar i).comp (IsLocalRing.residue (D.nd.O i)))
  rhoS : ∀ (hP : RowPar D) (hG : GalRepEx D) (hC : ClassFieldHeckeAlgebraic D) (hη : EtaShiftInt D)
    (a : D.nd.Loc) (s : D.ntw.Sig (D.ntw.twOf a)), D.ntw.side _ s = D.ntw.twSide a → D.ntw.jS _ s = D.nd.j a →
    ∃ (σ : D.what₂.FT) (hσ : D.what₂.isot (D.nd.j a) σ ≠ ⊥) (hg : D.nd.goodRow σ),
      ∀ (π : D.naut.CG D.R.r) (hS : rowSig D a σ = [⟨D.R.r, π, 1⟩]),
        IsConjRep (Formalism.MainNotions.N.mapRep ((Formalism.MainNotions.N.iotaOQ D.nd D.naut a).comp (D.ntw.twist₂ a)) (D.ntw.rhoS _ s))
          (rhoOfRow D hG hC hη a π (rowSig_csd_ralg D hP a σ hσ hg π hS).1 (rowSig_csd_ralg D hP a σ hσ hg π hS).2)
section transport
variable {E Ω L : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [Field L] [NumberField L]
theorem val_le_one_of_isIntegral (B : ValuationSubring Ω) {y : Ω} (hy : IsIntegral ℤ y) : B.valuation y ≤ 1 :=
  (Valuation.valuationSubring.integers B.valuation).isIntegral_iff_v_le_one.mp (IsIntegral.tower_top hy)
theorem val_k_le_one (k : AlgebraicClosure L ≃+* Ω) (B : ValuationSubring Ω) (x : 𝓞 (AlgebraicClosure L)) :
    B.valuation (k (x : AlgebraicClosure L)) ≤ 1 := by
  apply val_le_one_of_isIntegral
  have hx : IsIntegral ℤ (x : AlgebraicClosure L) := x.2
  exact hx.map (k.toRingHom.toIntAlgHom)
def intoB (k : AlgebraicClosure L ≃+* Ω) (B : ValuationSubring Ω) : 𝓞 (AlgebraicClosure L) →+* B :=
  (k.toRingHom.comp (algebraMap (𝓞 (AlgebraicClosure L)) (AlgebraicClosure L))).codRestrict B
    (fun x => (B.valuation_le_one_iff _).mp (val_k_le_one k B x))
def primeOf (k : AlgebraicClosure L ≃+* Ω) (B : ValuationSubring Ω) : Ideal (𝓞 (AlgebraicClosure L)) :=
  (IsLocalRing.maximalIdeal B).comap (intoB k B)
instance primeOf_isPrime (k : AlgebraicClosure L ≃+* Ω) (B : ValuationSubring Ω) : (primeOf k B).IsPrime :=
  Ideal.comap_isPrime _ _
end transport
section charpolyInv
variable {K : Type} [Field K]
end charpolyInv
section norm
end norm
section ss
variable {Γ : Type} [Group Γ] {K : Type} [Field K] {n : ℕ}
end ss
section krull
variable {E Ω L : Type} [Field E] [Field Ω] [Algebra E Ω] [Field L]
end krull
section transfer
variable {E Ω L : Type} [Field E] [Field Ω] [Algebra E Ω] [Field L]
variable {K : Type} [Field K] [TopologicalSpace K] {a b : ℕ}
end transfer
section gal
variable (D : D7) (T : NormalizedHeckeDataPlaceholder D)
def TempCSD : Prop :=
  ∀ (a : ℕ) (π : D.naut.CG a), 1 ≤ a → D.naut.csd π → D.naut.ralg π → ∀ w, D.naut.tempered (D.naut.locG π w)
def PurityN : Prop :=
  ∀ a (π : D.naut.CG a), D.naut.ralg π → ∃ w₀ : ℂ, ∀ τ : D.host.E →+* ℂ,
    D.naut.infG π (τ.comp (D.host.conj : D.host.E ≃ₐ[ℚ] D.host.E).toRingEquiv.toRingHom) =
      (D.naut.infG π τ).map (w₀ - ·)
end gal
end Formalism.L2.NR


