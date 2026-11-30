-- Prove2me | Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:05:02.057251+00:00
-- url     : https://prove2.me/theorems/63397dff-9eb5-5035-a8db-e1b155e3ff9c
-- title:
--   Theta CB
-- statement:
--   Definitions and structural lemmas for Theta CB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCB.lean

import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsInfEmbUnique
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
namespace Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Emb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def plF (τ : E →+* ℂ) : InfinitePlace F := InfinitePlace.mk (τ.comp (algebraMap F E))
def compF (τ : E →+* ℂ) : Ainf F →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding (plF (F := F) τ)).comp
    (Pi.evalRingHom (fun w : InfinitePlace F => w.Completion) (plF (F := F) τ))
theorem compF_alg [IsTotallyReal F] (τ : E →+* ℂ) (x : F) : compF (F := F) τ (algebraMap F (Ainf F) x) = τ (algebraMap F E x) := by
  have h1 : compF (F := F) τ (algebraMap F (Ainf F) x) = (plF (F := F) τ).embedding x :=
    InfinitePlace.Completion.extensionEmbedding_coe (plF (F := F) τ) _
  rw [h1]
  have hr : ComplexEmbedding.IsReal (τ.comp (algebraMap F E)) := IsTotallyReal.complexEmbedding_isReal _
  unfold plF
  rw [InfinitePlace.embedding_mk_eq_of_isReal hr]
  rfl
def projAt [IsTotallyReal F] (τ : E →+* ℂ) : Ainf F ⊗[F] E →+* ℂ :=
  letI : Algebra F ℂ := (τ.comp (algebraMap F E)).toAlgebra
  (Algebra.TensorProduct.productMap (R := F)
    ({ compF (F := F) τ with commutes' := fun x => compF_alg τ x } : Ainf F →ₐ[F] ℂ)
    ({ τ with commutes' := fun _ => rfl } : E →ₐ[F] ℂ)).toRingHom
def inlA : Ainf F →ₗ[F] AF F where
  toFun a := pairA F a 0
  map_add' a b := Prod.ext rfl (add_zero (0 : Af F)).symm
  map_smul' c a := Prod.ext rfl (smul_zero (A := Af F) c).symm
def inrA : Af F →ₗ[F] AF F where
  toFun b := pairA F 0 b
  map_add' a b := Prod.ext (add_zero (0 : Ainf F)).symm rfl
  map_smul' c a := Prod.ext (smul_zero (A := Ainf F) c).symm rfl
def pairE (a : Ainf F ⊗[F] E) (b : Af F ⊗[F] E) : AF F ⊗[F] E :=
  TensorProduct.map (inlA (F := F)) LinearMap.id a + TensorProduct.map (inrA (F := F)) LinearMap.id b
end Emb
section Raw
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (cm : CMData F E) {T : Type} [Fintype T] (emb : T → E →+* ℂ) (cd : CDHaar)
def IsVolMeasR (W : HSpace E) (μ : Measure (HA (AF F) cm.sig W.gram)) : Prop :=
  μ.IsHaarMeasure ∧
  AllSome (fun θ : T → (Ainf F ⊗[F] E →+* ℂ) => ∀ ρ, IsInfEmb (emb ρ) (θ ρ)) fun θ =>
  AllSome (fun A : ∀ ρ : T, Matrix (Fin (W.sig (emb ρ)).1 ⊕ Fin (W.sig (emb ρ)).2) (Fin W.rank) ℂ =>
    ∀ ρ, (A ρ)ᴴ * Formalism.UG.Jpq (W.sig (emb ρ)).1 (W.sig (emb ρ)).2 * A ρ = W.gram.map (emb ρ)) fun A =>
  ∀ B : ∀ ρ : T, Set (UpqT (W.sig (emb ρ)).1 (W.sig (emb ρ)).2), (∀ ρ, MeasurableSet (B ρ)) →
    μ {h | (∀ y, y ∈ latHat F E {x | ∑ i, x i • W.frame i ∈ W.L0} ↔
          (finMat cm.sig W.gram h).mulVec y ∈ latHat F E {x | ∑ i, x i • W.frame i ∈ W.L0}) ∧
        ∀ ρ, ∃ b ∈ B ρ, UpqT.mat b * A ρ = A ρ * infMat cm.sig W.gram (θ ρ) h} =
      ∏ ρ, cd.cd (W.sig (emb ρ)).1 (W.sig (emb ρ)).2 (B ρ)
def GoodPairR (V : HSpace E) (p : Measure (HA (AF F) cm.sig V.gram) × Set (HA (AF F) cm.sig V.gram)) : Prop :=
  p.1.IsHaarMeasure ∧ IsFundamentalDomain (HFinIn (AF F) cm.sig V.gram) p.2 p.1 ∧ (V.SigOK → IsVolMeasR cm emb cd V p.1)
open Classical in

def pairR (V : HSpace E) : Measure (HA (AF F) cm.sig V.gram) × Set (HA (AF F) cm.sig V.gram) :=
  if h : ∃ p, GoodPairR cm emb cd V p then h.choose else (0, ∅)
def volR (V : HSpace E) : ℝ := ((pairR cm emb cd V).1 (pairR cm emb cd V).2).toReal
end Raw
variable (D : D7)
abbrev InfF : Type := D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)
def th0 : InfF D := fun τ => haveI := D.sp.cm.totReal; projAt (F := D.host.F) (tauE D τ)
variable {D}
end Formalism.L2.Fam.ThC
end


