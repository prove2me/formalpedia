-- Prove2me | Definitions.hex_1d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactZeroInf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactZeroInf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:20:37.706174+00:00
-- url     : https://prove2.me/theorems/1d3832af-74fd-5799-b3ad-c10c82bbe177
-- title:
--   Fact Zero Inf
-- statement:
--   Definitions and structural lemmas for Fact Zero Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactZeroInf.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.RealB
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def coneB (B : Base F E) {a b : ℕ} (G : Geo σ a (b + 2)) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b))
    (om' : Rep σ G.V' G.W) (ei' : SInf F (Fin (b + 2) × Fin (a + (b + 2))) →L[ℂ] SInf F (Fin b × Fin (a + b)))
    (K : Subgroup (UA σ G.V'.J)) (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))) (ν : Chr F E) :
    SInf F (Fin (b + 2) × Fin (a + (b + 2))) → SInf F (Fin b × Fin (a + b)) :=
  coneInf B G.M' om' ei' K μK μ (shiftB σ H H') ν ((a - (b + 2)) / 2 + 1)
def FactZeroInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (R : RealMaps F a (b + 2)) (R₁ : RealMaps F a b) e, IsEv B G.M G₁.M 1 H'.ι (iso0 a H') e →
    ∀ ei ev, LemF.IsLocPart G.M G₁.M e ei ev →
    ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∃ lam : R.Pi →ₗ[ℂ] R₁.Pi, ∀ f ∈ G.M.Pol B.ψ B.emb, R₁.p (ei f) = lam (R.p f)
def FactConeInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (R : RealMaps F a (b + 2)) (R₁ : RealMaps F a b) e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
    ∀ ei' ev', LemF.IsLocPart G.M' G₁.M' e' ei' ev' → ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K →
    ∀ (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))), μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∃ mu : R.Pi →ₗ[ℂ] R₁.Pi, ∀ f' ∈ G.M'.Pol B.ψ B.emb, R₁.p' (coneB B G H H' om' ei' K μK μ X.ν f') = mu (R.p' f')
def FrobZeroInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (R : RealMaps F a (b + 2)) (R₁ : RealMaps F a b) e, IsEv B G.M G₁.M 1 H'.ι (iso0 a H') e →
    ∀ ei ev, LemF.IsLocPart G.M G₁.M e ei ev →
    ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
    ∀ lam : R.Pi →ₗ[ℂ] R₁.Pi, (∀ f ∈ G.M.Pol B.ψ B.emb, R₁.p (ei f) = lam (R.p f)) →
      IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.β ((a : ℝ) / 2) lam
def FrobConeInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (R : RealMaps F a (b + 2)) (R₁ : RealMaps F a b) e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
    ∀ ei' ev', LemF.IsLocPart G.M' G₁.M' e' ei' ev' → ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K →
    ∀ (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))), μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
    ∀ mu : R.Pi →ₗ[ℂ] R₁.Pi, (∀ f' ∈ G.M'.Pol B.ψ B.emb, R₁.p' (coneB B G H H' om' ei' K μK μ X.ν f') = mu (R.p' f')) →
      IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.β ((a : ℝ) / 2) mu
def NeZeroInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (R : RealMaps F a (b + 2)) (R₁ : RealMaps F a b) e, IsEv B G.M G₁.M 1 H'.ι (iso0 a H') e →
    ∀ ei ev, LemF.IsLocPart G.M G₁.M e ei ev →
    ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∃ f ∈ G.M.Pol B.ψ B.emb, R₁.p (ei f) ≠ 0
def NeConeInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (R : RealMaps F a (b + 2)) (R₁ : RealMaps F a b) e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
    ∀ ei' ev', LemF.IsLocPart G.M' G₁.M' e' ei' ev' → ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K →
    ∀ (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))), μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∃ f' ∈ G.M'.Pol B.ψ B.emb, R₁.p' (coneB B G H H' om' ei' K μK μ X.ν f') ≠ 0
def WeilInfLoc : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X X₂ : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₂ : Rep σ G.V G.W)
    (om₂' : Rep σ G.V' G.W), IsTriple B G X om om' → IsTriple B G X₂ om₂ om₂' →
    (∀ k ∈ UAt σ G.V (evI F), ∀ f : SInf F (Fin a × Fin (a + a')), locOpInf (om (k, 1)) f = locOpInf (om₂ (k, 1)) f) ∧
    ∀ k ∈ UAt σ G.V' (evI F), ∀ f : SInf F (Fin a' × Fin (a + a')), locOpInf (om' (k, 1)) f = locOpInf (om₂' (k, 1)) f
def RealConstB : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (R : RealMaps F a (b + 2)) (R₁ : RealMaps F a b) e, IsEv B G.M G₁.M 1 H'.ι (iso0 a H') e →
    ∀ ei ev, LemF.IsLocPart G.M G₁.M e ei ev → ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
    ∀ ei' ev', LemF.IsLocPart G.M' G₁.M' e' ei' ev' → ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K →
    ∀ (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))), μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∃ (lam : R.Pi →ₗ[ℂ] R₁.Pi) (u : ℂ), u ≠ 0 ∧ ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf →
      IsMatched B G₁ X om₁ om₁' R₁ Rf₁ → (∀ f ∈ G.M.Pol B.ψ B.emb, R₁.p (ei f) = lam (R.p f)) ∧
        ∀ f' ∈ G.M'.Pol B.ψ B.emb, R₁.p' (coneB B G H H' om' ei' K μK μ X.ν f') = u • lam (R.p' f')
end GlobalTheory.ThK.RealB
end


