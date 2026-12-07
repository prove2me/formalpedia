-- Prove2me | Definitions.hex_a8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealConstA
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealConstA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:20:34.836559+00:00
-- url     : https://prove2.me/theorems/a86740e7-b509-5b8b-bfbf-d5d43cbaa555
-- title:
--   Real Const A
-- statement:
--   Definitions and structural lemmas for Real Const A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealConstA.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.RealA
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def coneA (B : Base F E) {b a' : ℕ} (G : Geo σ (b + 2) a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a'))
    (om : Rep σ G.V G.W) (ei : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')))
    (K : Subgroup (UA σ G.V.J)) (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))) (ν : Chr F E) :
    SInf F (Fin (b + 2) × Fin (b + 2 + a')) → SInf F (Fin b × Fin (b + a')) :=
  coneInf B G.M om ei K μK μ (shiftA H H') ν ((b + 2 - a') / 2)
def FrobConeA : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (R : RealMaps F (b + 2) a') (R₁ : RealMaps F b a') e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ ei ev, LemF.IsLocPart G.M G₁.M e ei ev → ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K →
    ∀ (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))), μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
    ∀ A : R.Pi →ₗ[ℂ] R₁.Pi, (∀ f ∈ G.M.Pol B.ψ B.emb, R₁.p (coneA B G H H' om ei K μK μ X.ν f) = A (R.p f)) →
      IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.α ((a' : ℝ) / 2) A
def FrobZeroA : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (R : RealMaps F (b + 2) a') (R₁ : RealMaps F b a') e', IsEv B G.M' G₁.M' 1 H'.ι (iso0 a' H') e' →
    ∀ ei' ev', LemF.IsLocPart G.M' G₁.M' e' ei' ev' →
    ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
    ∀ A' : R.Pi →ₗ[ℂ] R₁.Pi, (∀ f' ∈ G.M'.Pol B.ψ B.emb, R₁.p' (ei' f') = A' (R.p' f')) →
      IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.α ((a' : ℝ) / 2) A'
def NeConeA : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (R : RealMaps F (b + 2) a') (R₁ : RealMaps F b a') e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ ei ev, LemF.IsLocPart G.M G₁.M e ei ev → ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K →
    ∀ (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))), μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∃ f ∈ G.M.Pol B.ψ B.emb, R₁.p (coneA B G H H' om ei K μK μ X.ν f) ≠ 0
def NeZeroA : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (R : RealMaps F (b + 2) a') (R₁ : RealMaps F b a') e', IsEv B G.M' G₁.M' 1 H'.ι (iso0 a' H') e' →
    ∀ ei' ev', LemF.IsLocPart G.M' G₁.M' e' ei' ev' →
    ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∃ f' ∈ G.M'.Pol B.ψ B.emb, R₁.p' (ei' f') ≠ 0
def RealConstA : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (R : RealMaps F (b + 2) a') (R₁ : RealMaps F b a') e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ ei ev, LemF.IsLocPart G.M G₁.M e ei ev → ∀ e', IsEv B G.M' G₁.M' 1 H'.ι (iso0 a' H') e' →
    ∀ ei' ev', LemF.IsLocPart G.M' G₁.M' e' ei' ev' → ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K →
    ∀ (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))), μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∃ (lam : R.Pi →ₗ[ℂ] R₁.Pi) (u : ℂ), u ≠ 0 ∧ ∀ X om om' Rf om₁ om₁' Rf₁, IsMatched B G X om om' R Rf →
      IsMatched B G₁ X om₁ om₁' R₁ Rf₁ → (∀ f ∈ G.M.Pol B.ψ B.emb, R₁.p (coneA B G H H' om ei K μK μ X.ν f) = lam (R.p f)) ∧
        ∀ f' ∈ G.M'.Pol B.ψ B.emb, R₁.p' (ei' f') = u⁻¹ • lam (R.p' f')
end GlobalTheory.ThK.RealA
end


