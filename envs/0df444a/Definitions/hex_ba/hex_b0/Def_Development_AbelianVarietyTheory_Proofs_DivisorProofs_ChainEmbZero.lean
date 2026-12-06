-- Prove2me | Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:37:52.322769+00:00
-- url     : https://prove2.me/theorems/bab0a213-a3cd-5f40-9d74-980be645df16
-- title:
--   Chain Emb Zero
-- statement:
--   Definitions and structural lemmas for Chain Emb Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainEmbZero.lean

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.FlagCT
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def chainEmb {d d₁ : ℕ} (H' : Plane E d d₁) (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1)))
    (k : ℕ) : Matrix (Fin d) (Fin (d₁ - 2 * k)) E :=
  Nat.rec (motive := fun k => Matrix (Fin d) (Fin (d₁ - 2 * k)) E) H'.ι (fun k M => M * (pl k).ι) k
def flagX {d d₁ : ℕ} (H' : Plane E d d₁) (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))) (r : ℕ) :
    Matrix (Fin d) (Fin r) E :=
  Matrix.of fun a k => if k.1 = 0 then H'.x a else (chainEmb H' pl (k.1 - 1) *ᵥ (pl (k.1 - 1)).x) a
def flagY {d d₁ : ℕ} (H' : Plane E d d₁) (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))) (r : ℕ) :
    Matrix (Fin d) (Fin r) E :=
  Matrix.of fun a k => if k.1 = 0 then H'.y a else (chainEmb H' pl (k.1 - 1) *ᵥ (pl (k.1 - 1)).y) a
variable (σ) in

def unipFlag {d d₁ : ℕ} (W : Spc F E d) (H' : Plane E d d₁) (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1)))
    (i : ℕ) : Subgroup (UA σ W.J) :=
  Subgroup.closure {u | (∃ A : Matrix (Fin (i + 1)) (Fin (i + 1)) (AE F E), A.BlockTriangular id ∧ (∀ k, A k k = 1) ∧
      mat u * incM F (flagX H' pl (i + 1)) = incM F (flagX H' pl (i + 1)) * A) ∧
    ∀ z, ∃ a : Fin (i + 1) → AE F E,
      mat u *ᵥ (incM F (chainEmb H' pl i) *ᵥ z) = incM F (chainEmb H' pl i) *ᵥ z + incM F (flagX H' pl (i + 1)) *ᵥ a}
def IsCTOn {n : ℕ} {W : Spc F E n} (N : Subgroup (UA σ W.J)) (f c : UA σ W.J → ℂ) : Prop :=
  ∀ (μ : Measure N) (𝓕 : Set N), μ.IsHaarMeasure →
    IsFundamentalDomain ((ratU σ W.J).subgroupOf N) 𝓕 μ → μ 𝓕 = 1 → ∀ h, c h = ∫ u in 𝓕, f (u.1 * h) ∂μ
def IsLeviFlag {d d₁ : ℕ} {W : Spc F E d} (H' : Plane E d d₁) (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1)))
    (i : ℕ) {Y : Spc F E (d₁ - 2 * i)} (h₁ : UA σ Y.J) (h : UA σ W.J) : Prop :=
  mat h * incM F (flagX H' pl (i + 1)) = incM F (flagX H' pl (i + 1)) ∧
    mat h * incM F (flagY H' pl (i + 1)) = incM F (flagY H' pl (i + 1)) ∧
    mat h * incM F (chainEmb H' pl i) = incM F (chainEmb H' pl i) * mat h₁
end GlobalTheory.ThK.FlagCT
end


