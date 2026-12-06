-- Prove2me | Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:58:24.894745+00:00
-- url     : https://prove2.me/theorems/ae73d9f9-0b15-5cce-83e9-d189f6560c84
-- title:
--   Is Cusp W
-- statement:
--   Definitions and structural lemmas for Is Cusp W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspW.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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
namespace GlobalTheory.ThKLiftCusp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def kern {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (om : Rep σ X W)
    (Ψ Φ : (Fin n × Fin d → AF F) → ℂ) (h h' : UA σ W.J) : ℂ :=
  ∫ g in M.dom, theta om Ψ g h * (starRingEnd ℂ) (theta om Φ g h') ∂M.μ
variable (σ) in

def formA {d : ℕ} (J : Matrix (Fin d) (Fin d) E) (x y : Fin d → AE F E) : AE F E :=
  x ⬝ᵥ incM F J *ᵥ fun i => cA σ (y i)
variable (σ) in

def unipSp {d j : ℕ} (W : Spc F E d) (Y : Matrix (Fin d) (Fin j) E) : Subgroup (UA σ W.J) :=
  Subgroup.closure {u | mat u * incM F Y = incM F Y ∧
    (∀ z, (∀ k, formA σ W.J z (incV F fun i => Y i k) = 0) → ∃ a, mat u *ᵥ z = z + incM F Y *ᵥ a) ∧
    ∀ z k, formA σ W.J (mat u *ᵥ z - z) (incV F fun i => Y i k) = 0}
def IsCuspW {d : ℕ} (W : Spc F E d) (f : UA σ W.J → ℂ) : Prop :=
  ∀ (j : ℕ) (Y : Matrix (Fin d) (Fin j) E), 1 ≤ j → Function.Injective Y.mulVec →
    (∀ k l, form σ W.J (fun i => Y i k) (fun i => Y i l) = 0) →
    ∀ (μ : Measure (unipSp σ W Y)) (𝓕 : Set (unipSp σ W Y)), μ.IsHaarMeasure →
      IsFundamentalDomain ((ratU σ W.J).subgroupOf (unipSp σ W Y)) 𝓕 μ → μ 𝓕 = 1 →
      ∀ h, ∫ u in 𝓕, f (u.1 * h) ∂μ = 0
end GlobalTheory.ThKLiftCusp
end


