-- Prove2me | Definitions.hex_7a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensInclInjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensInclInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:40:45.521077+00:00
-- url     : https://prove2.me/theorems/7a2a58e1-0c56-568e-a8bf-cb635089aca4
-- title:
--   Tens Incl Injective
-- statement:
--   Definitions and structural lemmas for Tens Incl Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensInclInjective.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0a.hex_11.Thm_GlobalTheory_Eis_EisCoeffAt_leftInv
import Theorems.hex_35.hex_72.Thm_GlobalTheory_Eis_EisValueAt_leftInv
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a4.hex_a9.Thm_GlobalTheory_UAut_IsConstTermOn_leftInv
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
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
namespace GlobalTheory.FockIncl
section Index
variable {R S : ℕ}
def skipIx (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) : Ix R S → Ix (R + 1) (S + 1)
  | .inl i => .inl (r₀.succAbove i)
  | .inr j => .inr (s₀.succAbove j)
end Index
section Pol
variable (P Q : ℕ) {R S : ℕ}
def polIncl (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) : Formalism.BasicNotions.TH.Pol P Q R S →ₐ[ℂ] Formalism.BasicNotions.TH.Pol P Q (R + 1) (S + 1) :=
  MvPolynomial.rename (Prod.map id (skipIx r₀ s₀))
def harmTy (R S : ℕ) (x : ℚ) : Submodule ℂ (Formalism.BasicNotions.TH.Pol P Q R S) :=
  Submodule.span ℂ {f | f ∈ GlobalTheory.FockAlg.harm1 P Q R S ∧
    ∀ X : Mat P Q, IsKC X → fockAct1 P Q R S X f = ((x : ℂ) * X.trace) • f}
end Pol
section Tens
variable (F : Type) [Field F] [NumberField F] (P Q : ℕ) {R S : ℕ}
def tensIncl (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) : Tens F P Q R S →ₗ[ℂ] Tens F P Q (R + 1) (S + 1) :=
  PiTensorProduct.map fun _ => (polIncl P Q r₀ s₀).toLinearMap
def tensHarm (R S : ℕ) (x : InfinitePlace F → ℚ) : Submodule ℂ (Tens F P Q R S) :=
  Submodule.span ℂ {T | ∃ f : InfinitePlace F → Formalism.BasicNotions.TH.Pol P Q R S, (∀ w, f w ∈ harmTy P Q R S (x w)) ∧
    T = PiTensorProduct.tprod ℂ f}
end Tens
section Maps
variable {V Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
open Classical in

def leftInv (Φ : V →ₗ[ℂ] Z) : Z →ₗ[ℂ] V :=
  if h : Function.Injective Φ then Classical.choose (Φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)) else 0
end Maps
section Fock
variable {F : Type} [Field F] [NumberField F] {P Q R S : ℕ} {κ₁ κ : Type} [Fintype κ₁] [Fintype κ]
def fockIncl (Φ₁ : Tens F P Q R S →ₗ[ℂ] SInf F κ₁) (Φ : Tens F P Q (R + 1) (S + 1) →ₗ[ℂ] SInf F κ) (r₀ : Fin (R + 1))
    (s₀ : Fin (S + 1)) : SInf F κ₁ →ₗ[ℂ] SInf F κ :=
  Φ ∘ₗ tensIncl F P Q r₀ s₀ ∘ₗ leftInv Φ₁
end Fock
section Frames
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d d₁ R S : ℕ}
def IsCompat (B : Base F E) (H' : Plane E d d₁) (C : InfinitePlace F → Matrix (Fin d) (Ix (R + 1) (S + 1)) ℂ)
    (C₁ : InfinitePlace F → Matrix (Fin d₁) (Ix R S) ℂ) (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) : Prop :=
  ∀ w i c, C w i (skipIx r₀ s₀ c) = (H'.ι.map (B.emb w).1 * C₁ w) i c
def halfKap (B : Base F E) : InfinitePlace F → ℚ := fun w => ((B.mα w - B.mβ w : ℤ) : ℚ) / 2
end Frames
end GlobalTheory.FockIncl
namespace GlobalTheory.FockIncl
variable (F : Type) [Field F] [NumberField F] (P Q : ℕ) {R S : ℕ}
end GlobalTheory.FockIncl


