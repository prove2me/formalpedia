-- Prove2me | Definitions.hex_f1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntersectionFamilySymmetric
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IntersectionFamilySymmetric
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:20:56.380887+00:00
-- url     : https://prove2.me/theorems/f1e06f4a-6cd5-53c6-81e3-b76da2ae8439
-- title:
--   Intersection Family Symmetric
-- statement:
--   Definitions and structural lemmas for Intersection Family Symmetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IntersectionFamilySymmetric.lean

import Mathlib
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial
open scoped Classical
namespace GlobalTheory.DZA
def KO (k : Type) [Field k] [ValuativeRel k] (n : ℕ) : Subgroup (GL (Fin n) k) :=
  (GeneralLinearGroup.map (algebraMap 𝒪[k] k)).range
def K1 {k : Type} [Field k] [ValuativeRel k] {F : Type} [Field F] (rd : 𝒪[k] →+* F) (n : ℕ) : Subgroup (GL (Fin n) k) :=
  (GeneralLinearGroup.map rd).ker.map (GeneralLinearGroup.map (algebraMap 𝒪[k] k))
def infl {k : Type} [Field k] [ValuativeRel k] {F : Type} [Field F] (rd : 𝒪[k] →+* F) {n : ℕ}
    (fb : GL (Fin n) F → ℂ) (x : GL (Fin n) k) : ℂ :=
  if h : ∃ y : GL (Fin n) 𝒪[k], GeneralLinearGroup.map (algebraMap 𝒪[k] k) y = x then
    fb (GeneralLinearGroup.map rd h.choose) else 0
def IsFinNorm {F F' : Type} [Field F] [Field F'] [Algebra F F'] (s : F' ≃ₐ[F] F') {n : ℕ}
    (δ : GL (Fin n) F') (γ : GL (Fin n) F) : Prop :=
  IsConj (GlobalTheory.LBC.incl F' n γ) (GlobalTheory.LBC.norm F s δ)
def normLift {F F' : Type} [Field F] [Field F'] [Algebra F F'] (s : F' ≃ₐ[F] F') {n : ℕ}
    (fb : GL (Fin n) F → ℂ) (δ : GL (Fin n) F') : ℂ :=
  if h : ∃ γ, IsFinNorm s δ γ then fb h.choose else 0
def InflMatching : Prop :=
  ∀ (k K : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra k K],
    Continuous (algebraMap k K) → CharZero k →
    ∀ (F F' : Type) [Field F] [Fintype F] [Field F'] [Fintype F'] [Algebra F F'],
      Module.finrank F F' = Module.finrank k K →
    ∀ (rk : 𝒪[k] →+* F) (rK : 𝒪[K] →+* F'), Function.Surjective rk → Function.Surjective rK →
      (∀ (x : 𝒪[k]) (y : 𝒪[K]), (y : K) = algebraMap k K x → rK y = algebraMap F F' (rk x)) →
    ∀ (s : K ≃ₐ[k] K) (sb : F' ≃ₐ[F] F'),
      (∀ x y : 𝒪[K], (y : K) = s x → rK y = sb (rK x)) →
      (∀ z : F', sb z = z ^ Fintype.card F) →
    ∀ (n : ℕ) (fb : GL (Fin n) F → ℂ), (∀ a b, fb (b⁻¹ * a * b) = fb a) →
      (∀ δ : GL (Fin n) K, (GlobalTheory.LBC.norm k s δ : Matrix (Fin n) (Fin n) K).charpoly.Separable →
        ∀ γ : GL (Fin n) k, (γ : Matrix (Fin n) (Fin n) k).charpoly.map (algebraMap k K) =
            (GlobalTheory.LBC.norm k s δ : Matrix (Fin n) (Fin n) K).charpoly →
          GlobalTheory.BCT.twOrb (GlobalTheory.LBC.galAct s n) (KO K n) δ (infl rK (normLift sb fb)) =
            GlobalTheory.BCT.twOrb (MonoidHom.id _) (KO k n) γ (infl rk fb)) ∧
      (∀ γ : GL (Fin n) k, (γ : Matrix (Fin n) (Fin n) k).charpoly.Separable →
        GlobalTheory.BCT.twOrb (MonoidHom.id _) (KO k n) γ (infl rk fb) ≠ 0 →
          ∃ δ : GL (Fin n) K, (γ : Matrix (Fin n) (Fin n) k).charpoly.map (algebraMap k K) =
            (GlobalTheory.LBC.norm k s δ : Matrix (Fin n) (Fin n) K).charpoly)
end GlobalTheory.DZA


