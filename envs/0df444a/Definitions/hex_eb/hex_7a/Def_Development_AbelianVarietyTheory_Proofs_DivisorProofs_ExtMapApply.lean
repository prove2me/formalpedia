-- Prove2me | Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:26:47.505711+00:00
-- url     : https://prove2.me/theorems/eb7ac3cc-652e-4bf2-85b9-618387290e2c
-- title:
--   Ext Map Apply
-- statement:
--   Definitions and structural lemmas for Ext Map Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapApply.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
namespace GlobalTheory.TorsionForm
def genProd {m : ℕ} (φ : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Fin m)) : Ext m :=
  (S.sort (· ≤ ·)).foldr (fun i acc => ∑ k, φ i k • wedge k acc) (Pi.single ∅ 1)
def extMap {m : ℕ} (φ : Matrix (Fin m) (Fin m) ℂ) : Ext m →L[ℂ] Ext m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ∑ S, w S • genProd φ S
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.smul_sum, smul_smul] }
def fibMat (n : ℕ) {g : ℕ} (a : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (n + n + g)) (Fin (n + n + g)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 0 a)
def frameMap (n : ℕ) {g : ℕ} (D : Matrix (Fin g) (Fin g) ℂ) : Ext (n + n + g) →L[ℂ] Ext (n + n + g) :=
  extMap (fibMat n (D⁻¹)ᴴ)
def frameMapInv (n : ℕ) {g : ℕ} (D : Matrix (Fin g) (Fin g) ℂ) :
    Ext (n + n + g) →L[ℂ] Ext (n + n + g) :=
  extMap (fibMat n Dᴴ)
def kerConj (n : ℕ) {g : ℕ} (D : Matrix (Fin g) (Fin g) ℂ)
    (K : ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext (n + n + g) →L[ℂ] Ext (n + n + g)) :
    ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext (n + n + g) →L[ℂ] Ext (n + n + g) :=
  fun t z z' => frameMap n D ∘L K t (z ᵥ* D⁻¹) (z' ᵥ* D⁻¹) ∘L frameMapInv n D
end GlobalTheory.TorsionForm


