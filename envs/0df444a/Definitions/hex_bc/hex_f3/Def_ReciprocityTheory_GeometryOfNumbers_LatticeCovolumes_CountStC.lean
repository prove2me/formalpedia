-- Prove2me | Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
-- name    : ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:00:29.360659+00:00
-- url     : https://prove2.me/theorems/bcf3c12a-86fb-590e-b8e0-45b83bbe1a7e
-- title:
--   Count St C
-- statement:
--   Definitions and structural lemmas for Count St C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
noncomputable def gramR (h : HermFam K V) {r : ℕ} (v : Fin r → V)
    (w : {w : InfinitePlace K // w.IsReal}) : Matrix (Fin r) (Fin r) ℝ :=
  (h.gram w.1.embedding v).map Complex.re
def ellS (h : HermFam K V) {r : ℕ} (v : Fin r → V) (R : ℝ) :
    Set (Fin r → mixedEmbedding.mixedSpace K) :=
  {y | (∀ w, qR (gramR h v w) (fun i => (y i).1 w) ≤ R ^ 2) ∧
    ∀ w : {w : InfinitePlace K // w.IsComplex}, qC (h.gram w.1.embedding v) (fun i => (y i).2 w) ≤ R ^ 2}
def psi (K : Type*) [Field K] [NumberField K] (r : ℕ) (y : Fin r → mixedEmbedding.mixedSpace K) :
    ({w : InfinitePlace K // w.IsReal} → Fin r → ℝ) × ({w : InfinitePlace K // w.IsComplex} → Fin r → ℂ) :=
  (fun w i => (y i).1 w, fun w i => (y i).2 w)
end ReciprocityTheory.GeometryOfNumbersTheory
namespace ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
def ellT (h : HermFam K V) {r : ℕ} (v : Fin r → V) (R : ℝ) :
    Set (({w : InfinitePlace K // w.IsReal} → Fin r → ℝ) ×
      ({w : InfinitePlace K // w.IsComplex} → Fin r → ℂ)) :=
  (Set.pi univ fun w => {u | qR (gramR h v w) u ≤ R ^ 2}) ×ˢ
    (Set.pi univ fun w : {w : InfinitePlace K // w.IsComplex} =>
      {u | qC (h.gram w.1.embedding v) u ≤ R ^ 2})
def psiL (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    (Fin r → mixedEmbedding.mixedSpace K) →ₗ[ℝ]
      (({w : InfinitePlace K // w.IsReal} → Fin r → ℝ) ×
        ({w : InfinitePlace K // w.IsComplex} → Fin r → ℂ)) where
  toFun := psi K r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end ReciprocityTheory.GeometryOfNumbersTheory


