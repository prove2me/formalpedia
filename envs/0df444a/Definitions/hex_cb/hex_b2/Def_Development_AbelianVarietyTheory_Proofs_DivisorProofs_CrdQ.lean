-- Prove2me | Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:02:47.0178+00:00
-- url     : https://prove2.me/theorems/cbb27202-dd38-59a8-8daf-ab7c8a5b318b
-- title:
--   Crd Q
-- statement:
--   Definitions and structural lemmas for Crd Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrdQ.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PlaneBasis
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {v : Pl F}
def basV (τ : E →ₐ[F] Fv F v) {b : ℕ} (H : Plane E (b + 2) b) : Matrix (Fin (b + 2)) (Fin (b + 2)) (Fv F v) :=
  fun r i => if h0 : i.1 = 0 then τ (H.x r) else if h : i.1 = b + 1 then τ (H.y r) else
    τ (H.ι r ⟨i.1 - 1, by have := i.2; omega⟩)
def basW (τ : E →ₐ[F] Fv F v) {a b : ℕ} (H' : Plane E (a + (b + 2)) (a + b)) :
    Matrix (Fin (a + (b + 2))) (Fin (a + (b + 2))) (Fv F v) :=
  fun r j => if ha : j.1 = a then τ (H'.x r) else if hb : j.1 = a + b + 1 then τ (H'.y r) else
    if h : j.1 < a then τ (H'.ι r ⟨j.1, by omega⟩) else τ (H'.ι r ⟨j.1 - 1, by have := j.2; omega⟩)
def crdP (τ : E →ₐ[F] Fv F v) {b : ℕ} (H : Plane E (b + 2) b) : Matrix (Fin (b + 2)) (Fin (b + 2)) (Fv F v) :=
  (basV τ H)ᵀ⁻¹
def crdQ (τ : E →ₐ[F] Fv F v) {a b : ℕ} (H' : Plane E (a + (b + 2)) (a + b)) :
    Matrix (Fin (a + (b + 2))) (Fin (a + (b + 2))) (Fv F v) :=
  (basW τ H')⁻¹
end GlobalTheory.PlaneBasis
end


