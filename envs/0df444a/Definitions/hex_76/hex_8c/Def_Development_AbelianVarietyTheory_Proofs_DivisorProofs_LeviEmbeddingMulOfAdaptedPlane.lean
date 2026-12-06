-- Prove2me | Definitions.hex_76.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMulOfAdaptedPlane
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMulOfAdaptedPlane
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:52:52.829542+00:00
-- url     : https://prove2.me/theorems/768ce759-3cdf-5a70-8ba2-497705e1ae48
-- title:
--   Levi Embedding Mul Of Adapted Plane
-- statement:
--   Definitions and structural lemmas for Levi Embedding Mul Of Adapted Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingMulOfAdaptedPlane.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.LeviCommute
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
def cols {E : Type} [Field E] {n₁ : ℕ} (H : Plane E (n₁ + 2) n₁) : Fin (n₁ + 2) → Fin (n₁ + 2) → E :=
  Fin.cons H.x (Fin.cons H.y fun j r => H.ι r j : Fin (n₁ + 1) → Fin (n₁ + 2) → E)
def leviDiag {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n₁ : ℕ}
    (t : (AE F E)ˣ) : Fin (n₁ + 2) → AE F E :=
  Fin.cons t.1 (Fin.cons (cA σ (t⁻¹).1) fun _ => 1 : Fin (n₁ + 1) → AE F E)
end GlobalTheory.LeviCommute


