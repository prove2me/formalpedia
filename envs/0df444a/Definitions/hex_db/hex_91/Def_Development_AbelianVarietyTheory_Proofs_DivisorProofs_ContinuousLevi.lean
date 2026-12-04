-- Prove2me | Definitions.hex_db.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLevi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLevi
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:45:28.043121+00:00
-- url     : https://prove2.me/theorems/db914be3-0434-5e37-8faf-412eb6476790
-- title:
--   Continuous Levi
-- statement:
--   Definitions and structural lemmas for Continuous Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLevi.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.LeviCont
def cols {n₁ : ℕ} {A : Type} (ι : Matrix (Fin (n₁ + 2)) (Fin n₁) A) (x y : Fin (n₁ + 2) → A) :
    Fin (n₁ + 2) → Fin (n₁ + 2) → A :=
  Fin.snoc (α := fun _ => Fin (n₁ + 2) → A) (Fin.snoc (α := fun _ => Fin (n₁ + 2) → A) (fun j i => ι i j) x) y
def colMat {n₁ : ℕ} {A : Type} (ι : Matrix (Fin (n₁ + 2)) (Fin n₁) A) (x y : Fin (n₁ + 2) → A) :
    Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) A :=
  (Matrix.of (cols ι x y))ᵀ
section Indep
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Indep
end GlobalTheory.LeviCont


