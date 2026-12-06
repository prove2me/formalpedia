-- Prove2me | Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:30:03.603601+00:00
-- url     : https://prove2.me/theorems/25465c2f-8a4e-571e-ac0b-fac9eb848857
-- title:
--   Is Block Centre
-- statement:
--   Definitions and structural lemmas for Is Block Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBlockCentre.lean

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet Matrix
open Formalism.UG (cT)
open scoped TensorProduct
namespace GlobalTheory.LeviBlockRealization
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
def leftTr (h : GAd σ J) : Module.End ℂ (GAd σ J → ℂ) := LinearMap.funLeft ℂ ℂ (fun g => h * g)
variable (F) in

def diagonalMulSingle (i : Fin r) (a : AF F ⊗[F] E) : Matrix (Fin r) (Fin r) (AF F ⊗[F] E) :=
  diagonal (Function.update 1 i a)
def IsBlockCentre (X Y : Matrix (Fin n) (Fin r) E) (i : Fin r) (e : (AF F ⊗[F] E)ˣ) (h : GAd σ J) : Prop :=
  (matHom _ σ J h).1 * adMat F X = adMat F X * diagonalMulSingle F i (e : AF F ⊗[F] E) ∧
  (matHom _ σ J h).1 * adMat F Y = adMat F Y * diagonalMulSingle F i (sigR (AF F) σ ((e⁻¹ : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E)) ∧
  ∀ z : Fin n → E, (cT (σ : E →+* E) X * J) *ᵥ z = 0 → (cT (σ : E →+* E) Y * J) *ᵥ z = 0 →
    (matHom _ σ J h).1 *ᵥ (fun k => inclR (F := F) (AF F) (z k)) = fun k => inclR (F := F) (AF F) (z k)
end GlobalTheory.LeviBlockRealization
end


