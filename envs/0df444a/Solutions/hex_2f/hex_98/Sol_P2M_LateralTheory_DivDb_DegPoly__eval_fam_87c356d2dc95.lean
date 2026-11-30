-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_DegPoly__eval_fam_87c356d2dc95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:51:01.499039+00:00
-- url     : https://prove2.me/submissions/cbea32cd-4c43-4b2f-8ac0-85d61aed3bdd

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegPoly₂
namespace LateralTheory.DivDb.DegPoly₂
theorem _root_.solution {C : Type} [Field C] {N n : ℕ} {F : Type} [Field F] [Algebra C F] (x : Mat F N)
    (l : Fin (n+1) → Fin N × Fin N) :
    MvPolynomial.aeval (fun p : Fin N × Fin N => x p.1 p.2)
      ((Matrix.of fun a b : Fin (n+1) => (gen C N ^ (b : ℕ)) (l a).1 (l a).2).det) =
    (Matrix.of fun a b : Fin (n+1) => (x ^ (b : ℕ)) (l a).1 (l a).2).det := by
  set φ := MvPolynomial.aeval (R := C) (fun p : Fin N × Fin N => x p.1 p.2)
  have hG : φ.mapMatrix (gen C N) = x := by
    ext i j; simp [gen, φ, AlgHom.mapMatrix_apply]
  have hpow : ∀ b : ℕ, φ.mapMatrix (gen C N ^ b) = x ^ b := fun b => by rw [map_pow, hG]
  rw [AlgHom.map_det]
  congr 1
  ext a b
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← hpow b,
    AlgHom.mapMatrix_apply, Matrix.map_apply]
end LateralTheory.DivDb.DegPoly₂
