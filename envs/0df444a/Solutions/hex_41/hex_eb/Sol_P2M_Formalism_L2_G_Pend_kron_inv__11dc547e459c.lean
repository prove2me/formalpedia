-- Prove2me | solution 1 for P2M_Formalism_L2_G_Pend_kron_inv__11dc547e459c
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:30:10.611116+00:00
-- url     : https://prove2.me/submissions/897de62b-2eeb-46d0-9540-f75f5233646c

import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')
variable {X : Sys p} (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ} {La : X.Lt j}
  {La' : X.Lt (j + 1)} (φ : Frm X j La La')
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (Pf Kc φ v s ⊗ₖ Qf Kc φ v s) * (Pi Kc φ v s ⊗ₖ Qi Kc φ v s) = 1  := by
  have hm : ∀ (j' : ℕ) (A B : Matrix (Fin ((X.Pj j').m + 1)) (Fin ((X.Pj j').m + 1)) (X.G.P.Qq v)),
      mAt X Kc j' v s A * mAt X Kc j' v s B = mAt X Kc j' v s (A * B) := by
    intro j' A B
    unfold mAt
    rw [Matrix.submatrix_mul_equiv, ← Matrix.map_mul]
  have hone : ∀ j' : ℕ, mAt X Kc j' v s (1 : Matrix (Fin ((X.Pj j').m + 1)) (Fin ((X.Pj j').m + 1)) (X.G.P.Qq v)) = 1 := by
    intro j'
    unfold mAt
    simp
  have hinv : ∀ (j' : ℕ) (g : GL (Fin ((X.Pj j').m + 1)) (X.G.P.Qq v)),
      mAt X Kc j' v s (((g⁻¹ : GL _ _) : Matrix _ _ _)) * mAt X Kc j' v s ((g : Matrix _ _ _)) = 1 := by
    intro j' g
    rw [hm, ← Units.val_mul, inv_mul_cancel, Units.val_one, hone]
  unfold Pf Pi Qf Qi
  split_ifs with ho
  · rw [← Matrix.mul_kronecker_mul]
    rw [hinv j (φ.g v), ← Matrix.transpose_mul, hinv (j + 1) (φ.g' v), Matrix.transpose_one, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul]
    rw [← Matrix.transpose_mul, hinv j (φ.g v), hinv (j + 1) (φ.g' v), Matrix.transpose_one, Matrix.one_kronecker_one]



