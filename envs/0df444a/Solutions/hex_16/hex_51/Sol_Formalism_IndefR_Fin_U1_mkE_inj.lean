-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.mkE_inj
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:30:45.54581+00:00
-- url     : https://prove2.me/submissions/50465bd7-2ce8-4c44-af58-70ff8541a1af

import Definitions.hex_57.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LinIndepOneDelta
import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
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
noncomputable section
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero F]
variable (σ : E →ₐ[F] E) (δ : E) (hδ : σ δ = -δ) (hδ0 : δ ≠ 0) (h2 : Module.finrank F E = 2)
variable (R : Type) [CommRing R] [Algebra F R]
include σ hδ hδ0 h2
theorem _root_.solution {a b a' b' : R} (h : mkE (F := F) δ R a b = mkE (F := F) δ R a' b') : a = a' ∧ b = b'  := by
  have key : ∀ a b : R, mkE δ R a b = a • bR σ δ hδ hδ0 h2 R 0 + b • bR σ δ hδ hδ0 h2 R 1 := by
    intro a b
    simp [mkE, bR, Algebra.TensorProduct.basis_apply, bE, TensorProduct.smul_tmul']
  have hP : ∀ a b : R, cP σ δ hδ hδ0 h2 R (mkE δ R a b) = a := by
    intro a b
    unfold cP
    rw [key]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hQ : ∀ a b : R, cQ σ δ hδ hδ0 h2 R (mkE δ R a b) = b := by
    intro a b
    unfold cQ
    rw [key]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact ⟨by rw [← hP a b, h, hP], by rw [← hQ a b, h, hQ]⟩

