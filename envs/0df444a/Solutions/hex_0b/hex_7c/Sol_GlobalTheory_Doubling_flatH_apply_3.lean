-- Prove2me | solution 3 for GlobalTheory.Doubling.flatH_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:59.18056+00:00
-- url     : https://prove2.me/submissions/64b8235c-c2e1-42e7-9eb1-78858d642f1e

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (ν : (R ⊗[F] E)ˣ →* ℝ≥0)
  (K : Subgroup (HA R σ Q))
variable {Q}
variable {σ ν K}
theorem solution (Φ : HA R σ Q → ℂ) (s₀ s : ℂ) (g : HA R σ Q) :
    flatH σ Q ν K Φ s₀ s g = Φ g * npow (hgtH σ Q ν K g) (s - s₀) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold flatH; try unfold npow; first | rfl | simp_all | ring | omega | grind | aesop)
