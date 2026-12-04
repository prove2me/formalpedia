-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.jEE_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:34:40.607748+00:00
-- url     : https://prove2.me/submissions/54ca705f-3301-4a80-9021-34ac5eda4ee9

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Theorems.hex_82.hex_36.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_RowsId_c_real
import Theorems.hex_6b.hex_23.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_jEE_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
variable {X b} {c : ℂ →+* ℂ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (X b)
namespace Formalism.IndefR.Cx.PrincipalLevelLattice
theorem _root_.solution (h2 : X.H2 cr b) (I : RowsId X b c E) (hn : 0 < X.nP b) (σ : K →+* ℂ) (hc : ∀ a, Bs.v0.embedding a = c (σ a))
    (x : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) :
    Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K _) (X.XE cr b) Bs.v0 x = ‖jEE X cr b h2 I hn σ hc x‖ := by
  have h : Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (X.XE cr b) Bs.v0 x x =
      ⟪jEE X cr b h2 I hn σ hc x, jEE X cr b h2 I hn σ hc x⟫_ℂ := by
    rw [jEE_inner X cr b h2 I hn σ hc x x, I.c_real (inner_conj_symm _ _)]
  rw [← Real.sqrt_sq (norm_nonneg (jEE X cr b h2 I hn σ hc x)), ← inner_self_eq_norm_sq (𝕜 := ℂ), ← h]
  unfold Formalism.HermitianLatticesTheory.normAt Formalism.HermitianLatticesTheory.cnorm Formalism.HermitianLatticesTheory.majAt
  congr 1
  have hz : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  simp_rw [hz]
  rw [← Complex.ofReal_sum]
  exact (Complex.ofReal_re _).symm
end Formalism.IndefR.Cx.PrincipalLevelLattice
