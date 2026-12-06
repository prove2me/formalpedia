-- Prove2me | Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:32:13.244371+00:00
-- url     : https://prove2.me/theorems/5cb39f3f-d05e-5f90-8334-bfc557d01c28
-- title:
--   Is Line Reps
-- statement:
--   Definitions and structural lemmas for Is Line Reps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLineReps.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open IsDedekindDomain
open GlobalTheory.Doubling (absE absEv absEw)
namespace GlobalTheory.EisMidHt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (F) in

def adVec (z : Fin n → E) : Fin n → AF F ⊗[F] E := fun i => inclR (F := F) (AF F) (z i)
def firstColumn {r : ℕ} (X : Matrix (Fin n) (Fin (r + 1)) E) : Fin n → E := fun i => X i 0
variable (F) in

def normFin (L : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) (u : Fin n → Fv F v ⊗[F] E) : ℝ≥0 :=
  sInf {c | ∃ l : (Fv F v ⊗[F] E)ˣ, ((l⁻¹ : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) • u ∈ latLoc F L v ∧ c = absEv F E v l}
def normInf (a : GL (Fin n) (AF F ⊗[F] E)) (w : InfinitePlace F) (u : Fin n → w.Completion ⊗[F] E) : ℝ :=
  let b : GL (Fin n) (w.Completion ⊗[F] E) := (Formalism.UG.bc (compInf F E w) a)⁻¹
  Norm.norm (Finset.univ.sum fun i => Algebra.norm w.Completion ((b.1 *ᵥ u) i)) ^ w.mult
def ht (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)) (u : Fin n → AF F ⊗[F] E) : ℝ :=
  (∏ᶠ v, (normFin F L v (fun i => compFin F E v (u i)) : ℝ)) * ∏ w, normInf a w (fun i => compInf F E w (u i))
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
def IsLineReps (x y : Fin n → E) (Y : Set (Fin n → E)) : Prop :=
  (∀ z ∈ Y, z ≠ 0 ∧ hE σ J z z = 0 ∧ hE σ J x z = 0 ∧ hE σ J y z = 0) ∧
  (∀ z ∈ Y, ∀ z' ∈ Y, ∀ c : E, z = c • z' → z = z') ∧
  ∀ z : Fin n → E, z ≠ 0 → hE σ J z z = 0 → hE σ J x z = 0 → hE σ J y z = 0 → ∃ z' ∈ Y, ∃ c : E, z = c • z'
end GlobalTheory.EisMidHt
end


