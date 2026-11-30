-- Prove2me | solution 1 for GlobalTheory.Doubling.ioH_diagH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:35.833793+00:00
-- url     : https://prove2.me/submissions/d46976e4-74d9-4ca1-839d-db27544da7ac

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_AdelicU_matHom_injective
import Theorems.hex_b6.hex_b0.Thm_GlobalTheory_Doubling_bc_blkGL
import Theorems.hex_4c.hex_87.Thm_GlobalTheory_Doubling_coe_ioU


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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {m n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E)
variable {R σ Q} (h : Q = dblGram finSumFinEquiv J)
variable {R' : Type} [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
namespace GlobalTheory.Doubling
theorem _root_.solution (γ γ' : UJ (σ : E →+* E) J) :
    ioH R σ h (diagH σ J R γ, diagH σ J R γ') = diagH σ Q R (ioU (σ : E →+* E) finSumFinEquiv h (γ, γ')) := by
  apply matHom_injective
  have key : ∀ {k : ℕ} {K : Matrix (Fin k) (Fin k) E} (x : UJ (σ : E →+* E) K),
      matHom R σ K (diagH σ K R x) = bc (inclR (F := F) R) x.1 := fun _ => rfl
  rw [matHom_ioH, key, key, key, coe_ioU, bc_blkGL]
end GlobalTheory.Doubling
