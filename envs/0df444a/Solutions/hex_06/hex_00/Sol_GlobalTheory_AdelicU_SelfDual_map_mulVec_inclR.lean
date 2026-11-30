-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.map_mulVec_inclR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:59:44.655214+00:00
-- url     : https://prove2.me/submissions/b4b014a2-e331-4a1b-aac4-f7f4305ccaac

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J} {L L' : Submodule (𝓞 E) (Fin n → E)}
omit [NumberField F] [NumberField E]
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] {k : ℕ} (Φ : Matrix (Fin k) (Fin n) E) (y : Fin n → E)
    (j : Fin k) : (Φ.map (inclR (F := F) R) *ᵥ fun i => inclR R (y i)) j = inclR R ((Φ *ᵥ y) j) :=
  (RingHom.map_mulVec (inclR (F := F) R) Φ y j).symm
end GlobalTheory.AdelicU.SelfDual
