-- Prove2me | Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StrongApproximation
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StrongApproximation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:51:56.633102+00:00
-- url     : https://prove2.me/theorems/c59a9291-f0c9-4875-999f-b69f060be688
-- title:
--   Strong Approximation
-- statement:
--   Definitions and structural lemmas for Strong Approximation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StrongApproximation.lean

import Mathlib
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermHyperbolic
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAnisotropicOrthogonalBasisHermitian
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimesStatement
import Definitions.hex_13.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidAdjustIntegralAwayStatement
import Definitions.hex_e9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitaryStatement
import Definitions.hex_0a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryEqQuasiReflectionMulTransvectionsStatement
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidNormalDetOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UTrans GlobalTheory.AdLat
open scoped TensorProduct
namespace GlobalTheory.UTrans.StrongApprox
section Abstract
variable {R : Type} [CommRing R] {n : ℕ}
def stab (H : AddSubgroup (Fin n → R)) : Subring (Matrix (Fin n) (Fin n) R) where
  carrier := {A | ∀ z ∈ H, A *ᵥ z ∈ H}
  mul_mem' := fun {A B} hA hB z hz => by
    rw [← Matrix.mulVec_mulVec]; exact hA _ (hB z hz)
  one_mem' := fun z hz => by rw [Matrix.one_mulVec]; exact hz
  add_mem' := fun {A B} hA hB z hz => by
    rw [Matrix.add_mulVec]; exact add_mem (hA z hz) (hB z hz)
  zero_mem' := fun z _ => by rw [Matrix.zero_mulVec]; exact zero_mem _
  neg_mem' := fun {A} hA z hz => by rw [Matrix.neg_mulVec]; exact neg_mem (hA z hz)
def scal (H : AddSubgroup (Fin n → R)) : Subring R :=
  (stab H).comap (algebraMap R (Matrix (Fin n) (Fin n) R))
end Abstract
section Adelic
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
noncomputable def emb : E →+* RA F E :=
  (Algebra.TensorProduct.includeRight : E →ₐ[F] RA F E).toRingHom
end Adelic
end GlobalTheory.UTrans.StrongApprox


