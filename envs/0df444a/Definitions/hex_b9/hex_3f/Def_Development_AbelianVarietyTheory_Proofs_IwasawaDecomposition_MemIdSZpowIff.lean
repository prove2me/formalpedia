-- Prove2me | Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:39:53.641554+00:00
-- url     : https://prove2.me/theorems/b93f288f-d375-5687-b891-b44c87d54ad4
-- title:
--   Mem Id SZpow Iff
-- statement:
--   Definitions and structural lemmas for Mem Id SZpow Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.InertNbr
section Ring
variable {R : Type} [CommRing R] {n : ℕ}
end Ring
section Lat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
def resI (F : Type) [Field F] [NumberField F] [Algebra F E] (J : Ideal (𝓞 E)) (hJ : J ≠ ⊥) :
    Formalism.L2.Herm.intAf F E →+* 𝓞 E ⧸ J :=
  ((RingEquiv.ofBijective (cmpS F J) (Formalism.L2.DIV.cmpS_bij (F := F) J hJ)).symm : _ →+* 𝓞 E ⧸ J).comp
    (Ideal.Quotient.mk (idS F J))
omit [StarRing E] in
theorem resI_oToS (J : Ideal (𝓞 E)) (hJ : J ≠ ⊥) (a : 𝓞 E) : resI F J hJ (oToS F E a) = Ideal.Quotient.mk J a := by
  unfold resI
  rw [RingHom.comp_apply]
  show (RingEquiv.ofBijective (cmpS F J) _).symm _ = _
  rw [RingEquiv.symm_apply_eq]
  rfl
def coordMod (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (J : Fin n → Ideal (𝓞 E)) (hJ : ∀ i, J i ≠ ⊥) :
    Formalism.UG.CS.globLat x (stdLat E n) →ₗ[𝓞 E] ∀ i, 𝓞 E ⧸ J i where
  toFun v i := resI F (J i) (hJ i) ⟨pullV x v.1 i, (mem_globLat x v.1).1 v.2 i⟩
  map_add' v w := by
    funext i
    rw [Pi.add_apply, ← map_add]
    congr 1
    exact Subtype.ext (pullV_add x v.1 w.1 i)
  map_smul' a v := by
    funext i
    show _ = Ideal.Quotient.mk (J i) a * _
    rw [← resI_oToS (F := F) (J i) (hJ i), ← map_mul]
    congr 1
    exact Subtype.ext (pullV_osmul x a v.1 i)
variable {Q : Pl E} {ε : E ⊗[F] Formalism.L2.Herm.Af F}
end Lat
section Lists
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def posPart (d : List ℤ) : List ℕ := (d.map Int.toNat).filter fun a => 0 < a
end Lists
end GlobalTheory.InertNbr


