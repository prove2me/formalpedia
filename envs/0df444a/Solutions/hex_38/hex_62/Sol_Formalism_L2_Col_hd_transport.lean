-- Prove2me | solution 1 for Formalism.L2.Col.hd_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:07:17.72556+00:00
-- url     : https://prove2.me/submissions/f7d975ac-8971-4e05-b610-9481a04af41f

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
namespace Formalism.L2.Col
theorem _root_.solution (e : M ≃ₗ[R] M') (A B : Submodule R M) (A' B' : Submodule R M') (hA : ∀ x, e x ∈ A' ↔ x ∈ A)
    (hB : ∀ x, e x ∈ B' ↔ x ∈ B) :
    Nonempty ((A ⧸ B.comap A.subtype) ≃ₗ[R] (A' ⧸ B'.comap A'.subtype)) := by
  let f : A ≃ₗ[R] A' :=
    { toFun := fun x => ⟨e x.1, (hA x.1).2 x.2⟩
      invFun := fun y => ⟨e.symm y.1, (hA _).1 (by rw [e.apply_symm_apply]; exact y.2)⟩
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul e r x.1)
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  refine ⟨Submodule.Quotient.equiv _ _ f ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hB x.1).2 hx
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    show e.symm y.1 ∈ B
    refine (hB _).1 ?_
    rw [e.apply_symm_apply]
    exact hy
end Formalism.L2.Col
