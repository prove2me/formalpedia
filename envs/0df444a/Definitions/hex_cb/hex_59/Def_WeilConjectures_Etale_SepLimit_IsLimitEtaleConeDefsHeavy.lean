-- Prove2me | Definitions.hex_cb.hex_59.Def_WeilConjectures_Etale_SepLimit_IsLimitEtaleConeDefsHeavy
-- name    : WeilConjectures_Etale_SepLimit_IsLimitEtaleConeDefsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:51.521946+00:00
-- url     : https://prove2.me/theorems/cb59b850-8402-5b1a-a0e6-af4f389da3ef
-- title:
--   $C\otimes_FK_s$ is the colimit of the $C\otimes_FL$
-- statement:
--   For an algebraic extension $K_s/F$ and an $F$-algebra $C$, `isColimitRingCocone F Ks C` shows that `ringCocone F Ks C` is a colimit cocone: $C\otimes_FK_s=\varinjlim_LC\otimes_FL$ over the finite subextensions $L$.
--
--   **Formalization Note.** This file is split from `WeilConjectures_Etale_SepLimit_IsLimitEtaleConeDefs`; its construction uses the separately published statements `WeilConjectures.Etale.SepLimit.exists_tensor_finSub` and `WeilConjectures.Etale.injective_tensor_map_of_field` (imported as statements).
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 12.9 (tag 00DD), p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_c9.hex_1e.Thm_WeilConjectures_Etale_SepLimit_exists_tensor_finSub
import Theorems.hex_28.hex_17.Thm_WeilConjectures_Etale_injective_tensor_map_of_field

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $C\otimes_FK_s$ is the colimit of the $C\otimes_FL$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IntermediateField

namespace WeilConjectures.Etale.SepLimit

variable (F Ks : Type) [Field F] [Field Ks] [Algebra F Ks]

variable (C : Type) [CommRing C] [Algebra F C]

/-- `C ⊗[F] Ks` is the colimit of the `C ⊗[F] L` over finite subextensions `L`. -/
def isColimitRingCocone [Algebra.IsAlgebraic F Ks] : IsColimit (ringCocone F Ks C) := by
  have : ReflectsFilteredColimits (forget CommRingCat.{0}) :=
    ⟨fun _ ↦ reflectsColimitsOfShape_of_reflectsIsomorphisms⟩
  refine isColimitOfReflects (forget _)
    (Types.FilteredColimit.isColimitOf' (F := ringDiag F Ks C ⋙ forget _)
      ((forget _).mapCocone (ringCocone F Ks C)) ?_ ?_)
  · intro x
    obtain ⟨L, y, hy⟩ := exists_tensor_finSub F Ks C x
    exact ⟨L, y, hy.symm⟩
  · intro L x y h
    refine ⟨L, 𝟙 L, ?_⟩
    have h' := injective_tensor_map_of_field F C L.1 Ks h
    rw [CategoryTheory.Functor.map_id]
    exact congrArg _ h'

end WeilConjectures.Etale.SepLimit


