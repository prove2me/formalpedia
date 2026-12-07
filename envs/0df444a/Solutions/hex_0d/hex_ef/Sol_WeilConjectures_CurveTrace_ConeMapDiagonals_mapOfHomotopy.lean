-- Prove2me | solution 1 for WeilConjectures.CurveTrace.ConeMapDiagonals.mapOfHomotopy
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:01.84694+00:00
-- url     : https://prove2.me/submissions/633a6c3e-10d2-4e10-ab4f-bb8524857600

import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Definitions.hex_86.hex_0e.Def_WeilConjectures_CurveTrace_PerfectConeMapDiagonals

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.ConeMapDiagonals.mapOfHomotopy`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex HomComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Abelian C]

namespace ConeMapDiagonals
variable {K₁ L₁ K₂ L₂ K₃ L₃ : CochainComplex C ℤ}
  {f : K₁ ⟶ L₁} {g : K₂ ⟶ L₂} {h : K₃ ⟶ L₃}

/-- The map of mapping cones induced by a homotopy has the expected diagonal components -/
theorem _root_.solution {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂}
    (H : Homotopy (f ≫ b) (a ≫ g)) :
    ConeMapDiagonals f g (mappingCone.mapOfHomotopy H) a b where
  fst q := by
    apply (mappingCone.ext_from_iff f (q + 1) q rfl _ _).2
    constructor
    · rw [← Category.assoc, mappingCone.mapOfHomotopy, mappingCone.inl_v_desc_f]
      simp only [Cochain.add_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
        Cochain.comp_zero_cochain_v, Preadditive.add_comp, Category.assoc,
        mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, Category.comp_id, comp_zero,
        add_zero, mappingCone.inl_v_fst_v_assoc]
    · have he := congrArg (fun z => z.f q) (mappingCone.triangleMapOfHomotopy_comm₂ H)
      simp only [comp_f] at he
      rw [← Category.assoc, he, Category.assoc, mappingCone.inr_f_fst_v]
      simp
  inr := mappingCone.triangleMapOfHomotopy_comm₂ H

end ConeMapDiagonals
end WeilConjectures.CurveTrace
end

end
