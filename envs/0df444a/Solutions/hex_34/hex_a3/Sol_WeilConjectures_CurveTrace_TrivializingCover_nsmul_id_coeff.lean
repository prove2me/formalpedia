-- Prove2me | solution 1 for WeilConjectures.CurveTrace.TrivializingCover.nsmul_id_coeff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:24:49.692507+00:00
-- url     : https://prove2.me/submissions/73881f61-59a8-4b5d-9f54-79726c4d8073

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_1a.hex_47.Def_WeilConjectures_CurveTrace_LccCover
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.TrivializingCover.nsmul_id_coeff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale.LocConstU
open WeilConjectures.Etale

variable {U : Scheme.{0}}

variable {L : SmallEtaleAbelianSheaf U}

/-- The coefficient group of a trivializing cover is killed by n -/
theorem _root_.solution (t : TrivializingCover L) {n : ℕ} (hn : n • 𝟙 L = 0) :
    n • 𝟙 t.M = 0 := by
  have hconst := t.nsmul_id_const hn
  have hsheaf : (constantSheaf (smallEtaleSiteTopology t.U') Ab.{1}).map (n • 𝟙 t.M) =
      n • 𝟙 (const t.U' t.M) := by
    rw [Functor.map_nsmul, (constantSheaf (smallEtaleSiteTopology t.U') Ab.{1}).map_id]
  ext m
  change n • m = 0
  have : ConnectedSpace t.U' := t.connected
  let p : t.U' := Classical.choice inferInstance
  have hfun (f : LocallyConstant t.U' t.M) :
      LocallyConstant.map (n • 𝟙 t.M) f = 0 := by
    obtain ⟨x, rfl⟩ := (H0Equiv t.U' t.M).surjective f
    rw [← H0Equiv_naturality, hsheaf, hconst]
    simp [Sheaf.H.map_apply]
  have hcoe := congr_fun
    (LocallyConstant.map_apply (n • 𝟙 t.M) (LocallyConstant.const t.U' m)) p
  rw [hfun (LocallyConstant.const t.U' m), LocallyConstant.coe_const, Function.comp_apply,
    Function.const_apply] at hcoe
  have hzero : ((0 : LocallyConstant t.U' t.M) : t.U' → t.M) p = 0 := by
    simp
  rw [hzero] at hcoe
  simpa using hcoe.symm

end WeilConjectures.CurveTrace
end

end
