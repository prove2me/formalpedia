-- Prove2me | Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
-- name    : WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:31.183778+00:00
-- url     : https://prove2.me/theorems/cc67d781-cb94-5bd4-ad0a-fed83d73349d
-- title:
--   Fibre modules of a constant sheaf at a finite point
-- statement:
--   For $g:Z\to\operatorname{Spec}K$ finite, $K$ algebraically closed, and $F\cong\underline M$ killed by $n$: `finitePointConstantFibreLinearEquiv`: the $\mathbb Z/n$-module of the stalk at a $K$-point is $M$; it is finite, resp. projective, when $M$ is; constant sheaves of $\mathbb Z/n$-modules are killed by $n$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dd.hex_df.Def_WeilConjectures_CurveTrace_ActionModulesStalks
import Definitions.hex_97.hex_bc.Def_WeilConjectures_CurveTrace_PerfectConstantFibres
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibre modules of a constant sheaf at a finite point -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (F : SmallEtaleAbelianSheaf Z)
  (n : ℕ) (hF : n • 𝟙 F = 0) (M : ModuleCat.{1} (ZMod n))
  (i : F ≅ const Z (AddCommGrpCat.of M))

/-- The stalk module of a constant sheaf at a point identified with its coefficients. -/
def finitePointConstantFibreLinearEquiv (t : FibPt g (𝟙 (Spec (.of K)))) :
    finitePointFibreModule K g F n hF t ≃ₗ[ZMod n] M := by
  let e : finitePointFibreModule K g F n hF t ≃+ M :=
    (((sf (Scheme.pointSmallEtale t.val)).mapIso i) ≪≫
      ConstantFibres.sheafIso (Scheme.pointSmallEtale t.val) (AddCommGrpCat.of M)).addCommGroupIsoToAddEquiv
  exact { toAddEquiv := e, map_smul' := ZMod.map_smul e.toAddMonoidHom }

include i in
theorem finitePointConstantFibre_moduleFinite [Module.Finite (ZMod n) M]
    (t : FibPt g (𝟙 (Spec (.of K)))) : Module.Finite (ZMod n) (finitePointFibreModule K g F n hF t) :=
  Module.Finite.equiv (finitePointConstantFibreLinearEquiv g F n hF M i t).symm

include i in
theorem finitePointConstantFibre_moduleProjective [Module.Projective (ZMod n) M]
    (t : FibPt g (𝟙 (Spec (.of K)))) : Module.Projective (ZMod n) (finitePointFibreModule K g F n hF t) :=
  Module.Projective.of_equiv' (finitePointConstantFibreLinearEquiv g F n hF M i t).symm

theorem constantModuleKilled (X : Scheme.{0}) : n • 𝟙 (const X (AddCommGrpCat.of M)) = 0 := by
  have hM : n • 𝟙 (AddCommGrpCat.of M) = 0 := by
    ext x
    change n • x = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
  exact TorsionActions.mapKilled (constantSheaf (smallEtaleSiteTopology X) Ab.{1}) n
    (AddCommGrpCat.of M) hM
end WeilConjectures.CurveTrace


