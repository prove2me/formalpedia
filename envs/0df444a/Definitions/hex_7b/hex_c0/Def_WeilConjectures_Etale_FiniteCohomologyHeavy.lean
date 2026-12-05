-- Prove2me | Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
-- name    : WeilConjectures_Etale_FiniteCohomologyHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:57:16.293916+00:00
-- url     : https://prove2.me/theorems/7bc07406-3d03-5929-bb6f-25cc50b2fadb
-- title:
--   Étale cohomology of a finite pushforward
-- statement:
--   For a finite morphism $f:Y\to X$ (universe $u$), an abelian sheaf $G$ on $Y_{ét}$ and $n\ge 0$, the map $H^n(X_{ét},f_*G)\to H^n(Y_{ét},G)$ is bijective (`HFinite_bijective`), and `HFiniteEquiv` is the resulting additive isomorphism. This is the heavy companion of the bundle defining the map.
-- source:
--   Finite pushforward is exact on étale sheaves (Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_32.Def_WeilConjectures_Etale_FinitePushforwardExactHeavy
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale cohomology of a finite pushforward -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]

lemma HFinite_bijective (G : SmallEtaleAbelianSheaf Y) (n : ℕ) :
    Function.Bijective (HFinite f G n) := by
  rw [HFinite, AddMonoidHom.coe_comp]
  refine Function.Bijective.comp ?_ (extAdj_bijective _ _ _ n)
  refine ⟨fun a b h ↦ ?_, fun b ↦ ⟨(Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift ℤ))).hom).comp b
    (zero_add n), ?_⟩⟩
  · have := congrArg (fun e ↦ (Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift ℤ))).hom).comp e
      (zero_add n)) h
    simpa [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀] using this
  · simp [AddMonoidHom.mk', ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- The isomorphism `H^n(X, f_* G) ≃ H^n(Y, G)` for a finite morphism `f`. -/
def HFiniteEquiv (G : SmallEtaleAbelianSheaf Y) (n : ℕ) :
    SmallEtaleCohomology X ((smallEtalePushforward f).obj G) n ≃+ SmallEtaleCohomology Y G n :=
  AddEquiv.ofBijective (HFinite f G n) (HFinite_bijective f G n)

end WeilConjectures.Etale


