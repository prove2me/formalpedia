-- Prove2me | Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace
-- name    : WeilConjectures_PoincareDuality_RelDualityTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T12:12:11.840344+00:00
-- url     : https://prove2.me/theorems/f11cb552-0b91-5a7f-82b3-6d056219a304
-- title:
--   Compactly supported maps and degree-zero duality
-- statement:
--   Here, for étale $j:V\to U$, `shriekGen ℓ j ν` $=j_!\Lambda_\nu$ is the generator sheaf with $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, and `shriekGenMap` the map $j'_!\Lambda_\nu\to j_!\Lambda_\nu$ induced by $h:V'\to V$. `hcMap p r`: the map $H^r(X,j_!F)\to H^r(X,j_!G)$ induced by $p$; `DegZeroDuality`: duality in degree $s=0$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_6f.Def_WeilConjectures_Etale_ChartDatum_RecOn
import Definitions.hex_a3.hex_44.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponentTransition
import Definitions.hex_f0.hex_ba.Def_WeilConjectures_PoincareDuality_TraceFKOpenTraceAugmentation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported maps and degree-zero duality -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
  {Xb : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) [IsProper g]
  {Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

section Generators

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

/-- The generator sheaf `j_! Λ_ν` on `U`. -/
abbrev shriekGen {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) : SmallEtaleAbelianSheaf U :=
  (shriekSh j).obj ((restr j).obj (const U (Lam.{0} ℓ ν)))

/-- The map induced by `p` on compactly supported cohomology. -/
abbrev hcMap {F G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : F ⟶ G) (r : ℕ) :
    SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r →+
      SmallEtaleCohomology Xb ((shriek (jCompl i)).obj G) r :=
  (Ext.mk₀ ((shriek (jCompl i)).map p)).postcomp _ (add_zero r)

/-- The duality map is bijective in degree `s = 0`. -/
def DegZeroDuality (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) : Prop :=
  Function.Bijective
    (fun y : Ext F (qSh ℓ (openCompl i).toScheme) 0 ↦
      Tr.comp ((cupHc ℓ i F (2 * d) 0 (2 * d) (add_zero _)).flip y))

end Generators

end WeilConjectures.PoincareDuality


