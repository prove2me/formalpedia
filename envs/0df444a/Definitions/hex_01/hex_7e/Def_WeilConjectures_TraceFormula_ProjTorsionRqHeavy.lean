-- Prove2me | Definitions.hex_01.hex_7e.Def_WeilConjectures_TraceFormula_ProjTorsionRqHeavy
-- name    : WeilConjectures_TraceFormula_ProjTorsionRqHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:53.567481+00:00
-- url     : https://prove2.me/theorems/017e84b4-cd6f-584b-a6e1-bbc087b8a4a5
-- title:
--   Ext classes into torsion sheaves are torsion
-- statement:
--   On a quasi-compact, quasi-separated $Y$, for a torsion sheaf $F$ and $V$ quasi-compact quasi-separated étale over $Y$, every class in $\mathrm{Ext}^q(\mathbb Z_V,F)$ is killed by some $n\ge1$ (`exists_nsmul_ext_eq_zero`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
import Definitions.hex_93.hex_eb.Def_WeilConjectures_TraceFormula_ProjTorsionRq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext classes into torsion sheaves are torsion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

theorem exists_nsmul_ext_eq_zero {Y : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    (V : Y.Etale) [CompactSpace V.left]
    [QuasiSeparatedSpace V.left] {F : SmallEtaleAbelianSheaf Y} (hF : HenselPair.IsTorsionSheaf F)
    {q : ℕ} (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) V) F q) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨hc⟩ := isColimit_torsCocone hF
  obtain ⟨k, x', rfl⟩ := (CohColim.extCommutes_etaleL V q hc).surj x
  refine ⟨k.down.factorial, Nat.factorial_pos _, ?_⟩
  refine (map_nsmul (CohColim.push ((torsCocone F).ι.app k)) _ x').symm.trans ?_
  rw [nsmul_ext_eq_push]
  have h0 : k.down.factorial • 𝟙 ((torsDiag F).obj k) = 0 := nsmul_id_tors F _
  rw [h0, push_zero, map_zero]

variable {X Y : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y] (f : Y ⟶ X) [QuasiCompact f]
  [QuasiSeparated f]

end WeilConjectures.TraceFormula.Proj


