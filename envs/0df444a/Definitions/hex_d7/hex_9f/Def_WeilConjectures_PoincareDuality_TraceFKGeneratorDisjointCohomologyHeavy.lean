-- Prove2me | Definitions.hex_d7.hex_9f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDisjointCohomologyHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorDisjointCohomologyHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:30:22.493741+00:00
-- url     : https://prove2.me/theorems/d79fb108-30ab-517e-9bb9-fb5d4b3482f4
-- title:
--   Compactly supported cohomology of a disjoint cover
-- statement:
--   Here `compactH j r` $=H^r(P,j_!-)$ is compactly supported cohomology on $U$, and the generator sheaves are $a_!A$ for $a:V\to U$ étale. $H^r_c$ of the generator sheaf of $V$ is the coproduct over a disjoint cover.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_44.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDisjoint
import Definitions.hex_23.hex_a8.Def_WeilConjectures_PoincareDuality_TraceFKCompactCoproductHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology of a disjoint cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- `H^r_c` of the generator sheaf of `V` is the coproduct over a disjoint cover. -/
def isColimit_compactH_genDisjoint {U P : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] [CompactSpace P] [QuasiSeparatedSpace P] (r : ℕ)
    {V : U.Etale} {I : Type} {W : I → U.Etale} (a : ∀ i, W i ⟶ V)
    (hcov : ⋃ i, Set.range (a i).left = Set.univ)
    (hmono : ∀ i, Mono (a i))
    (hdisj : ∀ i j, i ≠ j → ∀ (T : U.Etale) (p : T ⟶ W i) (q : T ⟶ W j),
      p ≫ a i = q ≫ a j → IsEmpty T.left)
    (N : ℕ) (v : ∀ i, genSheaf (W i) N ⟶ genSheaf V N)
    (hv : ∀ i, (v i).hom.app (op (W i)) (eSec (W i) N) =
      (genSheaf V N).obj.map (a i).op (eSec V N)) :
    IsColimit (Cofan.mk ((compactH j r).obj (genSheaf V N))
      (fun i ↦ (compactH j r).map (v i))) := by
  let G := fun i ↦ genSheaf (W i) N
  let H := compactH j r
  let h := isColimit_genDisjointCofan a hcov hmono hdisj N v hv
  letI : HasCoproduct G := HasColimit.mk ⟨_, h⟩
  haveI : PreservesColimit (Discrete.functor G) H :=
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct G)
      ((isColimitMapCoconeCofanMkEquiv H G (Sigma.ι G)).symm (compactHCoproduct j r G))
  exact isColimitCofanMkObjOfIsColimit H G v h

end WeilConjectures.PoincareDuality.TraceFK


