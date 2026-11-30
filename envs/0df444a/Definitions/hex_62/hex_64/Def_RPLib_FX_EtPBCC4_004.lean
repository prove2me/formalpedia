-- Prove2me | Definitions.hex_62.hex_64.Def_RPLib_FX_EtPBCC4_004
-- name    : RPLib_FX_EtPBCC4_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-28T10:46:01.491536+00:00
-- url     : https://prove2.me/theorems/626459c0-c8af-5bde-8a4d-9a2a091daa52
-- title:
--   Projection formula for étale cohomology with compact supports, library file 004
-- statement:
--   File 004 of the library for the projection formula in étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C4_ProjBC`: S4-EtPBC-C4, part 8: the derived projection morphism commutes with base change
--
--   **Formalization note.** One file of a library formalizing the projection formula for étale cohomology with compact supports: for $f\colon X \to S$ compactified in an iterated relative projective line $(\mathbb{P}^1)^{n+1}_S$ over a noetherian base $S$ of finite type over an algebraically closed field $K$, $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $L$ an étale sheaf of $\Lambda$-modules on $S$ with free stalks of finite rank at the closed points, the projection morphism $R^q f_! F \otimes L \to R^q f_!(F \otimes f^* L)$ is an isomorphism, natural in $F$. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`, `RPLib_FX_EtPBCC3_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres), 5.2.9 (formule de projection), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_54.hex_f4.Def_RPLib_FX_EtPBCC4_003

/-!
# Projection formula for étale cohomology with compact supports, library file 004

Declarations of the formalization of the projection formula R^q f_! F ⊗ L ≅ R^q f_!(F ⊗ f^*L) for
étale sheaves of Λ-modules (L with free stalks at the closed points, f compactified in an iterated
relative projective line over a base of finite type over an algebraically closed field), re-hosted
declaration by declaration from the library modules below, on top of the proper base change
libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB, RPLib_FX_EtPBCC1, RPLib_FX_EtPBCC2 and RPLib_FX_EtPBCC3. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C4_ProjBC`: S4-EtPBC-C4, part 8: the derived projection morphism commutes with base change
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C4_ProjBC =====
section

/-!
# S4-EtPBC-C4, part 8: the derived projection morphism commutes with base change

For a commutative square `h' ≫ ιY = ιX ≫ h` and `L` on `Y` (with the four tensor functors exact),
`projGen_bcMorSq`: `ιY^*(projGen h L)` followed by `bcMorSq` equals `pullTensMap`, `bcMorSq ▷ ιY^*L`
and `projGen h' (ιY^*L)`, up to `R^q h'_*` of `projTc` (`pullTensMap ιX ≫ (◁ sqQ⁻¹)`).
Generic `preservesHomology_comp'` supplies the composite exactness instances.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

variable (Λ : Type u) [CommRing Λ]
variable {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
  (w : h' ≫ ιY = ιX ≫ h)

variable (L : EtSh Λ Y) [(tensorRight L).PreservesHomology]
  [(tensorRight ((pull h Λ).obj L)).PreservesHomology]
  [(tensorRight ((pull h Λ).obj L)).PreservesMonomorphisms]
  [(tensorRight ((pull ιY Λ).obj L)).PreservesHomology]
  [(tensorRight ((pull h' Λ).obj ((pull ιY Λ).obj L))).PreservesHomology]
  [(tensorRight ((pull h' Λ).obj ((pull ιY Λ).obj L))).PreservesMonomorphisms]

/-- **The projection morphism commutes with base change.** -/
theorem projGen_bcMorSq (q : ℕ) (W : EtSh Λ X) :
    pullTensMap Λ ιY (((push h Λ).rightDerived q).obj W) L ≫
        (bcMorSq Λ ιX ιY h h' w q W ▷ (pull ιY Λ).obj L) ≫
          projGen Λ h' ((pull ιY Λ).obj L) q ((pull ιX Λ).obj W) =
      (pull ιY Λ).map (projGen Λ h L q W) ≫ bcMorSq Λ ιX ιY h h' w q (W ⊗ (pull h Λ).obj L) ≫
        ((push h' Λ).rightDerived q).map ((projTc Λ ιX ιY h h' w L).app W) := by
  have := preservesHomology_comp' (pull ιX Λ) (tensorRight ((pull h' Λ).obj ((pull ιY Λ).obj L)))
  have := preservesHomology_comp' (pull ιY Λ) (tensorRight ((pull ιY Λ).obj L))
  have := preservesHomology_comp' (tensorRight ((pull h Λ).obj L)) (pull ιX Λ)
  have := preservesHomology_comp' (tensorRight L) (pull ιY Λ)
  have hs := sqHom_paste_of (push h Λ) (push h' Λ) (push h' Λ) (pull ιX Λ) (pull ιY Λ)
    (bcCell Λ ιX ιY h h' w) (tensorRight ((pull h' Λ).obj ((pull ιY Λ).obj L)))
    (tensorRight ((pull ιY Λ).obj L)) (projCell Λ h' ((pull ιY Λ).obj L))
    (pasteβ (push h Λ) (push h Λ) (push h' Λ) (tensorRight ((pull h Λ).obj L)) (tensorRight L)
      (projCell Λ h L) (pull ιX Λ) (pull ιY Λ) (bcCell Λ ιX ιY h h' w))
    (projTc Λ ιX ιY h h' w L) (pullTensR Λ ιY L) (fun A => by
      -- kernel: never compare `bcCell.app` at the two object forms; go through naturality at `𝟙`
      have hn := (bcCell Λ ιX ιY h h' w).naturality (X := (tensorRight ((pull h Λ).obj L)).obj A)
        (Y := A ⊗ (pull h Λ).obj L) (𝟙 _)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id] at hn
      rw [pasteβ_app, ← hn, Category.assoc]
      exact projCell_bcCell Λ ιX ιY h h' w L A)
  have key := bcMorGen_paste_tr _ _ _ _ _ _ _ _ _ _ _ _ hs q W
  rw [bcMorGen_paste] at key
  exact key

end RamanujanPetersson.EtPBC.C4

end

end


