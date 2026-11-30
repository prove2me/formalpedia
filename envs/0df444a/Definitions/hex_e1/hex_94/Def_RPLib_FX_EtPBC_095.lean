-- Prove2me | Definitions.hex_e1.hex_94.Def_RPLib_FX_EtPBC_095
-- name    : RPLib_FX_EtPBC_095
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-25T21:49:56.912906+00:00
-- url     : https://prove2.me/theorems/e19413f3-f437-5527-91bb-61cb30894c7b
-- title:
--   Proper base change for the projective line, library file 095
-- statement:
--   File 095 of the proper base change library for the projective line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_A_O2L8b`: S4-EtPBC-A, O2 L8b: `TrG` is onto and natural; `BCSurj 2` for `FGT` sheaves; killing degree-1 classes
--
--   **Formalization note.** One file of a library formalizing proper base change for the projective line: for a noetherian scheme $S$ locally of finite type over an algebraically closed field $K$, the projection $\pi : \mathbf P^1_S \to S$ and a $K$-point $s$ of $S$, the stalk of $R^q \pi_* F$ at $s$ is the étale cohomology $H^q(\mathbf P^1_s, F|_{\mathbf P^1_s})$ of the fibre, for sheaves of $\Lambda$-modules with $\ell^m \Lambda = 0$ and $\ell$ invertible in $K$. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XII (M. Artin, théorème de changement de base pour un morphisme propre), Lecture Notes in Math. 305, Springer (1973); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI, §2 (the proper base change theorem) and §1 (cohomology of curves); P. Deligne, Cohomologie étale (SGA 4½), « Arcata », Chapter IV

import Mathlib
import Definitions.hex_3c.hex_a0.Def_RPLib_FX_EtPBC_077
import Definitions.hex_ad.hex_2a.Def_RPLib_FX_EtPBC_078

/-!
# Proper base change for the projective line, library file 095

Declarations of the formalization of proper base change for the étale cohomology of the projective
line over a base (geometric stalks of the higher direct images of P¹_S → S are the étale cohomology of
the geometric fibres), re-hosted declaration by declaration from the library modules below. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_A_O2L8b`: S4-EtPBC-A, O2 L8b: `TrG` is onto and natural; `BCSurj 2` for `FGT` sheaves; killing degree-1 classes
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_A_O2L8b =====
section

/-!
# S4-EtPBC-A, O2 L8b: `TrG` is onto and natural; `BCSurj 2` for `FGT` sheaves; killing degree-1 classes
* `TrG_surjective`, **`TrG_natural`** (`TrG G (x ∘ ιP^*m) = TrG H x ∘ ι^*m`);
* **`bcSurj_two_fgt`**: `BCSurj 2` for every `FGT` sheaf on `P¹_S` (`surjAt_coprod`, `bcSurj_two_free`, `bcSurj_two_of_epi`);
* `NT`, **`kill_lift`**: for `T` affine over `P¹_K`, every `κ ∈ Ext¹(Λ[T], ιP^*G)` is `κH ∘ ιP^*m` with `m : H ⟶ G`,
  `H` an `FGT` sheaf (`exists_kill` on `T`, `extFree_comp_mk₀`, the covariant exact sequence).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.EtMV

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC.GenGeo RamanujanPetersson.EtPBC.Z3
  RamanujanPetersson.EtPBC.EtDeg RamanujanPetersson.EtPBC.EtKum RamanujanPetersson.EtCompact.GalTrE
  RamanujanPetersson.EtCompact.PushBC

universe u

section GenSurjG

universe w v₁ u₁ v₂ u₂

end GenSurjG

section TrG

variable {K : Type} [Field K] [IsAlgClosed K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))
  (s : GeomPt S) [IsIso (s.pt ≫ gS)] (Λ : Type) [CommRing Λ]

theorem TrG_natural {H G : EtSh Λ (PV K gS)} (m : H ⟶ G)
    (x : Ext.{0} (freeSh Λ (etId (P1 K))) ((pull (ιP gS s) Λ).obj H) 2) :
    TrG gS s Λ G (x.comp (Ext.mk₀ ((pull (ιP gS s) Λ).map m)) (add_zero 2)) =
      (TrG gS s Λ H x).comp (Ext.mk₀ ((pull (fibι (qV K gS) s) Λ).map m)) (add_zero 2) := by
  unfold TrG
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero (x.mapExactFunctor (pull (fibToP1 K gS s) Λ)),
    Ext.mk₀_comp_mk₀ ((pull (fibToP1 K gS s) Λ).map ((pull (ιP gS s) Λ).map m)), wG_natural,
    ← Ext.mk₀_comp_mk₀ (wG gS s Λ H),
    ← Ext.comp_assoc_of_third_deg_zero (x.mapExactFunctor (pull (fibToP1 K gS s) Λ)),
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (uE gS s Λ))]

end TrG

end RamanujanPetersson.EtPBC.EtMV

end

end


