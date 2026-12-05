-- Prove2me | Definitions.hex_48.hex_7c.Def_WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
-- name    : WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:11:40.307151+00:00
-- url     : https://prove2.me/theorems/487c4450-d1f1-546f-8d49-17858cbcc77b
-- title:
--   Mixed deck–Frobenius automorphisms on a component
-- statement:
--   For a finite frame cover with group $M$ over $X$ of finite type over a finite field of characteristic $p$: `frameMixedAut a r` $=$ (deck transformation $a$) $\circ$ (Frobenius)$^r$ on the geometric cover; `frameMixedComponentAut`: its restriction to a connected component it fixes, compatible with the inclusion.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Mixed deck–Frobenius automorphisms on a component -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.ParallelComponents
namespace WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

private theorem componentIndexTransport_inclusion {Z : Scheme.{0}} [IsNoetherian Z]
    {i j : _root_.ConnectedComponents Z} (h : i = j) :
    (eqToIso (congrArg (fun t => (componentOpen t).toScheme) h)).hom ≫
      (componentOpen j).ι = (componentOpen i).ι := by
  cases h
  simp

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [LocallyOfFiniteType c] [QuasiCompact c]
  {L : SmallEtaleAbelianSheaf X} {M : Type} [AddCommGroup M] (R : FiniteFrameCover L M)
  (p : ℕ) [Fact p.Prime] [CharP k p]
local instance mixedFrameNoetherian : IsNoetherian (geom (frameStructure c R)) :=
  geometricFrameNoetherian c R

/-- A deck transformation composed with a power of Frobenius on the geometric cover. -/
abbrev frameMixedAut (a : AddAut M) (r : ℕ) : Aut (geom (frameStructure c R)) :=
  geometricFrameDeck c R a * geometricFrameFrobenius c R p ^ r

/-- The restriction of that automorphism to a connected component it fixes. -/
def frameMixedComponentAut (a : AddAut M) (r : ℕ)
    (i : _root_.ConnectedComponents (geom (frameStructure c R)))
    (hi : componentPermutation (frameMixedAut c R p a r) i = i) :
    Aut ((componentOpen i).toScheme) :=
  componentSchemeIso (frameMixedAut c R p a r) i ≪≫
    eqToIso (congrArg (fun t => (componentOpen t).toScheme) hi)

theorem frameMixedComponentAut_inclusion (a : AddAut M) (r : ℕ)
    (i : _root_.ConnectedComponents (geom (frameStructure c R)))
    (hi : componentPermutation (frameMixedAut c R p a r) i = i) :
    (frameMixedComponentAut c R p a r i hi).hom ≫ (componentOpen i).ι =
      (componentOpen i).ι ≫ (frameMixedAut c R p a r).hom := by
  have hh : (eqToIso (congrArg (fun t => (componentOpen t).toScheme) hi)).hom ≫
      (componentOpen i).ι = (componentOpen (componentPermutation (frameMixedAut c R p a r) i)).ι := componentIndexTransport_inclusion hi
  rw [frameMixedComponentAut, Iso.trans_hom, Category.assoc, hh]
  exact componentSchemeIso_inclusion (frameMixedAut c R p a r) i

end WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism


