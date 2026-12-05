-- Prove2me | Definitions.hex_c3.hex_f6.Def_WeilConjectures_Etale_StalkBaseChangeThmHeavy
-- name    : WeilConjectures_Etale_StalkBaseChangeThmHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:05:23.007495+00:00
-- url     : https://prove2.me/theorems/c3f6aecc-0146-5846-9570-2ef51ec7b3c3
-- title:
--   The base change morphism at a stalk, on germs
-- statement:
--   Let $Y'=Y\times_XX'$ be a cartesian square with $f:Y\to X$, $g:X'\to X$, $f':Y'\to X'$, $g':Y'\to Y$, $f$ and $f'$ quasi-compact and quasi-separated, and $s'$ a geometric point of $X'$ with separably closed field. On the germ of the class of $x$ over a neighbourhood $j$ of $gs'$, the stalk at $s'$ of the base change morphism, read through the identifications of stalks of $R^qf_*$ and $R^qf'_*$ with cohomology over strict henselizations, is `PhiBC` (`stalk_baseChange_germ`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_f4.hex_89.Thm_WeilConjectures_Etale_ShStalk_mu_relHBaseChange
import Theorems.hex_9f.hex_3a.Thm_WeilConjectures_Etale_ShStalk_stalkEquiv_germ
import Definitions.hex_66.hex_ae.Def_WeilConjectures_Etale_StalkBaseChangeThm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The base change morphism at a stalk, on germs -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open ProLim CohPb

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

theorem stalk_baseChange_germ (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (j : I₀ (s' ≫ g))
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y)
      ((smallEtaleBaseChange f).obj ((D₀ (s' ≫ g)).obj j))) G q) :
    stalkEquiv s' f' q ((smallEtalePullback g').obj G)
        ((Scheme.pointSmallEtale s').sheafFiber.map (higherDirectImageBaseChange h q G)
          ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f q).obj G)
            ((Scheme.pointSmallEtale (s' ≫ g)).toPresheafFiber ((D₀ (s' ≫ g)).obj j)
              ((J₀ (s' ≫ g)).obj j).2 ((higherDirectImage f q).obj G).obj
                ((toHigherDirectImage f q G).app (op ((D₀ (s' ≫ g)).obj j)) x)))) =
      PhiBC h s' q G
        (ProLim.mu (c := cY (s' ≫ g) f) (psh (s' ≫ g) f) (hpY (s' ≫ g) f) q G j x) := by
  obtain ⟨k, ⟨b⟩⟩ := exists_I₀_hom s' ((bcN g s').obj ((J₀ (s' ≫ g)).obj j))
  have h1 := ConcreteCategory.congr_hom (toPresheafFiber_sheafFiberPullbackIso_hom g s'
    ((higherDirectImage f q).obj G) ((D₀ (s' ≫ g)).obj j) ((J₀ (s' ≫ g)).obj j).2)
    ((toHigherDirectImage f q G).app (op ((D₀ (s' ≫ g)).obj j)) x)
  have h2 := ConcreteCategory.congr_hom ((Scheme.pointSmallEtale s').toPresheafFiber_naturality
    (higherDirectImageBaseChange h q G).hom ((smallEtaleBaseChange g).obj ((D₀ (s' ≫ g)).obj j))
    (fiberCompEquiv g s' ((D₀ (s' ≫ g)).obj j) ((J₀ (s' ≫ g)).obj j).2))
    (((smallEtalePullbackPushforwardAdjunction g).unit.app
      ((higherDirectImage f q).obj G)).hom.app (op ((D₀ (s' ≫ g)).obj j))
        ((toHigherDirectImage f q G).app (op ((D₀ (s' ≫ g)).obj j)) x))
  have h3 := baseChange_unit h q G ((D₀ (s' ≫ g)).obj j)
    ((toHigherDirectImage f q G).app (op ((D₀ (s' ≫ g)).obj j)) x)
  have h4 := toPush_toHigherDirectImage h q G ((D₀ (s' ≫ g)).obj j) x
  have hw := ConcreteCategory.congr_hom ((Scheme.pointSmallEtale s').toPresheafFiber_w b.1
    ((J₀ s').obj k).2 ((higherDirectImage f' q).obj ((smallEtalePullback g').obj G)).obj)
    ((toHigherDirectImage f' q ((smallEtalePullback g').obj G)).app
      (op ((smallEtaleBaseChange g).obj ((D₀ (s' ≫ g)).obj j))) (relHBaseChange h q G _ x))
  have hn := ConcreteCategory.congr_hom ((toHigherDirectImage f' q
    ((smallEtalePullback g').obj G)).naturality b.1.op) (relHBaseChange h q G _ x)
  rw [b.2] at hw
  have hg := WeilConjectures.Etale.ShStalk.stalkEquiv_germ s' f' q ((smallEtalePullback g').obj G) k
    ((Ext.mk₀ ((freeSheafFunctor _).map (bfp f' s' b))).comp (relHBaseChange h q G _ x)
      (zero_add q))
  have hm := WeilConjectures.Etale.ShStalk.mu_relHBaseChange h s' q G j k b x
  have eA := (congrArg (fun t ↦ (Scheme.pointSmallEtale s').presheafFiber.map
      (higherDirectImageBaseChange h q G).hom t) h1).trans
    (h2.trans ((congrArg (fun t ↦ (Scheme.pointSmallEtale s').toPresheafFiber
        ((smallEtaleBaseChange g).obj ((D₀ (s' ≫ g)).obj j))
        (fiberCompEquiv g s' ((D₀ (s' ≫ g)).obj j) ((J₀ (s' ≫ g)).obj j).2)
        ((higherDirectImage f' q).obj ((smallEtalePullback g').obj G)).obj t) (h3.trans h4)).trans
      (hw.symm.trans (congrArg (fun t ↦ (Scheme.pointSmallEtale s').toPresheafFiber
        ((D₀ s').obj k) ((J₀ s').obj k).2
        ((higherDirectImage f' q).obj ((smallEtalePullback g').obj G)).obj t) hn.symm))))
  exact (congrArg (stalkEquiv s' f' q ((smallEtalePullback g').obj G)) eA).trans (hg.trans hm)

end WeilConjectures.Etale.ShStalk


