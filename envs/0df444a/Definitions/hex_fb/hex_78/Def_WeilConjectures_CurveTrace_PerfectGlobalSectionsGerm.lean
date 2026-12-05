-- Prove2me | Definitions.hex_fb.hex_78.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsGerm
-- name    : WeilConjectures_CurveTrace_PerfectGlobalSectionsGerm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:12.71144+00:00
-- url     : https://prove2.me/theorems/fb788515-c605-542e-a22a-7e3466f2e9f6
-- title:
--   Germs of global sections at a geometric point
-- statement:
--   `globalSectionsGerm s F`: global sections to the stalk at $s$; `nativeTerminalPoint s`: the point of the final object over $s$; `nativeGlobalSectionsGerm`: the germ map through that point.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_75.hex_aa.Def_WeilConjectures_CurveTrace_PerfectNativeGlobalSectionsEvaluation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Germs of global sections at a geometric point -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (F : SmallEtaleAbelianSheaf X)

/-- The germ of a global section at a geometric point. -/
def globalSectionsGerm : CompactSupportModel.sectionsFunctor.obj F ⟶
    (Scheme.pointSmallEtale s).sheafFiber.obj F :=
  (globalSectionsIso F).hom ≫
    (Scheme.pointSmallEtale s).toPresheafFiber (topEtale X) (topPt (s := s)) F.obj

variable {F} {H : SmallEtaleAbelianSheaf X} (a : F ⟶ H)

/-- The point of the final étale object over a geometric point. -/
def nativeTerminalPoint : (Scheme.pointSmallEtale s).fiber.obj (⊤_ SmallEtaleSite X) := by
  letI := (Scheme.pointSmallEtale s).uniqueFiberObj _ terminalIsTerminal
  exact default

/-- The germ of a global section through the final object. -/
def nativeGlobalSectionsGerm (F : SmallEtaleAbelianSheaf X) : CompactSupportModel.sectionsFunctor.obj F ⟶
    (Scheme.pointSmallEtale s).sheafFiber.obj F :=
  (nativeGlobalSectionsEquiv F).toAddCommGrpIso.hom ≫
    (Scheme.pointSmallEtale s).toPresheafFiber _ (nativeTerminalPoint s) F.obj

variable {Y : Scheme.{0}} (f : X ⟶ Y) (G : SmallEtaleAbelianSheaf Y)

end WeilConjectures.CurveTrace


