-- Prove2me | Definitions.hex_ac.hex_9b.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkCokernel
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkCokernel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:38.976411+00:00
-- url     : https://prove2.me/theorems/ac9b198f-827a-5ca3-8b12-3715e5ce3a77
-- title:
--   The Godement sequence splits at each point
-- statement:
--   A map of split short complexes compatible with retractions is compatible with sections. At a canonical point $x$: `fibreUnitSequence`: the stalk of $0\to F\to$ step $\to$ quotient $\to0$, short exact; `fibreUnitSplitting`: its splitting by the projection to the $x$-component; `fibreCokernelSection`: the induced section of the quotient; `fibreUnitSequenceMap`: naturality.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Proposition 4.2.3 (iii) and 4.2.9: the stalks of the Godement resolution are canonically split resolutions, so a complex is pointwise homotopy equivalent to its Godement resolution, pp. 212-214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6a.hex_5b.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkSplit
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement sequence splits at each point -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

theorem splitting_section_comm_of_retraction_comm
    {C : Type*} [CategoryTheory.Category C] [Preadditive C]
    {S T : ShortComplex C} (e : S ⟶ T) (s : S.Splitting) (t : T.Splitting)
    (hr : e.τ₂ ≫ t.r = s.r ≫ e.τ₁) : e.τ₃ ≫ t.s = s.s ≫ e.τ₂ := by
  letI := s.epi_g
  apply (cancel_epi S.g).1
  calc
    S.g ≫ (e.τ₃ ≫ t.s) = e.τ₂ ≫ (T.g ≫ t.s) := by
      rw [← Category.assoc, ← e.comm₂₃, Category.assoc]
    _ = e.τ₂ - (e.τ₂ ≫ t.r) ≫ T.f := by
      rw [t.g_s]
      simp only [Preadditive.comp_sub, Category.comp_id, Category.assoc]
    _ = (𝟙 _ - s.r ≫ S.f) ≫ e.τ₂ := by
      rw [hr]
      simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc, e.comm₁₂]
    _ = S.g ≫ (s.s ≫ e.τ₂) := by rw [← Category.assoc, s.g_s]

variable (X : Scheme.{0}) (x : X)

/-- The stalk at a point of the Godement short exact sequence. -/
abbrev fibreUnitSequence (F : SmallEtaleAbelianSheaf X) : ShortComplex Ab.{1} :=
  (ShortComplex.mk ((unit X).app F) (cokernel.π ((unit X).app F))
    (cokernel.condition _)).map (sf (point X x))

theorem fibreUnitSequence_shortExact (F : SmallEtaleAbelianSheaf X) :
    (fibreUnitSequence X x F).ShortExact := (shortExact X F).map _

/-- The splitting of the stalk of the Godement sequence. -/
def fibreUnitSplitting (F : SmallEtaleAbelianSheaf X) : (fibreUnitSequence X x F).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction _ (fibreUnitSequence_shortExact X x F).exact
    (fibreUnitRetraction X x F) (fibreUnitRetraction_unit X x F)
    (fibreUnitSequence_shortExact X x F).epi_g

/-- The section of the stalk of the Godement quotient. -/
def fibreCokernelSection (F : SmallEtaleAbelianSheaf X) :
    (sf (point X x)).obj ((quotient X).obj F) ⟶
      (sf (point X x)).obj ((step X).obj F) := (fibreUnitSplitting X x F).s

@[reassoc]
theorem fibreCokernelSection_projection (F : SmallEtaleAbelianSheaf X) :
    fibreCokernelSection X x F ≫ (sf (point X x)).map ((quotientProjection X).app F) = 𝟙 _ :=
  (fibreUnitSplitting X x F).s_g

@[reassoc]
theorem fibreProjection_section (F : SmallEtaleAbelianSheaf X) :
    (sf (point X x)).map ((quotientProjection X).app F) ≫ fibreCokernelSection X x F =
      𝟙 _ - fibreUnitRetraction X x F ≫ (sf (point X x)).map ((unit X).app F) :=
  (fibreUnitSplitting X x F).g_s

/-- The map of stalk sequences induced by a map of sheaves. -/
def fibreUnitSequenceMap {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    fibreUnitSequence X x F ⟶ fibreUnitSequence X x H where
  τ₁ := (sf (point X x)).map f
  τ₂ := (sf (point X x)).map ((step X).map f)
  τ₃ := (sf (point X x)).map ((quotient X).map f)
  comm₁₂ := by
    dsimp only [fibreUnitSequence, ShortComplex.map]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (sf (point X x)).map ((unit X).naturality f)
  comm₂₃ := by
    dsimp only [fibreUnitSequence, ShortComplex.map]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (sf (point X x)).map ((quotientProjection X).naturality f)

@[reassoc]
theorem fibreCokernelSection_naturality {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    (sf (point X x)).map ((quotient X).map f) ≫ fibreCokernelSection X x H =
      fibreCokernelSection X x F ≫ (sf (point X x)).map ((step X).map f) :=
  splitting_section_comm_of_retraction_comm (fibreUnitSequenceMap X x f)
    (fibreUnitSplitting X x F) (fibreUnitSplitting X x H)
    (fibreUnitRetraction_naturality X x f)

end WeilConjectures.CurveTrace.CoefficientComplex


