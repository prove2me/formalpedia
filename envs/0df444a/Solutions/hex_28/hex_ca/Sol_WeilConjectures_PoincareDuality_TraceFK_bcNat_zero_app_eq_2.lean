-- Prove2me | solution 2 for WeilConjectures.PoincareDuality.TraceFK.bcNat_zero_app_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:43:12.426463+00:00
-- url     : https://prove2.me/submissions/734adee8-3c79-4af2-bd9f-c5bef0dc7506

import Mathlib
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
variable {U P Y U' P' Y' : Scheme.{0}}
variable (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
variable [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
variable {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
variable (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
variable [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
variable [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
variable (A : Ab.{1})
omit [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
  [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
  [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
theorem solution (G : SmallEtaleAbelianSheaf P) :
    (higherDirectImageBaseChangeNat hP 0).app G = higherDirectImageBaseChange hP 0 G := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
