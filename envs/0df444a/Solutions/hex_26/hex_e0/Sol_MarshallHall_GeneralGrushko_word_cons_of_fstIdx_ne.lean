-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.word_cons_of_fstIdx_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:11:43.186163+00:00
-- url     : https://prove2.me/submissions/a59540dd-44b1-42fc-9221-3052cdd35d6f

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {b : Bool}
    (a : binaryFamily G H b)
    (x : binaryIndexedProduct (G := G) (H := H))
    (hidx : (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x).fstIdx ≠ some b)
    (ha : a ≠ 1) :
    Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
        (Monoid.CoprodI.of a * x) =
      Monoid.CoprodI.Word.cons a
        (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x) hidx ha := by
  apply (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)).symm.injective
  change Monoid.CoprodI.Word.prod
      (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
        (Monoid.CoprodI.of a * x)) =
    Monoid.CoprodI.Word.prod
      (Monoid.CoprodI.Word.cons a
        (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x) hidx ha)
  let e := Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
  have he : e (Monoid.CoprodI.of a * x) =
      Monoid.CoprodI.of a • e x := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change Monoid.CoprodI.of a * x =
      Monoid.CoprodI.Word.prod (Monoid.CoprodI.of a • e x)
    rw [Monoid.CoprodI.Word.prod_smul]
    change Monoid.CoprodI.of a * x =
      Monoid.CoprodI.of a * e.symm (e x)
    rw [e.symm_apply_apply]
  rw [he, Monoid.CoprodI.Word.prod_cons,
    Monoid.CoprodI.Word.prod_smul]
end MarshallHall.GeneralGrushko
