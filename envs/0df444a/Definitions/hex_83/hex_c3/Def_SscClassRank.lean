-- Prove2me | Definitions.hex_83.hex_c3.Def_SscClassRank
-- name    : SscClassRank
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:34.495927+00:00
-- url     : https://prove2.me/theorems/83c34876-a847-5d8d-9e0e-ccbfb0e4e2ca
-- title:
--   Rank within one color class
-- statement:
--   Expresses the order-isomorphism index of an edge as the number of earlier equal-color edges.

import Definitions.hex_0e.hex_7a.Def_SscPlacement
import Mathlib.Order.Interval.Finset.Fin

namespace Ssc.D1.ClassRank

def agreesBefore {n a r} (colors : Fin n→Labels a r) (e : Fin n) (j : ℕ) : Prop :=
  if h : j<n then colors ⟨j,h⟩=colors e else False

instance {n a r} (colors : Fin n→Labels a r) (e : Fin n) (j : ℕ) : Decidable (agreesBefore colors e j) := by
  unfold agreesBefore
  infer_instance

theorem rank {n a r} (colors : Fin n→Labels a r) (e : Fin n) :
    (indexInClass colors e).val=((Finset.range e.val).filter (agreesBefore colors e)).card := by
  let members := Finset.univ.filter (fun i=>colors i=colors e)
  let iso := members.orderIsoOfFin rfl
  let point : members := ⟨e,by simp [members]⟩
  let v := iso.symm point
  change v.val=_
  rw [←Fin.card_Iio]
  refine Finset.card_bij (fun j _=>(iso j).val.val) ?_ ?_ ?_
  · intro j hj
    have lt : iso j<point := by simpa [v] using (iso.strictMono (Finset.mem_Iio.mp hj))
    have mem : colors (iso j).val=colors e := (Finset.mem_filter.mp (iso j).property).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,by simpa [agreesBefore,(iso j).val.isLt] using mem⟩
  · intro i _ j _ eq
    exact iso.injective (Subtype.ext (Fin.ext eq))
  · intro j hj
    obtain ⟨sm,ok⟩ := Finset.mem_filter.mp hj
    have small := Finset.mem_range.mp sm
    have valid : j<n := lt_trans small e.isLt
    have mem : colors ⟨j,valid⟩=colors e := by simpa [agreesBefore,valid] using ok
    let p : members := ⟨⟨j,valid⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩⟩
    refine ⟨iso.symm p,Finset.mem_Iio.mpr (iso.symm.strictMono (show p<point from small)),?_⟩
    simp [p]

end Ssc.D1.ClassRank


