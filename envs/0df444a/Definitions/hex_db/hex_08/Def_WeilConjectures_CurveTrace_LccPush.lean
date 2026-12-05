-- Prove2me | Definitions.hex_db.hex_08.Def_WeilConjectures_CurveTrace_LccPush
-- name    : WeilConjectures_CurveTrace_LccPush
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:57:06.79073+00:00
-- url     : https://prove2.me/theorems/db08b2d1-57b1-56bf-a367-b8f03a5abbc2
-- title:
--   Cohomology along isomorphisms and trivializing covers
-- statement:
--   - $H^0$ of a monomorphism is injective; `cohomologyAddEquivOfIso e q`: $H^q$ of isomorphic sheaves agree.
--   - `locallyConstantConstAddEquiv`: locally constant functions on a connected space are constants.
--   - `TrivializingCover.H_coeff t q`: for a trivializing cover $\pi:U'\to U$ of $L$, $H^q(U',\pi^{*}L)\cong H^q(U',\underline M)$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_1a.hex_47.Def_WeilConjectures_CurveTrace_LccCover
import Definitions.hex_ba.hex_62.Def_WeilConjectures_Etale_DivisorSequence
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology along isomorphisms and trivializing covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale
open WeilConjectures.Etale.LocConstU

variable {X : Scheme.{0}}

theorem injective_H_map_zero {F G : SmallEtaleAbelianSheaf X} (f : F ⟶ G) [Mono f] :
    Function.Injective (Sheaf.H.map f 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := Sheaf.H.addEquiv₀_map f x
  rw [hx, map_zero] at h
  have h' : Abelian.Ext.addEquiv₀ x = 0 := by
    apply (cancel_mono f).1
    rw [← h]
    simp
  exact (AddEquiv.map_eq_zero_iff _).1 h'

/-- Cohomology groups of isomorphic sheaves are isomorphic. -/
def cohomologyAddEquivOfIso {F G : SmallEtaleAbelianSheaf X} (e : F ≅ G) (q : ℕ) :
    F.H q ≃+ G.H q where
  toFun := Sheaf.H.map e.hom q
  invFun := Sheaf.H.map e.inv q
  left_inv x := by
    rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  right_inv x := by
    rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]
  map_add' := (Sheaf.H.map e.hom q).map_add

/-- Locally constant functions on a connected space are constant. -/
def locallyConstantConstAddEquiv {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    (M : Type*) [AddCommGroup M] : LocallyConstant Y M ≃+ M where
  toFun f := f (Classical.choice (inferInstance : Nonempty Y))
  invFun m := LocallyConstant.const Y m
  left_inv f := (f.eq_const (Classical.choice (inferInstance : Nonempty Y))).symm
  right_inv m := by dsimp
  map_add' _ _ := rfl

variable {U : Scheme.{0}} {L : SmallEtaleAbelianSheaf U}

/-- Cohomology of the pulled-back sheaf on a trivializing cover as cohomology of a constant sheaf. -/
def TrivializingCover.H_coeff (t : TrivializingCover L) (q : ℕ) :
    ((smallEtalePullback t.π).obj L).H q ≃+ (const t.U' t.M).H q :=
  cohomologyAddEquivOfIso t.iso q

end WeilConjectures.CurveTrace


