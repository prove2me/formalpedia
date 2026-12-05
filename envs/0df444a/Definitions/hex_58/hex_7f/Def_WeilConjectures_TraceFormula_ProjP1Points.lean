-- Prove2me | Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points
-- name    : WeilConjectures_TraceFormula_ProjP1Points
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:00:37.442148+00:00
-- url     : https://prove2.me/theorems/587fe753-c97a-51c7-87c1-2a4bdc7cf6fd
-- title:
--   Residue fields of strict henselizations and the projective line over them
-- statement:
--   - `kG s`: the residue field of the strict henselization at $s$ (separably closed); `kmapG` the map induced by $g$.
--   - `SZ` $=\operatorname{Spec}\mathbb Z$; for $Y$ a base change of $\mathbb P^1_{\mathbb Z}$ along $W$, `yshIsoW` identifies the base change of $Y$ to $\mathcal O^{sh}_s$ with $\mathbb P^1_{\mathcal O^{sh}_s}$ (`liftP1`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_b9.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBC
import Definitions.hex_09.hex_ca.Def_WeilConjectures_TraceFormula_ProjESurjPts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Residue fields of strict henselizations and the projective line over them -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ULift.algebra'

section Residue

variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

lemma range_shToΩ_of_etale {V X : Scheme.{0}} (e : V ⟶ X) [Etale e] (v : Spec (.of Ω) ⟶ V) :
    Set.range (shToΩ (v ≫ e)) = Set.range (shToΩ v) := by
  rw [← rho_shToΩ e v]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨rho e v x, (ConcreteCategory.comp_apply _ _ _).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (rho e v)).2 y
    exact ⟨x, ConcreteCategory.comp_apply _ _ _⟩

/-- The residue field of the strict henselization at `s`. -/
abbrev kG {S : Scheme.{0}} (s : Spec (.of Ω) ⟶ S) : Type := OSh s ⧸ IsLocalRing.maximalIdeal (OSh s)

/-- `kG s` is a field. Registered as an instance. -/
instance instFieldKG {S : Scheme.{0}} (s : Spec (.of Ω) ⟶ S) : Field (kG s) :=
  inferInstanceAs (Field (IsLocalRing.ResidueField (OSh s)))

/-- `kG s` is separably closed. Registered as an instance. -/
instance instIsSepClosedKG {S : Scheme.{0}} (s : Spec (.of Ω) ⟶ S) : IsSepClosed (kG s) :=
  inferInstanceAs (IsSepClosed (IsLocalRing.ResidueField (OSh s)))

variable {X' X : Scheme.{0}} (g : X' ⟶ X) (s' : Spec (.of Ω) ⟶ X')

/-- The map of residue fields of strict henselizations induced by `g`. -/
abbrev kmapG : kG (s' ≫ g) →+* kG s' := IsLocalRing.ResidueField.map (rho g s').hom

end Residue

section Geom

/-- The scheme `Spec ℤ`. -/
abbrev SZ : Scheme.{0} := Spec (.of (ULift.{0} ℤ))

lemma SZ_hom_ext {T : Scheme.{0}} (a b : T ⟶ SZ) : a = b := specULiftZIsTerminal.hom_ext a b

variable {W Y : Scheme.{0}} {f : Y ⟶ W} [QuasiCompact f] [QuasiSeparated f]
  {q : Y ⟶ P1 (ULift.{0} ℤ)} {c : W ⟶ SZ} (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ W)

/-- The map `ℙ¹_{O^{sh}_s} ⟶ Y` over the strict henselization. -/
def liftP1 : P1 (OSh s) ⟶ Y :=
  hY.lift (P1.bcMap (ULift.{0} ℤ) (OSh s)) (P1.π (OSh s) ≫ tc s) (by
    rw [P1.bcMap_π, Category.assoc]
    exact congrArg _ (SZ_hom_ext _ _))

omit [QuasiCompact f] [QuasiSeparated f] in
@[reassoc (attr := simp)]
lemma liftP1_q : liftP1 hY s ≫ q = P1.bcMap (ULift.{0} ℤ) (OSh s) := hY.lift_fst _ _ _

omit [QuasiCompact f] [QuasiSeparated f] in
@[reassoc (attr := simp)]
lemma liftP1_f : liftP1 hY s ≫ f = P1.π (OSh s) ≫ tc s := hY.lift_snd _ _ _

omit [QuasiCompact f] [QuasiSeparated f] in
lemma isPullback_liftP1 : IsPullback (liftP1 hY s) (P1.π (OSh s)) f (tc s) := by
  have hb := P1.isPullback_bcMap (ULift.{0} ℤ) (OSh s)
  rw [SZ_hom_ext (Spec.map _) (tc s ≫ c), ← liftP1_q hY s] at hb
  exact IsPullback.of_right hb (liftP1_f hY s) hY

/-- The base change of `Y` to the strict henselization at `s` is the projective line over it. -/
def yshIsoW : P1 (OSh s) ≅ Ysh s f := (isPullback_liftP1 hY s).isoPullback

omit [QuasiCompact f] [QuasiSeparated f] in
@[reassoc (attr := simp)]
lemma yshIsoW_hom_psh : (yshIsoW hY s).hom ≫ psh s f = liftP1 hY s :=
  (isPullback_liftP1 hY s).isoPullback_hom_fst

omit [QuasiCompact f] [QuasiSeparated f] in
@[reassoc (attr := simp)]
lemma yshIsoW_hom_snd : (yshIsoW hY s).hom ≫ pullback.snd f (tc s) = P1.π (OSh s) :=
  (isPullback_liftP1 hY s).isoPullback_hom_snd

variable {W' Y' : Scheme.{0}} {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) (s' : Spec (.of Ω) ⟶ W')

lemma iP1_bcMapG :
    letI := (rho g s').hom.toAlgebra
    letI := (kmapG g s').toAlgebra
    ProperBaseChangeP1.iP1 (IsLocalRing.maximalIdeal (OSh s')) ≫ P1.bcMap (OSh (s' ≫ g)) (OSh s') =
      P1.bcMap (kG (s' ≫ g)) (kG s') ≫
        ProperBaseChangeP1.iP1 (IsLocalRing.maximalIdeal (OSh (s' ≫ g))) := by
  let _ := (rho g s').hom.toAlgebra
  let _ := (kmapG g s').toAlgebra
  let _ : Algebra (OSh (s' ≫ g)) (kG s') :=
    ((algebraMap (OSh s') (kG s')).comp (rho g s').hom).toAlgebra
  rw [ProperBaseChangeP1.iP1, ProperBaseChangeP1.iP1, bcMap_comp' rfl]
  exact (bcMap_comp' (IsLocalRing.ResidueField.map_comp_residue _)).symm

end Geom

end WeilConjectures.TraceFormula.Proj


