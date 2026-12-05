-- Prove2me | Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale
-- name    : WeilConjectures_Etale_ShriekFiniteEtale
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:00:45.338028+00:00
-- url     : https://prove2.me/theorems/4e7d254a-1e9e-5bdb-9bac-278326b8dfc6
-- title:
--   Extension by zero along an open and closed immersion
-- statement:
--   Let $e:A\to B$ be both an open and a closed immersion (universe $0$), with complement $j^c$. `rho e`: $e^{*}e_*\cong\mathrm{id}$; `alpha e`: the natural map $e_!\to e_*$. The fibre product of $A$ with its complement is empty (instance); points of $B$ lie in $A$ or in the complement; sheaves on an empty scheme are zero.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.7 (tag 03S7): $j_!\to j_*$ is an isomorphism for $j$ finite étale, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_e1.hex_b1.Def_WeilConjectures_Etale_IsoTransport
import Definitions.hex_19.hex_ab.Def_WeilConjectures_Etale_ShriekFiniteEtaleAux
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_c7.hex_46.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidPush
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic
import Definitions.hex_3a.hex_c5.Def_WeilConjectures_TraceFormula_FinitenessTraceLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open and closed immersion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ShriekFin

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Clopen

variable {A B : Scheme.{0}} (e : A ⟶ B) [IsOpenImmersion e] [IsClosedImmersion e]

/-- The counit isomorphism `e^* e_* ≅ id` for an open immersion. -/
def rho : smallEtalePushforward e ⋙ restr e ≅ 𝟭 _ := asIso (restrAdj e).counit

/-- The natural map `e_! ⟶ e_*`. -/
def alpha : shriek e ⟶ smallEtalePushforward e where
  app N := (shriek e).map ((rho e).inv.app N) ≫ (shriekAdj e).counit.app _
  naturality N N' g := by
    have h1 := (rho e).inv.naturality g
    have h2 := (shriekAdj e).counit.naturality ((smallEtalePushforward e).map g)
    simp only [Functor.id_map, Functor.comp_map] at h1 h2
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, h1, Functor.map_comp_assoc, h2]

lemma alpha_app_eq (N : SmallEtaleAbelianSheaf A) :
    (alpha e).app N = ((shriekAdj e).homEquiv _ _).symm ((rho e).inv.app N) := by
  rw [Adjunction.homEquiv_counit]
  rfl

/-- A clopen subscheme and its complement do not meet. Registered as an instance. -/
instance instIsEmptyCarrierCarrierCommRingCatPullbackSchemeJCompl : IsEmpty ↑(pullback e (jCompl e)) :=
  ⟨fun p ↦ IsEmpty.false ((pullbackSymmetry e (jCompl e)).hom p)⟩

lemma clopen_cover (x : B) : x ∈ Set.range e ∨ x ∈ Set.range (jCompl e) :=
  (openCompl_cover e x).symm

lemma isZero_of_isEmpty_scheme {S : Scheme.{0}} [IsEmpty S] (G : SmallEtaleAbelianSheaf S) :
    IsZero G := by
  rw [IsZero.iff_id_eq_zero]
  ext V s
  have : IsEmpty V.unop.left := ⟨fun v ↦ (inferInstance : IsEmpty S).false (V.unop.hom v)⟩
  exact (AddCommGrpCat.isZero_iff_subsingleton.1 (isZero_obj_of_isEmpty G V.unop)).elim _ _

lemma unit_restr_alpha (N : SmallEtaleAbelianSheaf A) :
    (shriekAdj e).unit.app N ≫ (restr e).map ((alpha e).app N) = (rho e).inv.app N := by
  have h0 := ((shriekAdj e).homEquiv _ _).apply_symm_apply ((rho e).inv.app N)
  rw [Adjunction.homEquiv_unit] at h0
  rw [alpha_app_eq]
  exact h0

end Clopen

end WeilConjectures.Etale.ShriekFin


