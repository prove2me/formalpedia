-- Prove2me | Definitions.hex_3b.hex_7f.Def_WeilConjectures_CurveTrace_HcBasic
-- name    : WeilConjectures_CurveTrace_HcBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:12:09.244279+00:00
-- url     : https://prove2.me/theorems/3b7f7994-bddd-5d1e-88fa-115f25322b42
-- title:
--   Compactly supported cohomology relative to a closed complement
-- statement:
--   - For a short exact sequence of abelian sheaves on a site, $H^0$ of the first map is injective, and the image of the connecting map is the kernel of $H^{q+1}$ of the first map; `equivOfSubsingleton`: if $H^{q+1}$ and $H^{q+2}$ of the third term vanish, $H^{q+2}$ of the first two terms agree.
--   - For a closed immersion $i:Z\to X$ with open complement $j$: `Hc i F q` $=H^q(X,j_!j^{*}F)$; `HcToH`: the map to $H^q(X,F)$ from the excision sequence; `eZ`: $H^0$ of the third term is $H^0(Z,i^{*}F)$; `resZ`: restriction $H^0(X,F)\to H^0(Z,i^{*}F)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L): the exact sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_65.hex_ee.Def_WeilConjectures_CurveTrace_HcCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology relative to a closed complement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Abstract

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)

include hS in

theorem H_map_f_zero_injective : Function.Injective (Sheaf.H.map S.f 0) := by
  have hm : Mono S.f := hS.mono_f
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := Sheaf.H.addEquiv₀_map S.f x
  rw [hx, map_zero] at h
  have h' : Ext.addEquiv₀ x = 0 := (cancel_mono S.f).1 (by rw [← h, zero_comp])
  exact (AddEquiv.map_eq_zero_iff _).1 h'

theorem range_bdry (q : ℕ) : (bdry hS q).range = (Sheaf.H.map S.f (q + 1)).ker := by
  ext x
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    change Sheaf.H.map S.f (q + 1) (y.comp hS.extClass rfl) = 0
    rw [Sheaf.H.map_apply, Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.comp_zero]
  · intro hx
    rw [Sheaf.H.map_apply] at hx
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ _ hS x hx (n₀ := q) rfl
    exact ⟨z, hz⟩

/-- `H^{q+2}` of the first two terms agree when the third term has no `H^{q+1}`, `H^{q+2}`. -/
def equivOfSubsingleton (q : ℕ) (h₁ : Subsingleton (S.X₃.H (q + 1)))
    (h₂ : Subsingleton (S.X₃.H (q + 2))) : S.X₁.H (q + 2) ≃+ S.X₂.H (q + 2) :=
  (kerEquiv hS (q + 1) fun _ ↦ ⟨0, Subsingleton.elim _ _⟩).trans
    ((AddEquiv.addSubgroupCongr (eq_top_iff.2 fun _ _ ↦
      (AddMonoidHom.mem_ker).2 (Subsingleton.elim _ _))).trans AddSubgroup.topEquiv)

variable {G : Type*} [AddCommGroup G] (e : S.X₃.H 0 ≃+ G)

theorem range_bdry_comp : ((bdry hS 0).comp e.symm.toAddMonoidHom).range =
    (Sheaf.H.map S.f 1).ker := by
  rw [← range_bdry hS 0]
  ext x
  simp only [AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply,
    AddEquiv.coe_toAddMonoidHom]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨_, hy⟩, fun ⟨y, hy⟩ ↦ ⟨e y, by rw [AddEquiv.symm_apply_apply, hy]⟩⟩

end Abstract

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- Cohomology of `j_! j^* F` for the open complement `j` of a closed subscheme. -/
abbrev Hc (F : SmallEtaleAbelianSheaf X) (q : ℕ) : Type 1 :=
  ((shriek (jCompl i)).obj ((restr (jCompl i)).obj F)).H q

/-- The map from compactly supported cohomology to cohomology. -/
def HcToH (F : SmallEtaleAbelianSheaf X) (q : ℕ) : Hc i F q →+ F.H q :=
  Sheaf.H.map (excisionComplex i F).f q

/-- `H^0` of the closed term of the excision sequence as `H^0(Z, i^* F)`. -/
def eZ (F : SmallEtaleAbelianSheaf X) :
    (excisionComplex i F).X₃.H 0 ≃+ ((smallEtalePullback i).obj F).H 0 :=
  HClosedEquiv i _ 0

/-- Restriction of global sections to the closed subscheme. -/
def resZ (F : SmallEtaleAbelianSheaf X) : F.H 0 →+ ((smallEtalePullback i).obj F).H 0 :=
  (eZ i F).toAddMonoidHom.comp (Sheaf.H.map (excisionComplex i F).g 0)

section FiniteZ

variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [IsFinite (i ≫ c)]

end FiniteZ

end WeilConjectures.CurveTrace


