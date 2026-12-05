-- Prove2me | Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
-- name    : WeilConjectures_Etale_LongExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:00:12.038728+00:00
-- url     : https://prove2.me/theorems/03b28ab1-5d55-5d7a-b87d-cc4e18956662
-- title:
--   Consequences of the long exact cohomology sequence on a site
-- statement:
--   Let $(C,J)$ be a site with abelian sheaves valued in abelian groups one universe above the morphisms, with sheafification and $\operatorname{Ext}$ groups, and let $0\to X_1\xrightarrow{f}X_2\xrightarrow{g}X_3\to0$ be a short exact sequence of abelian sheaves. Write $H^i$ for sheaf cohomology.
--
--   - The boundary $\delta\colon H^i(X_3)\to H^{i+1}(X_1)$ is an additive map with kernel the image of $H^i(g)$; the image of $H^i(f)$ is the kernel of $H^i(g)$.
--   - If $H^{i+1}(X_2)=0$, then $\delta$ is surjective and induces $H^i(X_3)/\operatorname{im}H^i(g)\cong H^{i+1}(X_1)$.
--   - If $H^i(g)$ is surjective, then $H^{i+1}(f)$ is injective and $H^{i+1}(X_1)\cong\ker H^{i+1}(g)$.
--   - For an abelian sheaf $B$ and $n\in\mathbb N$, multiplication by $n$ on $B$ induces multiplication by $n$ on $H^i(B)$.
-- source:
--   Standard homological algebra; no single published statement was used. Sheaf cohomology and the long exact sequence of `Ext`: Mathlib (`CategoryTheory.Sheaf.H`). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Consequences of the long exact cohomology sequence on a site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)

/-- The boundary map `H^i(X₃) → H^{i+1}(X₁)` of a short exact sequence of abelian sheaves. -/
def bdry (i : ℕ) : S.X₃.H i →+ S.X₁.H (i + 1) where
  toFun x := x.comp hS.extClass rfl
  map_zero' := by rw [Ext.zero_comp]
  map_add' x y := by rw [Ext.add_comp]

lemma bdry_surjective (i : ℕ) (h : Subsingleton (S.X₂.H (i + 1))) :
    Function.Surjective (bdry hS i) := by
  intro z
  obtain ⟨z₃, hz₃⟩ := Ext.covariant_sequence_exact₁ _ hS z (Subsingleton.elim _ _) rfl
  exact ⟨z₃, hz₃⟩

lemma bdry_ker (i : ℕ) : (bdry hS i).ker = (Sheaf.H.map S.g i).range := by
  ext x
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hx
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hS x rfl hx
    exact ⟨x₂, by rw [Sheaf.H.map_apply, hx₂]⟩
  · rintro ⟨y, rfl⟩
    change (Sheaf.H.map S.g i y).comp hS.extClass rfl = 0
    rw [Sheaf.H.map_apply, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

/-- If `H^{i+1}(X₂)` vanishes, the boundary induces an isomorphism from the cokernel of `H^i(X₂) → H^i(X₃)` to `H^{i+1}(X₁)`. -/
def cokerEquiv (i : ℕ) (h : Subsingleton (S.X₂.H (i + 1))) :
    (S.X₃.H i ⧸ (Sheaf.H.map S.g i).range) ≃+ S.X₁.H (i + 1) :=
  (QuotientAddGroup.quotientAddEquivOfEq (bdry_ker hS i).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (bdry_surjective hS i h))

include hS in
lemma map_f_injective (i : ℕ) (hg : Function.Surjective (Sheaf.H.map S.g i)) :
    Function.Injective (Sheaf.H.map S.f (i + 1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [Sheaf.H.map_apply] at hx
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x hx rfl
  obtain ⟨x₂, rfl⟩ := hg x₃
  have h0 : bdry hS i (Sheaf.H.map S.g i x₂) = 0 := by
    rw [← AddMonoidHom.mem_ker, bdry_ker]
    exact ⟨x₂, rfl⟩
  exact h0

include hS in
lemma map_f_range (i : ℕ) : (Sheaf.H.map S.f i).range = (Sheaf.H.map S.g i).ker := by
  ext x
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← Sheaf.H.map_comp_apply, S.zero, Sheaf.H.map_apply, Ext.mk₀_zero, Ext.comp_zero]
  · intro hx
    rw [Sheaf.H.map_apply] at hx
    obtain ⟨x₁, hx₁⟩ := Ext.covariant_sequence_exact₂ _ hS x hx
    exact ⟨x₁, by rw [Sheaf.H.map_apply, hx₁]⟩

/-- If `H^i(X₂) → H^i(X₃)` is surjective, `H^{i+1}(X₁)` is isomorphic to the kernel of `H^{i+1}(X₂) → H^{i+1}(X₃)`. -/
def kerEquiv (i : ℕ) (hg : Function.Surjective (Sheaf.H.map S.g i)) :
    S.X₁.H (i + 1) ≃+ (Sheaf.H.map S.g (i + 1)).ker :=
  (AddMonoidHom.ofInjective (map_f_injective hS i hg)).trans
    (AddEquiv.addSubgroupCongr (map_f_range hS (i + 1)))

lemma H_map_nsmul_id (B : Sheaf J Ab.{u + 1}) (n i : ℕ) (x : B.H i) :
    Sheaf.H.map (n • 𝟙 B) i x = n • x := by
  induction n with
  | zero => rw [zero_smul, zero_smul, Sheaf.H.map_apply, Ext.mk₀_zero, Ext.comp_zero]
  | succ n ih => rw [succ_nsmul, Sheaf.H.map_add_apply, ih, Sheaf.H.map_id_apply, succ_nsmul]

end WeilConjectures.Etale


