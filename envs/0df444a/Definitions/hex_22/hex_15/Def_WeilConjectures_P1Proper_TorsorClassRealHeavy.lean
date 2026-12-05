-- Prove2me | Definitions.hex_22.hex_15.Def_WeilConjectures_P1Proper_TorsorClassRealHeavy
-- name    : WeilConjectures_P1Proper_TorsorClassRealHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:22:27.397273+00:00
-- url     : https://prove2.me/theorems/221515fd-1b06-5c7c-a66a-a46e40e3d665
-- title:
--   Realizations determine the class
-- statement:
--   Let $0\to S_1\to S_2\to S_3\to0$ be a short exact sequence of abelian sheaves on $X_{\text{ét}}$, $e:S_1\cong\underline M$ (the locally constant sheaf, Lean `LCM X M`), $U$ an object of $X_{\text{ét}}$, $s\in S_3(U)$ and $P$ a finite étale $M$-torsor over $U$. A realization of $P$ over $s$ (Lean `Real S e s P`) is a section $y\in S_2(E)$, $E=P\to U\to X$, mapping to $s|_E$ with $\mathrm{act}_m^*y=y+m$ for all $m\in M$. `cls s=0` iff $s$ lifts to $S_2(U)$ iff the torsor has a section; realizations transfer to every sequence with injective middle term and equal class; two realizations of $P$ have the same class.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.Etale.Torsor.delta_eq_zero_iff` (imported as a statement).
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ) and its proof, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ec.hex_66.Thm_WeilConjectures_Etale_Torsor_delta_eq_zero_iff
import Definitions.hex_12.hex_cf.Def_WeilConjectures_P1Proper_TorsorClassReal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Realizations determine the class -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}}

variable (U : X.Etale) (P : FEtTorsor U.left M)

variable {U P}

variable (S : ShortComplex (SmallEtaleAbelianSheaf X)) (e : S.X₁ ≅ LCM X M)

variable {S e} {s : ToType (S.X₃.obj.obj (op U))}

variable (hS : S.ShortExact)

lemma cls_eq_zero_iff (s : ToType (S.X₃.obj.obj (op U))) :
    cls hS e s = 0 ↔ ∃ x : ToType (S.X₂.obj.obj (op U)), S.g.hom.app _ x = s := by
  rw [← delta_eq_zero_iff]
  unfold cls
  constructor
  · intro h
    have h2 := congrArg (fun z ↦ z.comp (Ext.mk₀ e.inv) (add_zero 1)) h
    simp only [Ext.zero_comp] at h2
    rw [← h2, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Ext.comp_mk₀_id]
  · intro h
    rw [h, Ext.zero_comp]

variable {hS}

namespace Real

variable (R : Real S e s P)
include R

theorem transfer' {S₂ : ShortComplex (SmallEtaleAbelianSheaf X)} (hS₂ : S₂.ShortExact)
    [Injective S₂.X₂] (e₂ : S₂.X₁ ≅ LCM X M) (s₂ : ToType (S₂.X₃.obj.obj (op U)))
    (h : cls hS₂ e₂ s₂ = cls hS e s) : Nonempty (Real S₂ e₂ s₂ P) := by
  obtain ⟨s₂', hs₂', ⟨R₂⟩⟩ := R.transfer hS₂ e₂
  obtain ⟨σ, hσ⟩ := (cls_eq_zero_iff hS₂ (s₂' - s₂)).1 (by rw [cls_sub, hs₂', h, sub_self])
  exact ⟨{ y := R₂.y - S₂.X₂.obj.map (projE U P).op σ
           g_y := by
             rw [map_sub, R₂.g_y, NatTrans.naturality_apply, hσ, map_sub, sub_sub_cancel]
           act_y := fun m ↦ by
             rw [map_sub, R₂.act_y, map_map_apply, actE_projE]
             abel }⟩

theorem cls_eq {S' : ShortComplex (SmallEtaleAbelianSheaf X)} {hS' : S'.ShortExact}
    {e' : S'.X₁ ≅ LCM X M} {s' : ToType (S'.X₃.obj.obj (op U))} (R' : Real S' e' s' P) :
    cls hS e s = cls hS' e' s' := by
  let J := smallEtaleSiteTopology X
  let I := torsorSeq J (LCM X M)
  have hI : I.ShortExact := torsorSeq_shortExact J _
  obtain ⟨s₁, hs₁, ⟨R₁⟩⟩ := R.transfer hI (Iso.refl _)
  obtain ⟨s₂, hs₂, ⟨R₂⟩⟩ := R'.transfer hI (Iso.refl _)
  obtain ⟨σ, hσ⟩ := R₁.exists_g_eq_sub R₂
  have h0 : cls hI (Iso.refl _) (s₁ - s₂) = 0 := (cls_eq_zero_iff hI _).2 ⟨σ, hσ⟩
  rw [cls_sub, sub_eq_zero, hs₁, hs₂] at h0
  exact h0

theorem cls_eq_zero_iff_section :
    cls hS e s = 0 ↔ ∃ σ : U.left ⟶ P.E, σ ≫ P.p = 𝟙 U.left := by
  rw [cls_eq_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨t, ht, -⟩ := R.exists_pt hS (𝟙 U) x (by rw [hx, op_id, CategoryTheory.Functor.map_id]; rfl)
    exact ⟨t.left, congrArg (fun k ↦ k.left) ht⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨R.pt (homE (𝟙 U) σ hσ), ?_⟩
    rw [R.g_pt, homE_projE, op_id, CategoryTheory.Functor.map_id]
    rfl

end Real

end WeilConjectures.P1Proper.TorsorClass


