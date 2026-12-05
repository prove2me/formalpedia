-- Prove2me | Definitions.hex_41.hex_38.Def_WeilConjectures_Etale_ProLimitCartanHeavy1
-- name    : WeilConjectures_Etale_ProLimitCartanHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:16.454079+00:00
-- url     : https://prove2.me/theorems/4138b324-e0ed-5aa7-a958-f910baac3742
-- title:
--   Cartan data for the étale site of a limit
-- statement:
--   Every covering sieve of a descended object is refined by a family in `descCov` (`descCov_refines`), so descended objects and these families form Cartan data on $(X_\infty)_{ét}$ (`cartanData`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 10.9 (tag 03F9): vanishing of higher Čech cohomology on a cofinal system of coverings implies vanishing of cohomology, p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_25.hex_5c.Thm_WeilConjectures_Etale_Cech_cechAcyclic_comp_iso_iff
import Theorems.hex_78.hex_9c.Thm_WeilConjectures_Etale_Cech_cechAcyclic_iff_of_bijective
import Theorems.hex_b9.hex_c8.Thm_WeilConjectures_Etale_ProLim_cechAcyclic_lan
import Theorems.hex_71.hex_58.Thm_WeilConjectures_Etale_ProLim_exists_common_stage
import Definitions.hex_a2.hex_0c.Def_WeilConjectures_Etale_ProLimitSectionsHeavy2
import Definitions.hex_02.hex_51.Def_WeilConjectures_Etale_ProLimitCartan

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cartan data for the étale site of a limit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)

section Rebase

variable {i m : I} (b : m ⟶ i) (V : (E.obj i).left.Etale)

variable {k : I} {a : k ⟶ i} {V' : (E.obj k).left.Etale} (d : DescHom a V' V) (b' : m ⟶ k)
  (h : b' ≫ a = b)

end Rebase

section CartanSec

open Cech

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

include hc hp in

theorem descCov_refines (U : c.pt.Etale) (hU : U ∈ descB c) (S : Sieve U)
    (hS : S ∈ Scheme.smallEtaleTopology c.pt U) : ∃ 𝒰 ∈ descCov p U, ∀ i, S (𝒰.π i) := by
  obtain ⟨i, V, ⟨hV₁, hV₂⟩, rfl⟩ := hU
  obtain ⟨ι, _, k, a, V', hV', d, hdS, hsurj⟩ := exists_desc_refinement hc i V hS
  obtain ⟨m, b, b', hb'⟩ := exists_common_stage k a (Over.mk (𝟙 i))
  have h : ∀ α, b' α ≫ a α = b := fun α ↦ (hb' α).trans (Category.comp_id b)
  let 𝒱 : Family.{u + 1} (rebase b V) :=
    ⟨ULift.{u + 1} ι, fun α ↦ rebase (b' α.down) (V' α.down),
      fun α ↦ rebaseDesc b V (d α.down) (b' α.down) (h α.down)⟩
  let Φ := smallEtaleBaseChange (c.π.app m)
  let 𝒰 := compFam (mapFam Φ 𝒱) (rebaseIso (c := c) b V)
  have hπ : ∀ α : 𝒰.ι, 𝒰.π α = (rebaseIso (c := c) (b' α.down) (V' α.down)).hom ≫
      descLim (c := c) (d α.down) := fun α ↦ rebase_comm b V (d α.down) (b' α.down) (h α.down)
  have hqV : qcqsProp _ (rebase (E := E) b V) := ⟨inferInstance, inferInstance⟩
  have hqV' : ∀ α : 𝒱.ι, qcqsProp _ (𝒱.V α) := fun α ↦ by
    have := hV' α.down
    exact ⟨inferInstance, inferInstance⟩
  have hN : ∀ {n : ℕ} (σ : Fin (n + 1) → 𝒱.ι), qcqsProp _ (nerve 𝒱 σ) := fun σ ↦
    qcqs_widePullback _ _ _ hqV fun _ ↦ hqV' _
  refine ⟨𝒰, ⟨?_, fun n σ ↦ ?_, fun G hG ↦ ?_⟩, fun α ↦ ?_⟩
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨α, y, rfl⟩ := hsurj x
    refine Set.mem_iUnion.2 ⟨ULift.up α, (rebaseIso (c := c) (b' α) (V' α)).inv.left y, ?_⟩
    rw [hπ]
    change ((rebaseIso (c := c) (b' α) (V' α)).inv ≫ (rebaseIso (c := c) (b' α) (V' α)).hom ≫
      descLim (c := c) (d α)).left y = _
    rw [Iso.inv_hom_id_assoc]
  · obtain ⟨h₁, h₂⟩ := hN σ
    exact decomp_of_iso ((nerveMapIso Φ 𝒱 σ) ≪≫ compNerveIso (mapFam Φ 𝒱) _ σ)
      ⟨m, nerve 𝒱 σ, hN σ, rfl⟩
  · refine (cechAcyclic_comp_iso_iff (mapFam Φ 𝒱) _ _).mpr ?_
    refine (cechAcyclic_map_iff Φ 𝒱 _).mp ?_
    refine (cechAcyclic_iff_of_bijective 𝒱 (Functor.whiskerLeft Φ.op (toSh p G))
      (fun σ ↦ ?_)).mp (cechAcyclic_lan hc p hp m 𝒱 hqV hqV' G)
    obtain ⟨h₁, h₂⟩ := hN σ
    exact bijective_toSheafify hc p hp G m (nerve 𝒱 σ)
  · rw [hπ]
    exact S.downward_closed (hdS α.down) _

include hc hp in

/-- Cartan data on the étale site of the limit given by descended objects and their coverings. -/
def cartanData : CartanData (Scheme.smallEtaleTopology c.pt) where
  𝔅 := descB c
  Cov := descCov p
  covering _ _ _ h := h.1
  refines U hU S hS := descCov_refines hc p hp U hU S hS
  nerve_decomp _ _ _ h n σ := h.2.1 n σ

end CartanSec

end WeilConjectures.Etale.ProLim


