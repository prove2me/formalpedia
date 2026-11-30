-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.eig_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:38:07.133928+00:00
-- url     : https://prove2.me/submissions/17b89061-f49c-42ec-8e52-362c9112d398

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitActionStatement
import Definitions.hex_43.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_LieValAtBase
import Definitions.hex_92.hex_58.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EigFrob
import Definitions.hex_1d.hex_80.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiEigVal
import Theorems.hex_9a.hex_f7.Thm_PositivityTheory_HtPt_Ci_span_values
import Theorems.hex_d1.hex_90.Thm_PositivityTheory_HtPt_Ci_lieValAt_end
import Theorems.hex_12.hex_66.Thm_PositivityTheory_HtPt_Ci_lieValAt_smul
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_ae.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_isTanAt
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_cf.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_exists_valAt_iff
import Theorems.hex_2d.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_pt_zero
import Theorems.hex_c8.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_valAt_zero
import Theorems.hex_15.hex_6e.Thm_GlobalTheory_T_eigen_projectors_split_action
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_74.hex_6e.Thm_PositivityTheory_HtPt_Ci_mem_eig
import Theorems.hex_31.hex_ed.Thm_PositivityTheory_HtPt_Htat_lie_fin
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {G : Over X} [GrpObj G]
  {V : Type} [AddCommGroup V] [Module Ω V]
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (k K : Type) [Field k] [Field K] [Algebra k K] (z : Spec (CommRingCat.of K) ⟶ X) (G : Over X) [GrpObj G] [IsCommMonObj G] (V : Type) [AddCommGroup V] [Module Ω V] (M : LieModel G ξ V) (Vz : Type) [AddCommGroup Vz] [Module K Vz] (Mz : LieModel G z Vz) (h₀ : genPt ξ ⤳ centre z) (O S : Type) [CommRing O] [Fintype S] (act : O → (G ⟶ G)) (r : O →+* Module.End Ω V) (rz : O →+* Module.End K Vz) (σ : S → (O →+* Ω)) (χ : S → (O →+* k)), IsCptGen ξ → Smooth G.hom → (∀ a, IsMonHom (act a)) → M.IsActOf act r → Mz.IsActOf act rz → IsSplit χ → (∀ s a, ValAt ξ z (σ s a) (algebraMap k K (χ s a))) → M.lat ⟨centre z, h₀⟩ = ⨆ s, M.eigLat r (σ s) ⟨centre z, h₀⟩ → ∀ s, Submodule.span K {v | ∃ e ∈ M.eigLat r (σ s) ⟨centre z, h₀⟩, M.ValAt z e (Mz.pt v)} = eigSp rz ((algebraMap k K).comp (χ s)) := by
  intro X Ω _ ξ k K _ _ _ z G _ _ V _ _ M Vz _ _ Mz h₀ O S _ _ act r rz σ χ hξ hs hm hr hrz hχ hσ hlat s
  classical
  have : Module.Finite K Vz := (PositivityTheory.HtPt.Htat.lie_fin X G K z Vz Mz).1
  obtain ⟨e, -, -, he3, -, he5⟩ := GlobalTheory.T.eigen_projectors_split_action K (emptyCurve K) Vz (fun i => i.elim) O k S χ hχ (fun i => i.elim) rz
    ⟨fun i => i.elim, Module.finBasis K Vz, Set.toFinite (α := Empty) _⟩ (fun a i => i.elim)
  obtain ⟨m, c, a, hc, hes⟩ := he5 s
  let U : S → Submodule K Vz := fun s =>
    Submodule.span K {v | ∃ e ∈ M.eigLat r (σ s) ⟨centre z, h₀⟩, M.ValAt z e (Mz.pt v)}
  have hU : ∀ t, U t ≤ eig (fun a => rz a) (fun a => algebraMap k K (χ t a)) := by
    intro t
    refine Submodule.span_le.2 ?_
    rintro v ⟨x, hx, hv⟩
    refine mem_eig.2 fun b => Mz.inj ?_
    have := hm b
    have h1 := lieValAt_end (hr b) hv
    have h2 := lieValAt_smul hv (hσ t b)
    have h3 : r b x = σ t b • x := (mem_eig (ρ := fun a => r a) (χ := fun a => σ t a)).1 hx.2 b
    rw [h3] at h1
    exact (hrz b v).trans (h1.unique hξ h2)
  have htop : ⨆ t, U t = ⊤ := by
    refine top_le_iff.1 ((span_values hξ hs M z h₀ Mz).symm.le.trans (Submodule.span_le.2 ?_))
    rintro v ⟨x, hx⟩
    obtain ⟨_, hxl⟩ := (M.exists_valAt_iff z x).1 ⟨_, hx⟩
    have key : ∀ x ∈ ⨆ s, M.eigLat r (σ s) ⟨centre z, h₀⟩, ∃ v ∈ ⨆ t, U t, M.ValAt z x (Mz.pt v) := by
      intro x hx
      induction hx using Submodule.iSup_induction' with
      | mem t x hx =>
        obtain ⟨w, hw⟩ := (M.exists_valAt_iff z x).2 ⟨h₀, hx.1⟩
        obtain ⟨v, rfl⟩ := Mz.onto w hw.isTanAt
        exact ⟨v, Submodule.mem_iSup_of_mem t (Submodule.subset_span ⟨x, hx, hw⟩), hw⟩
      | zero => exact ⟨0, zero_mem _, by rw [Mz.pt_zero]; exact M.valAt_zero h₀⟩
      | add x y _ _ hx hy =>
        obtain ⟨v, hv, hv'⟩ := hx
        obtain ⟨w, hw, hw'⟩ := hy
        exact ⟨v + w, add_mem hv hw, by rw [Mz.add]; exact hv'.add hw'⟩
    obtain ⟨v', hv', hv''⟩ := key x (hlat ▸ hxl)
    rw [Mz.inj (hx.unique hξ hv'')]
    exact hv'
  refine le_antisymm (hU s) fun v hv => ?_
  have key : ∀ v ∈ ⨆ t, U t, e s v ∈ U s := by
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem t x hx =>
      have h1 : e s x = algebraMap k K (if t = s then 1 else 0) • x := by
        rw [← hc t, hes, LinearMap.sum_apply, map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.smul_apply, mem_eig.1 (hU t hx) (a j), map_mul, mul_smul]
      rw [h1]
      split_ifs with h
      · subst h; exact Submodule.smul_mem _ _ hx
      · simp
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  have := key v (htop ▸ Submodule.mem_top)
  rwa [he3 s v hv] at this
end PositivityTheory.HtPt.Ci
