-- Prove2me | solution 1 for GlobalTheory.ArcBaseChange.exists_fpts_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:39:27.685463+00:00
-- url     : https://prove2.me/submissions/a2637225-1e09-4663-8114-ca0239d2db11

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange
import Theorems.hex_0f.hex_f0.Thm_GlobalTheory_ArcBaseChange_le_spMap_iff
import Theorems.hex_2e.hex_b6.Thm_GlobalTheory_ArcBaseChange_valR_spMap_field
import Theorems.hex_9a.hex_10.Thm_GlobalTheory_ArcBaseChange_fib_fst
import Theorems.hex_de.hex_ed.Thm_GlobalTheory_ArcBaseChange_sval_pullFib
import Theorems.hex_1d.hex_15.Thm_GlobalTheory_ArcBaseChange_hasVal_pullFib
import Theorems.hex_cb.hex_3e.Thm_GlobalTheory_ArcBaseChange_sep_ext
import Theorems.hex_a6.hex_98.Thm_GlobalTheory_ArcBaseChange_span_ext
import Theorems.hex_d5.hex_f8.Thm_GlobalTheory_ArcBaseChange_eq_of_isFShift
import Theorems.hex_39.hex_78.Thm_GlobalTheory_ArcBaseChange_exists_theta_ne_zero
import Theorems.hex_f8.hex_e2.Thm_GlobalTheory_AnArc_FSumShift_eq
import Theorems.hex_73.hex_29.Thm_GlobalTheory_AnArc_exists_FSum_ne_zero
import Theorems.hex_73.hex_12.Thm_GlobalTheory_AnArc_shift_injective
import Theorems.hex_35.hex_4a.Thm_GlobalTheory_AnArc_shift_mem_Theta
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ArcBaseChange
open GlobalTheory.FieldBaseChange GlobalTheory.Points
namespace GlobalTheory.ArcBaseChange
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (S : Scheme.{0}) (A : AnArc (𝓞 E)) (t : SAB H S) (y : Sp ℂ⸨X⸩ ⟶ S) (Φ : GenPts A t y) (F : Type) [Field F] (f : ℂ⸨X⸩ →+* F) (φ : ∀ j, (Σ α : A.X, A.Theta j α) → A.V → F), AnFin A → (∀ (j : ℕ) [NeZero j] i v, φ j i v = f (A.FSum j i.1 i.2 v)) → ∃ Θ : FPts (I := fun j => Σ α : A.X, A.Theta j α) (fun e v => A.actV e v) t (spMap f ≫ y) φ, (∀ v, (Θ.x v).left = spMap f ≫ (Φ.x v).left ∧ ∀ j, ⊤ ≤ (Φ.x v).left ⁻¹ᵁ t.PP.L.U j → Θ.τ v j = f (Φ.τ v j)) ∧ ∀ (k : ℕ) [NeZero k] (ξ : 𝟙_ (Over S) ⟶ t.G) (la : A.La) (ψ : (Σ α : A.X, A.Theta k α) → A.V → ℂ⸨X⸩), Φ.LevelPt k (toUnit _ ≫ ξ) la → (∀ i z, IsFShift A k i.1 i.2 la z (ψ i z)) → Θ.Lev k (toUnit _ ≫ ξ) (fun i z => f (ψ i z)) := by
  intro E _ _ _ H _ S A t y Φ F _ f φ hA hφ
  let _ : Algebra ℂ⸨X⸩ F := f.toAlgebra
  have hc : ∀ v j, ⊤ ≤ (toSmall y f ≫ Φ.x v).left ⁻¹ᵁ t.PP.L.U j → ⊤ ≤ (Φ.x v).left ⁻¹ᵁ t.PP.L.U j :=
    fun v j => (le_spMap_iff f (Φ.x v).left _).1
  let Θ : FPts (I := fun j => Σ α : A.X, A.Theta j α) (fun e v => A.actV e v) t (spMap f ≫ y) φ :=
    { x := fun v => toSmall y f ≫ Φ.x v
      add := fun v v' => by rw [Φ.add, MonObj.comp_mul]
      lin := fun e v => by rw [Φ.lin, Category.assoc]
      τ := fun v j => f (Φ.τ v j)
      frm := fun v => ⟨fun j hj => ((Φ.frm v).1 j (hc v j hj)).map f, fun j j' hj => by
        beta_reduce
        rw [(Φ.frm v).2 j j' ((le_spMap_iff f (Φ.x v).left _).1 hj), map_mul, ← valR_spMap_field]
        rfl⟩
      rig := fun j hj => by rw [Φ.rig j (hc 0 j hj), valR_spMap_field]
      sig := fun j i => pullFib f t.PP.L j (Φ.sig j i.1 i.2)
      val := fun j hj i v => by
        have : NeZero j := ⟨by omega⟩
        rw [hφ]
        exact hasVal_pullFib f (Φ.val j i.1 i.2 i.2.2 v)
      span := fun j hj s => by
        have : NeZero j := ⟨by omega⟩
        simp only [hφ]
        refine span_ext t.semi t.PP.isLB Φ.x Φ.τ (fun (i : Σ α : A.X, A.Theta j α) v => A.FSum j i.1 i.2 v)
          (fun s => ?_) s
        obtain ⟨g, ⟨n, r, α, th, h₁, h₂⟩, hg⟩ := Φ.span j s
        exact ⟨n, r, fun a => ⟨α a, th a, (h₁ a).2⟩, fun v => h₂ v ▸ hg v⟩
      sep := fun j hj s hs => by
        have : NeZero j := ⟨by omega⟩
        exact sep_ext t.semi t.PP.isLB Φ.x Φ.τ _ (Φ.sep j) s hs }
  refine ⟨Θ, fun v => ⟨rfl, fun _ _ => rfl⟩, fun k _ ξ la ψ hp hψ => ?_⟩
  have hξ : toUnit (Over.mk (spMap f ≫ y)) ≫ ξ = toSmall y f ≫ toUnit _ ≫ ξ := by
    rw [← Category.assoc, comp_toUnit]
  refine ⟨?_, ?_, fun i i' z j hj => ?_⟩
  · rw [hξ, ← MonObj.comp_pow, hp.1, MonObj.comp_one]
  · obtain ⟨th, hth, h0⟩ := exists_theta_ne_zero A hA k
    refine ⟨NeZero.ne k, ⟨0, th, hth⟩, ⟨0 + la.y, _, A.shift_mem_Theta hth la⟩, fun z hz => ?_, ?_⟩
    · rw [hφ, map_ne_zero] at hz
      rw [map_ne_zero, eq_of_isFShift A k _ _ la z _ (hψ _ z),
        A.FSumShift_eq k la (Int.mul_ediv_cancel' (hp.dvd _)).symm]
      exact mul_ne_zero (HahnSeries.single_ne_zero (Complex.exp_ne_zero _)) hz
    · obtain ⟨z, hz⟩ := A.exists_FSum_ne_zero k (0 + la.y) (th := A.shift k la 0 th)
        fun h => h0 (A.shift_injective k la 0 (h.trans (map_zero _).symm))
      exact ⟨z, by rw [hφ, map_ne_zero]; exact hz⟩
  · have e : Θ.x z * (toUnit (Over.mk (spMap f ≫ y)) ≫ ξ) = toSmall y f ≫ (Φ.x z * (toUnit _ ≫ ξ)) := by
      rw [hξ, MonObj.comp_mul]
    rw [e] at hj ⊢
    have hj' : ⊤ ≤ (fib (toSmall y f ≫ (Φ.x z * (toUnit _ ≫ ξ))) ≫ pullback.fst _ _) ⁻¹ᵁ t.PP.L.U j := by
      rw [fib_fst]; exact hj
    have := congrArg f (hp.2.2 i.1 i'.1 i.2 i.2.2 i'.2 i'.2.2 z _ _ j (hψ i z) (hψ i' z)
      ((le_spMap_iff f _ _).1 hj))
    rw [map_mul, map_mul, ← sval_pullFib f _ _ j hj', ← sval_pullFib f _ _ j hj'] at this
    exact this
end GlobalTheory.ArcBaseChange
