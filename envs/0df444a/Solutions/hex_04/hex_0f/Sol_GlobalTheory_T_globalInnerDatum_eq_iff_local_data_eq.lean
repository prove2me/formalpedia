-- Prove2me | solution 1 for GlobalTheory.T.globalInnerDatum_eq_iff_local_data_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:18:38.9489+00:00
-- url     : https://prove2.me/submissions/93f4ed34-3882-4d0f-ab44-eb9fb27379b9

import Mathlib
import Definitions.hex_79.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalInnerDatumEqIffLocalDataEq
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalInnerDatumEqIffLocalDataEqStatement
import Theorems.hex_2f.hex_16.Thm_GlobalTheory_FrameProj_localLattice_mono
import Theorems.hex_9b.hex_bd.Thm_GlobalTheory_FrameProj_localLattice_sup
import Theorems.hex_95.hex_a0.Thm_GlobalTheory_T_local_identification_eq_of_global_lattices_eq
import Theorems.hex_39.hex_65.Thm_GlobalTheory_Unfold_InnerDict_datum_ext
import Theorems.hex_b7.hex_02.Thm_GlobalTheory_Unfold_InnerDict_inner_of_term
import Theorems.hex_90.hex_97.Thm_GlobalTheory_Unfold_InnerDict_lsub_eq_of_lset_eq
import Theorems.hex_89.hex_e2.Thm_GlobalTheory_Unfold_InnerLoc_X_le_perp
import Theorems.hex_1a.hex_5b.Thm_GlobalTheory_Unfold_InnerLoc_bcP_mem_X
import Theorems.hex_f2.hex_fc.Thm_GlobalTheory_Unfold_InnerLoc_lrep_le_lsub
import Theorems.hex_6d.hex_07.Thm_GlobalTheory_Unfold_InnerLoc_mem_localLattice_lrep
import Theorems.hex_06.hex_3a.Thm_GlobalTheory_Unfold_IotaGlob_X_le_orth
import Theorems.hex_3f.hex_2b.Thm_GlobalTheory_Unfold_IotaGlob_X_le_span
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_Unfold_IotaGlob_baseChangeAtPlace_sub_mem_of_three_mem
import Theorems.hex_04.hex_6a.Thm_GlobalTheory_Unfold_IotaGlob_baseChange_mem_perp
import Theorems.hex_ab.hex_ff.Thm_GlobalTheory_Unfold_IotaGlob_baseChange_natCast_smul
import Theorems.hex_0c.hex_ad.Thm_GlobalTheory_Unfold_IotaGlob_bcP_mem_X
import Theorems.hex_35.hex_af.Thm_GlobalTheory_Unfold_IotaGlob_gS_split
import Theorems.hex_60.hex_6f.Thm_GlobalTheory_Unfold_IotaGlob_gS_unit
import Theorems.hex_62.hex_ce.Thm_GlobalTheory_Unfold_IotaGlob_gsmul_mem
import Theorems.hex_ad.hex_48.Thm_GlobalTheory_Unfold_IotaGlob_lrep_mem_lsub
import Theorems.hex_7c.hex_87.Thm_GlobalTheory_Unfold_IotaGlob_mem_iff_loc
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_Unfold_IotaGlob_mem_localLattice_inf_of_mem_span
import Theorems.hex_a6.hex_fd.Thm_GlobalTheory_Unfold_IotaGlob_mem_of_baseChangeAtPlace_split_difference_mem
import Theorems.hex_f3.hex_b2.Thm_GlobalTheory_Unfold_IotaGlob_mem_of_baseChangeAtPlace_split_negSum_mem
import Theorems.hex_84.hex_84.Thm_GlobalTheory_Unfold_IotaGlob_ngx_lattice
import Theorems.hex_59.hex_19.Thm_GlobalTheory_Unfold_IotaGlob_of_mem_iota2
import Theorems.hex_f3.hex_de.Thm_GlobalTheory_Unfold_IotaGlob_smulLat_le_g
import Theorems.hex_95.hex_ec.Thm_GlobalTheory_Unfold_IotaGlob_smulLat_mem
import Theorems.hex_38.hex_08.Thm_GlobalTheory_Unfold_IotaGlob_smul_mem_latP
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unfold.IotaGlob
variable {D : D7}
set_option maxHeartbeats 1000000
theorem graph_sub (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (Tn T'n : ℕ)
    (F : LFlag (VS D) D.R.rS (Tn : D.host.E)) (F' : LFlag (VS D) D.R.rS (T'n : D.host.E))
    (hB : Based Z FP Tn T'n F F') (Λ₁ Λ₂ : LV D)
    (h₂ : Submodule.IsLattice D.host.E Λ₂) (hL : Lsub Λ₁ F = Lsub Λ₂ F) (hL' : Lsub Λ₁ F' = Lsub Λ₂ F')
    (hI : ∀ (p : PlF D) (g : Loc.SplitG (Z.M p).L), (Z.M p).split = some g →
      (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ₁, (FP p).A.f, (FP p).B.f, (FP p).A.T, (FP p).B.T⟩ =
      (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ₂, (FP p).A.f, (FP p).B.f, (FP p).A.T, (FP p).B.T⟩) :
    (gdat F F' Λ₁).2.2 ⊆ (gdat F F' Λ₂).2.2 := by
  rintro ⟨p₁, p₂⟩ ⟨l', hl', l, hl, hp₁, hp₂, hll⟩
  obtain ⟨l₂, hl₂, t, ht, rfl⟩ := Submodule.mem_sup.1 (Submodule.mem_inf.1 (hL ▸ lrep_mem_lsub hl)).1
  obtain ⟨l'₂, hl'₂, t', ht', rfl⟩ := Submodule.mem_sup.1 (Submodule.mem_inf.1 (hL' ▸ lrep_mem_lsub hl')).1
  refine ⟨l'₂, hl'₂, l₂, hl₂, ?_, ?_, ?_⟩
  · have e : p₁ - l'₂ = (p₁ - (l'₂ + t')) + t' := by abel
    rw [e]; exact add_mem hp₁ ht'
  · have e : p₂ - l₂ = (p₂ - (l₂ + t)) + t := by abel
    rw [e]; exact add_mem hp₂ ht
  · rw [mem_iff_loc Z _ (ngx_lattice F F' Λ₂ h₂)]
    intro p
    have hΛl₂ : l₂ ∈ Λ₂ := (Submodule.mem_inf.1 hl₂).1
    have hΛl'₂ : l'₂ ∈ Λ₂ := (Submodule.mem_inf.1 hl'₂).1
    have hw : baseChange₂ D p (l₂ - l'₂) ∈ lattice₂ D Z.M p Λ₂ := Submodule.subset_span ⟨_, sub_mem hΛl₂ hΛl'₂, rfl⟩
    have hgle : lattice₂ D Z.M p (Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ₂) ≤
        lattice₂ D Z.M p (NgX Λ₂ (gS D) F F') :=
      GlobalTheory.FrameProj.localLattice_mono Z p (le_sup_left.trans le_sup_left)
    cases hs : (Z.M p).split with
    | none =>
      obtain ⟨u, hu, hug⟩ := gS_unit D Z p hs
      have e : baseChange₂ D p (l₂ - l'₂) = ((gS D : ℕ) : (D.s.atP p).Ep) • (u • baseChange₂ D p (l₂ - l'₂)) := by
        rw [smul_smul, mul_comm, hug, one_smul]
      rw [e]
      exact hgle (gsmul_mem Z p Λ₂ (smul_mem_latP Z p Λ₂ hu hw))
    | some g =>
      obtain ⟨u, hu, v, hv, hg, huv⟩ := gS_split D Z p g hs
      obtain ⟨ab, hab, ξ', hξ', habξ⟩ := Submodule.mem_sup.1 hll
      obtain ⟨a, ha, ξ, hξ, haξ⟩ := Submodule.mem_sup.1 hab
      rw [Submodule.ideal_span_singleton_smul] at ha
      obtain ⟨lam, hlam, hlamE⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ha
      have hA := (hB p).1
      have hBf := (hB p).2.1
      have hlΛ : l₂ + t ∈ Λ₁ := (Submodule.mem_inf.1 hl).1
      have hl'Λ : l'₂ + t' ∈ Λ₁ := (Submodule.mem_inf.1 hl').1
      have hξΛ : ξ ∈ Λ₁ := (Submodule.mem_inf.1 hξ).1
      have hξ'Λ : ξ' ∈ Λ₁ := (Submodule.mem_inf.1 hξ').1
      have hξX : ξ ∈ Xsp F := (Submodule.mem_inf.1 hξ).2
      have hξ'X : ξ' ∈ Xsp F' := (Submodule.mem_inf.1 hξ').2
      have hxO : l₂ + t - ξ ∈ orth (VS D) (Xsp F) := sub_mem (Submodule.mem_inf.1 hl).2 (X_le_orth F hξX)
      have hx'O : l'₂ + t' + ξ' ∈ orth (VS D) (Xsp F') := add_mem (Submodule.mem_inf.1 hl').2 (X_le_orth F' hξ'X)
      have hxP := baseChange_mem_perp Z p F hA hxO
      have hx'P := baseChange_mem_perp Z p F' hBf hx'O
      have hxΛ : baseChange₂ D p (l₂ + t - ξ) ∈ lattice₂ D Z.M p Λ₁ := Submodule.subset_span ⟨_, sub_mem hlΛ hξΛ, rfl⟩
      have hx'Λ : baseChange₂ D p (l'₂ + t' + ξ') ∈ lattice₂ D Z.M p Λ₁ := Submodule.subset_span ⟨_, add_mem hl'Λ hξ'Λ, rfl⟩
      have hxx : baseChange₂ D p (l₂ + t - ξ) - baseChange₂ D p (l'₂ + t' + ξ') ∈ (locH Z p).smulLat
          (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp)) (lattice₂ D Z.M p Λ₁) := by
        have e1 : l₂ + t - ξ - (l'₂ + t' + ξ') = a := by
          have : l₂ + t - ξ - (l'₂ + t' + ξ') = (l₂ + t - (l'₂ + t')) - ξ - ξ' := by abel
          rw [this, ← habξ, ← haξ]; abel
        rw [← map_sub, e1, ← hlamE, baseChange_natCast_smul, hg, mul_comm, mul_smul]
        exact smulLat_mem Z p _ _ _ (smul_mem_latP Z p Λ₁ hu (Submodule.subset_span ⟨lam, hlam, rfl⟩))
      have hm1 := of_mem_iota2 Z p g (lattice₂ D Z.M p Λ₁) (lattice₂ D Z.M p Λ₂)
        (FP p).A.f (FP p).B.f (FP p).A.T (FP p).B.T _ _ hx'P hxP (hI p g hs) hx'Λ hxΛ hxx
      clear hI
      obtain ⟨y', y, hy'Λ, hyΛ, hyy, hx'y', hxy⟩ := hm1
      have hd1 : baseChange₂ D p l₂ - y ∈ lattice₂ D Z.M p Λ₂ := sub_mem (Submodule.subset_span ⟨l₂, hΛl₂, rfl⟩) hyΛ
      have hd2 := X_le_span Z p F hA (add_mem (bcP_mem_X Z p F hA (sub_mem hξX ht)) hxy)
      have hd : baseChange₂ D p l₂ - y ∈ lattice₂ D Z.M p (XLam Λ₂ F) :=
        mem_localLattice_inf_of_mem_span D Z p (Xsp F) Λ₂ h₂ _ hd1 (mem_of_baseChangeAtPlace_split_difference_mem p l₂ t ξ y _ hd2)
      have hd1' : baseChange₂ D p l'₂ - y' ∈ lattice₂ D Z.M p Λ₂ := sub_mem (Submodule.subset_span ⟨l'₂, hΛl'₂, rfl⟩) hy'Λ
      have hd2' := X_le_span Z p F' hBf (add_mem (bcP_mem_X Z p F' hBf (neg_mem (add_mem hξ'X ht'))) hx'y')
      have hd' : baseChange₂ D p l'₂ - y' ∈ lattice₂ D Z.M p (XLam Λ₂ F') :=
        mem_localLattice_inf_of_mem_span D Z p (Xsp F') Λ₂ h₂ _ hd1' (mem_of_baseChangeAtPlace_split_negSum_mem p l'₂ t' ξ' y' _ hd2')
      exact baseChangeAtPlace_sub_mem_of_three_mem Z p l₂ l'₂ y y' _ (GlobalTheory.FrameProj.localLattice_mono Z p (le_sup_right.trans le_sup_left) hd)
        (GlobalTheory.FrameProj.localLattice_mono Z p le_sup_right hd') (hgle (smulLat_le_g Z p _ u v hv hg huv Λ₂ _ hyy))
end GlobalTheory.Unfold.IotaGlob
end
section
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unfold.IotaGlob
variable {D : D7}
theorem graph_eq_of_local_iota : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (Tn T'n : ℕ) (F : LFlag (VS D) D.R.rS (Tn : D.host.E)) (F' : LFlag (VS D) D.R.rS (T'n : D.host.E)), Based Z FP Tn T'n F F' → ∀ Λ₁ Λ₂ : LV D, Submodule.IsLattice D.host.E Λ₁ → Submodule.IsLattice D.host.E Λ₂ → Lsub Λ₁ F = Lsub Λ₂ F → Lsub Λ₁ F' = Lsub Λ₂ F' → (∀ (p : PlF D) (g : Loc.SplitG (Z.M p).L), (Z.M p).split = some g → (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ₁, (FP p).A.f, (FP p).B.f, (FP p).A.T, (FP p).B.T⟩ = (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ₂, (FP p).A.f, (FP p).B.f, (FP p).A.T, (FP p).B.T⟩) → (gdat F F' Λ₁).2.2 = (gdat F F' Λ₂).2.2 := by
  intro D Z FP Tn T'n F F' hB Λ₁ Λ₂ h₁ h₂ hL hL' hI
  exact Set.Subset.antisymm (graph_sub Z FP Tn T'n F F' hB Λ₁ Λ₂ h₂ hL hL' hI)
    (graph_sub Z FP Tn T'n F F' hB Λ₂ Λ₁ h₁ hL.symm hL'.symm fun p g hs => (hI p g hs).symm)
end GlobalTheory.Unfold.IotaGlob
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.global_graph_eq_of_local_iota_agree : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (Tn T'n : ℕ) (F : LFlag (VS D) D.R.rS (Tn : D.host.E)) (F' : LFlag (VS D) D.R.rS (T'n : D.host.E)), Based Z FP Tn T'n F F' → ∀ Λ₁ Λ₂ : LV D, Submodule.IsLattice D.host.E Λ₁ → Submodule.IsLattice D.host.E Λ₂ → Lsub Λ₁ F = Lsub Λ₂ F → Lsub Λ₁ F' = Lsub Λ₂ F' → (∀ (p : PlF D) (g : Loc.SplitG (Z.M p).L), (Z.M p).split = some g → (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ₁, (FP p).A.f, (FP p).B.f, (FP p).A.T, (FP p).B.T⟩ = (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ₂, (FP p).A.f, (FP p).B.f, (FP p).A.T, (FP p).B.T⟩) → (gdat F F' Λ₁).2.2 = (gdat F F' Λ₂).2.2 := by
  first | exact @GlobalTheory.Unfold.IotaGlob.graph_eq_of_local_iota | exact GlobalTheory.Unfold.IotaGlob.graph_eq_of_local_iota | (intros; apply GlobalTheory.Unfold.IotaGlob.graph_eq_of_local_iota <;> assumption)
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unfold.InnerDict
theorem graph_eq_of_iota_eq : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (Tn T'n : ℕ) (F : LFlag (VS D) D.R.rS (Tn : D.host.E)) (F' : LFlag (VS D) D.R.rS (T'n : D.host.E)), Based Z FP Tn T'n F F' → ∀ Λ₁ Λ₂ : LV D, Submodule.IsLattice D.host.E Λ₁ → Submodule.IsLattice D.host.E Λ₂ → Lsub Λ₁ F = Lsub Λ₂ F → Lsub Λ₁ F' = Lsub Λ₂ F' → (∀ (p : PlF D) (g : Loc.SplitG (Z.M p).L), (Z.M p).split = some g → (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ₁, (FP p).A.f, (FP p).B.f, (FP p).A.T, (FP p).B.T⟩ = (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ₂, (FP p).A.f, (FP p).B.f, (FP p).A.T, (FP p).B.T⟩) → (gdat F F' Λ₁).2.2 = (gdat F F' Λ₂).2.2 := GlobalTheory.T.global_graph_eq_of_local_iota_agree
end GlobalTheory.Unfold.InnerDict
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unfold.InnerDict
theorem iota_eq_of_graph_eq : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (Tn T'n : ℕ) (F : LFlag (VS D) D.R.rS (Tn : D.host.E)) (F' : LFlag (VS D) D.R.rS (T'n : D.host.E)), Based Z FP Tn T'n F F' → ∀ Λ₁ Λ₂ : LV D, Submodule.IsLattice D.host.E Λ₁ → Submodule.IsLattice D.host.E Λ₂ → Lsub Λ₁ F = Lsub Λ₂ F → Lsub Λ₁ F' = Lsub Λ₂ F' → (gdat F F' Λ₁).2.2 = (gdat F F' Λ₂).2.2 → ∀ (p : PlF D) (g : Loc.SplitG (Z.M p).L), (Z.M p).split = some g → (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ₁, (FP p).A.f, (FP p).B.f, (FP p).A.T, (FP p).B.T⟩ = (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ₂, (FP p).A.f, (FP p).B.f, (FP p).A.T, (FP p).B.T⟩ := GlobalTheory.T.local_identification_eq_of_global_lattices_eq
end GlobalTheory.Unfold.InnerDict
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Unfold.InnerLoc
variable {D : D7}
section Loc
variable (Z : LocDat D) (p : PlF D)
theorem lset_eq_lsub {T : D.host.E} (G : LFlag (VS D) D.R.rS T) (Fr : LocNG.FrameD (locH Z p) D.R.rS)
    (hf : Fr.f = fun a => frFac Z.δ p a • baseChange₂ D p (frame G a)) (Λ : LV D)
    (hΛ : Submodule.IsLattice D.host.E Λ) :
    (locH Z p).Lset (lattice₂ D Z.M p Λ) Fr.f = (locH Z p).Lset (lattice₂ D Z.M p (Lsub Λ G)) Fr.f := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, GlobalTheory.FrameProj.localLattice_mono Z p (lrep_le_lsub G Λ) (mem_localLattice_lrep Z p G Λ hΛ Fr hf x hx x.2), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have h1 : (x : Vp D p) ∈ lattice₂ D Z.M p (Lrep Λ G) ⊔ lattice₂ D Z.M p (toO (VS D) (Xsp G)) := by
      rw [← GlobalTheory.FrameProj.localLattice_sup]
      exact GlobalTheory.FrameProj.localLattice_mono Z p (by unfold Lsub; exact inf_le_left) hx
    obtain ⟨y, hy, t, ht, hyt⟩ := Submodule.mem_sup.1 h1
    have htX : t ∈ (locH Z p).X Fr.f := by
      have hle : lattice₂ D Z.M p (toO (VS D) (Xsp G)) ≤ ((locH Z p).X Fr.f).restrictScalars (Z.M p).L.O := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨u, hu, rfl⟩
        exact bcP_mem_X Z p G Fr hf u hu
      exact hle ht
    have hyx : y = (x : Vp D p) - t := by rw [← hyt]; abel
    have hyperp : y ∈ (locH Z p).perp ((locH Z p).X Fr.f) := by
      rw [hyx]
      exact Submodule.sub_mem _ x.2 (X_le_perp Z p Fr htX)
    refine ⟨⟨y, hyperp⟩, GlobalTheory.FrameProj.localLattice_mono Z p (by unfold Lrep; exact inf_le_left) hy, ?_⟩
    unfold Loc.HermSp.mkW
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap]
    have e : (((⟨y, hyperp⟩ : ↥((locH Z p).perp ((locH Z p).X Fr.f))) - x :
        ↥((locH Z p).perp ((locH Z p).X Fr.f))) : Vp D p) = -t := by
      rw [Submodule.coe_sub]
      show y - (x : Vp D p) = -t
      rw [hyx]; abel
    rw [Submodule.subtype_apply, e]
    exact Submodule.neg_mem _ htX
end Loc
end GlobalTheory.Unfold.InnerLoc
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Unfold.InnerLoc
variable {D : D7}
theorem lset_eq_of_lsub_eq : ∀ (D : D7) (Z : LocDat D) (p : PlF D) {T : D.host.E} (G : LFlag (VS D) D.R.rS T)
    (Fr : LocNG.FrameD (locH Z p) D.R.rS), Fr.f = (fun a => frFac Z.δ p a • baseChange₂ D p (frame G a)) →
    ∀ Λ₁ Λ₂ : LV D, Submodule.IsLattice D.host.E Λ₁ → Submodule.IsLattice D.host.E Λ₂ → Lsub Λ₁ G = Lsub Λ₂ G →
      (locH Z p).Lset (lattice₂ D Z.M p Λ₁) Fr.f = (locH Z p).Lset (lattice₂ D Z.M p Λ₂) Fr.f := by
  intro D Z p T G Fr hf Λ₁ Λ₂ h₁ h₂ he
  rw [lset_eq_lsub Z p G Fr hf Λ₁ h₁, lset_eq_lsub Z p G Fr hf Λ₂ h₂, he]
end GlobalTheory.Unfold.InnerLoc
end
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.localInnerLattice_eq_of_innerPreimage_eq : ∀ (D : D7) (Z : LocDat D) (p : PlF D) {T : D.host.E} (G : LFlag (VS D) D.R.rS T) (Fr : LocNG.FrameD (locH Z p) D.R.rS), Fr.f = (fun a => frFac Z.δ p a • baseChange₂ D p (frame G a)) → ∀ Λ₁ Λ₂ : LV D, Submodule.IsLattice D.host.E Λ₁ → Submodule.IsLattice D.host.E Λ₂ → Lsub Λ₁ G = Lsub Λ₂ G → (locH Z p).Lset (lattice₂ D Z.M p Λ₁) Fr.f = (locH Z p).Lset (lattice₂ D Z.M p Λ₂) Fr.f := by
  first | exact @GlobalTheory.Unfold.InnerLoc.lset_eq_of_lsub_eq | exact GlobalTheory.Unfold.InnerLoc.lset_eq_of_lsub_eq | (intros; apply GlobalTheory.Unfold.InnerLoc.lset_eq_of_lsub_eq <;> assumption)
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unfold.InnerDict
theorem lset_eq_of_lsub_eq : ∀ (D : D7) (Z : LocDat D) (p : PlF D) {T : D.host.E} (G : LFlag (VS D) D.R.rS T) (Fr : LocNG.FrameD (locH Z p) D.R.rS), Fr.f = (fun a => frFac Z.δ p a • baseChange₂ D p (frame G a)) → ∀ Λ₁ Λ₂ : LV D, Submodule.IsLattice D.host.E Λ₁ → Submodule.IsLattice D.host.E Λ₂ → Lsub Λ₁ G = Lsub Λ₂ G → (locH Z p).Lset (lattice₂ D Z.M p Λ₁) Fr.f = (locH Z p).Lset (lattice₂ D Z.M p Λ₂) Fr.f := GlobalTheory.T.localInnerLattice_eq_of_innerPreimage_eq
end GlobalTheory.Unfold.InnerDict
end
section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unfold.InnerDict
theorem gdat_eq_iff : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS), Based Z FP (Tu D u) (Tu D u') F F' → (∀ p, (FP p).RelG (LocNG.theta (Z.M p))) → ∀ (Λ₁ Λ₂ : LV D) (y₁ y₂ : Dat Z FP), LocOver Λ₁ y₁ → LocOver Λ₂ y₂ → (gdat F F' Λ₁ = gdat F F' Λ₂ ↔ y₁ = y₂) := by
  intro D X Y u u' F F' w _ _ Z FP hB _ Λ₁ Λ₂ y₁ y₂ h₁ h₂
  have hL : ∀ (Λ : LV D) (y : Dat Z FP), LocOver Λ y → ∀ p,
      ((y p).L : Set _) = (locH Z p).Lset (lattice₂ D Z.M p Λ) (FP p).A.f ∧
      ((y p).L' : Set _) = (locH Z p).Lset (lattice₂ D Z.M p Λ) (FP p).B.f ∧
      ∀ g, (Z.M p).split = some g → (y p).io = (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ, (FP p).A.f, (FP p).B.f, (FP p).A.T, (FP p).B.T⟩ := by
    intro Λ y hy p
    obtain ⟨τ, hτ, hlam⟩ := hy.2 p
    have h1 := inner_of_term (locH Z p) D.R.rS (FP p) (y p) τ hτ
    refine ⟨h1.1.trans (congrArg (fun L => (locH Z p).Lset L (FP p).A.f) hlam),
      h1.2.trans (congrArg (fun L => (locH Z p).Lset L (FP p).B.f) hlam), fun g hg => ?_⟩
    have h2 := (hτ.2.2.2.2 g hg).2
    have e4 : ∀ (L : Submodule (Z.M p).L.O (Vp D p)) (a b c e : (D.s.atP p).Fp), L = lattice₂ D Z.M p Λ →
        (locH Z p).iotaGraph g ⟨L, (FP p).A.f, (FP p).B.f, a, b⟩ =
          (locH Z p).iotaGraph g ⟨lattice₂ D Z.M p Λ, (FP p).A.f, (FP p).B.f, c, e⟩ := by
      intro L a b c e hL; subst hL; rfl
    exact h2.symm.trans (e4 _ _ _ _ _ hlam)
  constructor
  · intro hg
    have hF : Lsub Λ₁ F = Lsub Λ₂ F := congrArg (fun t => t.1) hg
    have hF' : Lsub Λ₁ F' = Lsub Λ₂ F' := congrArg (fun t => t.2.1) hg
    have hΓ := congrArg (fun t => t.2.2) hg
    funext p
    apply datum_ext
    · apply SetLike.coe_injective
      exact (hL Λ₁ y₁ h₁ p).1.trans ((lset_eq_of_lsub_eq D Z p F (FP p).A (hB p).1 Λ₁ Λ₂ h₁.1 h₂.1 hF).trans (hL Λ₂ y₂ h₂ p).1.symm)
    · apply SetLike.coe_injective
      exact (hL Λ₁ y₁ h₁ p).2.1.trans ((lset_eq_of_lsub_eq D Z p F' (FP p).B (hB p).2.1 Λ₁ Λ₂ h₁.1 h₂.1 hF').trans (hL Λ₂ y₂ h₂ p).2.1.symm)
    · cases hs : (Z.M p).split with
      | none => exact ((y₁ p).io_L hs).trans ((y₂ p).io_L hs).symm
      | some g =>
        exact ((hL Λ₁ y₁ h₁ p).2.2 g hs).trans ((iota_eq_of_graph_eq D Z FP _ _ F F' hB Λ₁ Λ₂ h₁.1 h₂.1 hF hF' hΓ p g hs).trans
          ((hL Λ₂ y₂ h₂ p).2.2 g hs).symm)
  · intro hy
    subst hy
    have hF : Lsub Λ₁ F = Lsub Λ₂ F :=
      lsub_eq_of_lset_eq D Z F (fun p => (FP p).A) (fun p => (hB p).1) Λ₁ Λ₂ h₁.1 h₂.1
        (fun p => (hL Λ₁ y₁ h₁ p).1.symm.trans (hL Λ₂ y₁ h₂ p).1)
    have hF' : Lsub Λ₁ F' = Lsub Λ₂ F' :=
      lsub_eq_of_lset_eq D Z F' (fun p => (FP p).B) (fun p => (hB p).2.1) Λ₁ Λ₂ h₁.1 h₂.1
        (fun p => (hL Λ₁ y₁ h₁ p).2.1.symm.trans (hL Λ₂ y₁ h₂ p).2.1)
    have hΓ := graph_eq_of_iota_eq D Z FP _ _ F F' hB Λ₁ Λ₂ h₁.1 h₂.1 hF hF'
      (fun p g hs => ((hL Λ₁ y₁ h₁ p).2.2 g hs).symm.trans ((hL Λ₂ y₁ h₂ p).2.2 g hs))
    exact Prod.ext hF (Prod.ext hF' hΓ)
end GlobalTheory.Unfold.InnerDict
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS), Based Z FP (Tu D u) (Tu D u') F F' → (∀ p, (FP p).RelG (LocNG.theta (Z.M p))) → ∀ (Λ₁ Λ₂ : LV D) (y₁ y₂ : Dat Z FP), LocOver Λ₁ y₁ → LocOver Λ₂ y₂ → (gdat F F' Λ₁ = gdat F F' Λ₂ ↔ y₁ = y₂) := by
  first | exact @GlobalTheory.Unfold.InnerDict.gdat_eq_iff | exact GlobalTheory.Unfold.InnerDict.gdat_eq_iff | (intros; apply GlobalTheory.Unfold.InnerDict.gdat_eq_iff <;> assumption)
