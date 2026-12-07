-- Prove2me | solution 2 for GlobalTheory.WachRoots.frame_at_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:12:24.271887+00:00
-- url     : https://prove2.me/submissions/4fbb0a7b-6f8c-431e-bfde-097fdb588098

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
import Theorems.hex_4f.hex_3c.Thm_GlobalTheory_WachRoots_matrices_at
import Theorems.hex_3a.hex_f4.Thm_GlobalTheory_WachRoots_exists_lines
import Theorems.hex_1a.hex_61.Thm_GlobalTheory_WachRoots_lev_eq_exp
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_6c.hex_73.Thm_GlobalTheory_LevelCompare_coeffForm_iff_latticeAtLevels
import Theorems.hex_36.hex_30.Thm_GlobalTheory_NL_LatLevel_lattice_at_level
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open NumberField Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing
set_option maxHeartbeats 1000000
namespace GlobalTheory.WachRoots
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (n : ℕ) (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Fin n → ℤ) (γ : ((HW l).W K 1 LL hA.2.2).Gam) (b : Module.Basis (Fin n) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) ↥(((HW l).W K 1 LL hA.2.2).N T)) (N : Lat (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) n ↥(OL LL)) (u c : ℤ_[l]) (ζ : ↥(OL LL)) (jj : PowerSeries ↥(OL LL) →+* PowerSeries ↥LL.1), GlobalTheory.AdmLoc.CrysWith ((D.loc l).PD K) ((HW l).W K 1 LL hA.2.2).emb T.ρ (fun i => Finset.univ.val.map (U i)) → (∀ i a, 0 ≤ U i a) → IsFrame ((HW l).W K 1 LL hA.2.2) T γ b N → (((HW l).W K 1 LL hA.2.2).χΓ γ : ↥(OL LL)) = algebraMap ℤ_[l] ↥(OL LL) u → u = 1 + (l : ℤ_[l]) * c → IsPrimitiveRoot ζ l → IsExpAt (OL LL).val.toRingHom ζ jj → ∀ i, ∃ G H : (Mx (PowerSeries ↥LL.1) n n)ˣ, (N.P i).map (fun y => jj (inc l ↥(OL LL) y)) = (G : Mx (PowerSeries ↥LL.1) n n) * Matrix.diagonal (fun a => (X : PowerSeries ↥LL.1) ^ (U i a).toNat) * (H : Mx (PowerSeries ↥LL.1) n n) ∧ ((1 + (X : PowerSeries ↥(OL LL)) • N.D i).map (fun y => jj (inc l ↥(OL LL) y))) * ((G : Mx (PowerSeries ↥LL.1) n n) * Matrix.diagonal (fun a => (X : PowerSeries ↥LL.1) ^ (U i a).toNat)).map (rescale ((OL LL).val.toRingHom (algebraMap ℤ_[l] ↥(OL LL) u))) = (G : Mx (PowerSeries ↥LL.1) n n) * Matrix.diagonal (fun a => (X : PowerSeries ↥LL.1) ^ (U i a).toNat) := by
  intro D HW F Cm l _ K LL hA T n U γ b N u c ζ jj hc hU hfr hχ hu hζ hj i
  haveI : CharZero ↥LL.1 := algebraRat.charZero _
  have hζ' : IsPrimitiveRoot (ζ : ↥LL.1) l := hζ.map_of_injective (f := (OL LL).val) Subtype.val_injective
  obtain ⟨d, hd, hS, hS'⟩ := exists_lines (D.locT l)
    ((LevelCompare.coeffForm_iff_latticeAtLevels D HW F Cm).1 (GlobalTheory.NL.LatLevel.lattice_at_level D HW F Cm) l)
    hA T U hc i ζ hζ'
  have hv : ((1 : ℕ) : WithTop ℚ) ≤ (D.loc l).v LL (algebraMap ↥(OL LL) ↥LL.1
      (((HW l).W K 1 LL hA.2.2).χΓ γ : ↥(OL LL)) - ((1 : ℕ) : ↥LL.1)) := by
    have h0 : 0 ≤ (D.loc l).v LL (algebraMap ↥(OL LL) ↥LL.1 (algebraMap ℤ_[l] ↥(OL LL) c)) :=
      ((D.loc l).v_O LL _).2 (algebraMap ℤ_[l] ↥(OL LL) c).2
    rw [hχ, hu, map_add, map_add, map_one, map_one, Nat.cast_one, Nat.cast_one, add_sub_cancel_left, map_mul, map_mul,
      map_natCast, map_natCast, AddValuation.map_mul, (D.loc l).v_l]
    exact le_add_of_nonneg_right h0
  obtain ⟨G, H, h1, h2⟩ := matrices_at ((HW l).W K 1 LL hA.2.2) T i (ζ : ↥LL.1) b (U i) (hU i) d hd
    (by rwa [(D.loc l).PD_p, (HW l).W_s, pow_one]) hS hS' γ
    (Matrix.of fun m k i => inc l ↥(OL LL) (N.P i m k))
    (Matrix.of fun m k i => inc l ↥(OL LL) ((1 + (X : (↥(OL LL))⟦X⟧) • N.D i) m k)) hfr.2.1 hfr.2.2.1
    (algebraMap ↥(OL LL) ↥LL.1 (((HW l).W K 1 LL hA.2.2).χΓ γ : ↥(OL LL)))
    ((((HW l).W K 1 LL hA.2.2).χΓ γ).isUnit.map _).ne_zero fun x k => by
      have h1 := ((Cm l).C K 1 LL hA.2.2).tie.levB_Γ T hc.1 γ i ζ ζ 1 1
        (by rwa [(D.loc l).PD_p, pow_one]) hv (pow_one _).symm x (((HW l).W K 1 LL hA.2.2).N_Γ T γ x x.2) k
      have h2 := ((Cm l).C K 1 LL hA.2.2).tie.levN_eq T i ζ ⟨_, ((HW l).W K 1 LL hA.2.2).N_Γ T γ x x.2⟩ k
      have h3 := ((Cm l).C K 1 LL hA.2.2).tie.levN_eq T i ζ x k
      exact h2.trans (((congrArg _ h1).trans (LinearMap.map_smul _ _ _)).trans (congrArg _ h3.symm))
  have key := lev_eq_exp ((HW l).W K 1 LL hA.2.2) i ζ hζ' jj hj
  rw [hχ] at h2
  refine ⟨G, H, Eq.trans ?_ h1, Eq.trans (congrArg₂ (· * ·) ?_ rfl) h2⟩
  · ext1 m k
    exact (key fun i => inc l ↥(OL LL) (N.P i m k)).symm
  · ext1 m k
    exact (key fun i => inc l ↥(OL LL) ((1 + (X : (↥(OL LL))⟦X⟧) • N.D i) m k)).symm
end GlobalTheory.WachRoots
