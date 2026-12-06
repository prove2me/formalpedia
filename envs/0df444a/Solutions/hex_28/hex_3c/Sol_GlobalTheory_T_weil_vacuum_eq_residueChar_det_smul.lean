-- Prove2me | solution 1 for GlobalTheory.T.weil_vacuum_eq_residueChar_det_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:59:13.917634+00:00
-- url     : https://prove2.me/submissions/9f1dcd75-92ec-4a7f-98f4-fef8a9c01866

import Mathlib
import Definitions.hex_7b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilVacuumEqResidueCharDetSmul
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_55.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilVacuumEqResidueCharDetSmulStatement
import Theorems.hex_14.hex_21.Thm_GlobalTheory_AdelicLatMove_actO_actO_inv
import Theorems.hex_67.hex_b5.Thm_GlobalTheory_FinWeilO_exists_half_of_nonSplit
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_SplitScalar_infPart_splitIdem
import Theorems.hex_12.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_zero
import Theorems.hex_bd.hex_bf.Thm_GlobalTheory_SplitScalar_om_vacuum_eq_splitFac_smul_sum
import Theorems.hex_82.hex_12.Thm_GlobalTheory_T_mem_completedHomLattice_iff_frameStabiliser_action
import Theorems.hex_48.hex_a9.Thm_GlobalTheory_VacLoc_eq_one_of_detAt_zero
import Theorems.hex_cc.hex_62.Thm_GlobalTheory_VacLoc_exists_adapted
import Theorems.hex_33.hex_5d.Thm_GlobalTheory_VacLoc_exists_detAt
import Theorems.hex_4d.hex_3c.Thm_GlobalTheory_VacLoc_latO_le
import Theorems.hex_d4.hex_ec.Thm_GlobalTheory_VacLoc_place_smul_latO
import Theorems.hex_25.hex_eb.Thm_GlobalTheory_VacLoc_split_cases
import Theorems.hex_ef.hex_24.Thm_GlobalTheory_VacLoc_unramAt_of_tame
import Theorems.hex_18.hex_b1.Thm_GlobalTheory_VacLoc_vacScal_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VacLoc
variable {D : D7}
theorem om_vacuum_eq_vacScal_smul : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (θ : InfFam D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)) (e : AE D) (P : Finset (Pl D.host.E)) (cS cT : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (f : WO S T → ℂ), IsWeilDatumO ψ S T χS χT om → IsInfFam θ → S.SigOK → T.SigOK → (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → IsSelfDualC S ΛS → IsSelfDualC T ΛT → IsFrame βS ΛS → IsFrame βT ΛT → IsIdemSum e P → TameOn χS e P cS → TameOn χT e P cT → (∀ v ε, NonSplitAt D v ε → UnramAt ε χS → UnramAt ε χT → FixesVacAt ψ S T ΛS ΛT om v ε) → IsVacO ψ θ S T sS sT ΛS ΛT f → ∀ g ∈ GfC S, ∀ h ∈ GfC T, finE S g ∈ St βS → finE T h ∈ St βT → ∀ v ε, IsPlaceIdem D v ε → SuppPl ε S g → SuppPl ε T h → om (g, h) f = vacScal βS βT P cS cT g h • f := by
  intro D ψ S T χS χT om θ sS sT ΛS ΛT βS βT e P cS cT f hW hθ hS hT hsS hsT hΛS hΛT hβS hβT he hχS hχT hfix hf
    g _ h _ hg hh v ε hε hgε hhε
  obtain ⟨⟨es, hes, rfl⟩, hc⟩ := he
  have hstab := GlobalTheory.T.mem_completedHomLattice_iff_frameStabiliser_action D S T ΛS ΛT βS βT hΛS.1 hΛT.1 hβS hβT g h hg hh
  by_cases hsp : ∃ b : AE D, IsSplitIdem D b ∧ b + cA D b = algebraMap (AF D.host.F) (AE D) ε
  · obtain ⟨b, hb, hbε⟩ := hsp
    obtain ⟨a, ha, haε, hca, hP⟩ := exists_adapted hes hc hε hb hbε
    obtain ⟨x, hx, hx'⟩ := exists_detAt hes hχT hg hgε ha.1 (GlobalTheory.SplitScalar.infPart_splitIdem ha) hca hP
    obtain ⟨y, hy, hy'⟩ := exists_detAt hes hχS hh hhε ha.1 (GlobalTheory.SplitScalar.infPart_splitIdem ha) hca hP
    have hR : ∀ (c : AE D), ∀ u ∈ ({0} : Finset (WO S T)), u ∈ (latO S T ΛS ΛT fun _ => True) ∧ IsHalf c u :=
      fun c u hu => by
        rw [Finset.mem_singleton.1 hu]
        exact ⟨zero_mem _, GlobalTheory.SplitScalar.isHalf_zero c⟩
    have hRu : ∀ (c : AE D), ∀ u ∈ (latO S T ΛS ΛT fun _ => True), IsHalf c u →
        ∃! w, w ∈ ({0} : Finset (WO S T)) ∧ u - w ∈ (latO S T ΛS ΛT fun _ => True) :=
      fun c u hu _ => ⟨0, ⟨Finset.mem_singleton_self _, sub_mem hu (zero_mem _)⟩,
        fun w hw => Finset.mem_singleton.1 hw.1⟩
    have key := GlobalTheory.SplitScalar.om_vacuum_eq_splitFac_smul_sum D ψ θ S T χS χT om hW hθ hS hT sS sT hsS hsT
      ΛS ΛS ΛT ΛT hΛS hΛS hΛT hΛT a ha g h (fun i j => by rw [haε]; exact hgε i j)
      (fun i j => by rw [haε]; exact hhε i j) x y hx hy
      (fun u => ⟨fun hu => ⟨actO S T g⁻¹ h⁻¹ u, (hstab _ _).2 (by rwa [GlobalTheory.AdelicLatMove.actO_actO_inv]), (GlobalTheory.AdelicLatMove.actO_actO_inv S T g h u).symm⟩,
        fun ⟨u₀, hu₀, e⟩ => e ▸ (hstab _ _).1 hu₀⟩) {0} {0} (hR _) (hRu _) (hR _) (hRu _) f hf
    rw [key, vacScal_eq hx' hy', Finset.sum_singleton, Finset.sum_singleton, GlobalTheory.SplitScalar.heisO_zero,
      GlobalTheory.SplitScalar.heisO_zero, Finset.card_singleton]
    simp
  · have hn : NonSplitAt D v ε := ⟨hε, hsp⟩
    have k := fun PP hPP => (split_cases (hes PP hPP).1 hε).resolve_left fun k => hsp ⟨_, (hes PP hPP).1, k⟩
    have hP : ∀ PP ∈ P, es PP = 0 ∨ (es PP * algebraMap (AF D.host.F) (AE D) ε = 0 ∧ es PP * 0 = 0) :=
      fun PP hPP => Or.inr ⟨(k PP hPP).1, mul_zero _⟩
    obtain ⟨x, hx, hx'⟩ := exists_detAt hes hχT hg hgε (mul_zero 0) (infPart D).map_zero (mul_zero _) hP
    obtain ⟨y, hy, hy'⟩ := exists_detAt hes hχS hh hhε (mul_zero 0) (infPart D).map_zero (mul_zero _) hP
    rw [vacScal_eq hx' hy', eq_one_of_detAt_zero hx, eq_one_of_detAt_zero hy, splitFacO, map_one, map_one, inv_one,
      one_mul, Circle.coe_one, one_smul]
    refine hfix v ε hn (unramAt_of_tame hes hχS hε k) (unramAt_of_tame hes hχT hε k) g h hgε hhε (hstab _) f hf.2.theta
      fun u hu => ?_
    obtain ⟨a, ha, h2⟩ := GlobalTheory.FinWeilO.exists_half_of_nonSplit hn
    have h3 := hf.2.lat.1 _ (latO_le _ (GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ a ha u hu))
    have h4 : 2 • (a • u) = u := by
      rw [two_nsmul, ← add_smul, ← two_mul, h2, place_smul_latO hε hu]
    rwa [h4] at h3
end GlobalTheory.VacLoc
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (θ : InfFam D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)) (e : AE D) (P : Finset (Pl D.host.E)) (cS cT : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (f : WO S T → ℂ), IsWeilDatumO ψ S T χS χT om → IsInfFam θ → S.SigOK → T.SigOK → (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → IsSelfDualC S ΛS → IsSelfDualC T ΛT → IsFrame βS ΛS → IsFrame βT ΛT → IsIdemSum e P → TameOn χS e P cS → TameOn χT e P cT → (∀ v ε, NonSplitAt D v ε → UnramAt ε χS → UnramAt ε χT → FixesVacAt ψ S T ΛS ΛT om v ε) → IsVacO ψ θ S T sS sT ΛS ΛT f → ∀ g ∈ GfC S, ∀ h ∈ GfC T, finE S g ∈ St βS → finE T h ∈ St βT → ∀ v ε, IsPlaceIdem D v ε → SuppPl ε S g → SuppPl ε T h → om (g, h) f = vacScal βS βT P cS cT g h • f := by
  first | exact @GlobalTheory.VacLoc.om_vacuum_eq_vacScal_smul | exact GlobalTheory.VacLoc.om_vacuum_eq_vacScal_smul | (intros; apply GlobalTheory.VacLoc.om_vacuum_eq_vacScal_smul <;> assumption)
