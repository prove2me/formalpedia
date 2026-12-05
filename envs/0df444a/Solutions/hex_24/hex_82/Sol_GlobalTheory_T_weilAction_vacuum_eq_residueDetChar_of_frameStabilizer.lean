-- Prove2me | solution 1 for GlobalTheory.T.weilAction_vacuum_eq_residueDetChar_of_frameStabilizer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:15:28.314232+00:00
-- url     : https://prove2.me/submissions/6e41b502-4489-4e47-a4bb-f10e635b5fcb

import Mathlib
import Definitions.hex_1c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionVacuumEqResidueDetCharOfFrameStabilize
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_47.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionVacuumEqResidueDetCharOfFrameStabilizeStatement
import Theorems.hex_3e.hex_4e.Thm_Formalism_UG_P_levelaf_tmul_mem
import Theorems.hex_14.hex_21.Thm_GlobalTheory_AdelicLatMove_actO_actO_inv
import Theorems.hex_67.hex_b5.Thm_GlobalTheory_FinWeilO_exists_half_of_nonSplit
import Theorems.hex_19.hex_77.Thm_GlobalTheory_IdemRes_resS_idem_eq_one
import Theorems.hex_47.hex_74.Thm_GlobalTheory_IdemSupport_mt_inj
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_98.hex_16.Thm_GlobalTheory_LocalApprox_cutAt_cons
import Theorems.hex_7e.hex_bd.Thm_GlobalTheory_LocalApprox_cutAt_mem_GfC
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_LocalApprox_cutAt_supp
import Theorems.hex_d1.hex_87.Thm_GlobalTheory_LocalApprox_idemE_empty
import Theorems.hex_33.hex_67.Thm_GlobalTheory_LocalApprox_indA_mem
import Theorems.hex_81.hex_ce.Thm_GlobalTheory_LocalApprox_isPlaceIdem_single
import Theorems.hex_3a.hex_ac.Thm_GlobalTheory_LocalApprox_mt_cutAt
import Theorems.hex_7d.hex_4b.Thm_GlobalTheory_LocalApprox_one_fin_supp
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_LocalApprox_piece_conj
import Theorems.hex_17.hex_22.Thm_GlobalTheory_LocalApprox_placeIdem_mul_idemE
import Theorems.hex_83.hex_f2.Thm_GlobalTheory_LocalApprox_tendsto_idemE
import Theorems.hex_b6.hex_2a.Thm_GlobalTheory_LocalApprox_tendsto_mix
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_SplitScalar_infPart_splitIdem
import Theorems.hex_12.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_zero
import Theorems.hex_bd.hex_bf.Thm_GlobalTheory_SplitScalar_om_vacuum_eq_splitFac_smul_sum
import Theorems.hex_82.hex_12.Thm_GlobalTheory_T_mem_completedHomLattice_iff_frameStabiliser_action
import Theorems.hex_51.hex_5d.Thm_GlobalTheory_VacLaw_detScal_mul
import Theorems.hex_4d.hex_14.Thm_GlobalTheory_VacLaw_detScal_one
import Theorems.hex_dd.hex_72.Thm_GlobalTheory_VacLaw_redFn_congr
import Theorems.hex_eb.hex_2b.Thm_GlobalTheory_VacLaw_suppPl_one
import Theorems.hex_46.hex_6f.Thm_GlobalTheory_VacLaw_vacScal_eq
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
section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.weil_vacuum_eq_residueChar_det_smul : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (θ : InfFam D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)) (e : AE D) (P : Finset (Pl D.host.E)) (cS cT : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (f : WO S T → ℂ), IsWeilDatumO ψ S T χS χT om → IsInfFam θ → S.SigOK → T.SigOK → (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → IsSelfDualC S ΛS → IsSelfDualC T ΛT → IsFrame βS ΛS → IsFrame βT ΛT → IsIdemSum e P → TameOn χS e P cS → TameOn χT e P cT → (∀ v ε, NonSplitAt D v ε → UnramAt ε χS → UnramAt ε χT → FixesVacAt ψ S T ΛS ΛT om v ε) → IsVacO ψ θ S T sS sT ΛS ΛT f → ∀ g ∈ GfC S, ∀ h ∈ GfC T, finE S g ∈ St βS → finE T h ∈ St βT → ∀ v ε, IsPlaceIdem D v ε → SuppPl ε S g → SuppPl ε T h → om (g, h) f = vacScal βS βT P cS cT g h • f := by
  first | exact @GlobalTheory.VacLoc.om_vacuum_eq_vacScal_smul | exact GlobalTheory.VacLoc.om_vacuum_eq_vacScal_smul | (intros; apply GlobalTheory.VacLoc.om_vacuum_eq_vacScal_smul <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IdemSupport
variable {D : D7}
end GlobalTheory.IdemSupport
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
theorem cutAt_empty (V : HSp D) (g : GA D V) : cutAt V g ∅ = 1 := by
  apply GlobalTheory.IdemSupport.mt_inj
  rw [mt_cutAt, GlobalTheory.IdemSupport.mt_one, idemE_empty, zero_smul, zero_add, sub_zero, one_smul]
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
section Indicator
variable (F : Type) [Field F] [NumberField F]
end Indicator
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
section Indicator
variable (F : Type) [Field F] [NumberField F]
end Indicator
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
section Indicator
variable (F : Type) [Field F] [NumberField F]
end Indicator
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
section Indicator
variable (F : Type) [Field F] [NumberField F]
end Indicator
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
theorem cutAt_mem_St (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) {g : GA D V} (hg : finE V g ∈ St β)
    (s : Finset (HeightOneSpectrum (𝓞 D.host.F))) : finE V (cutAt V g s) ∈ St β := by
  obtain ⟨y, hy⟩ := hg
  have hm : ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) (idemE D s) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
    have h1 : ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) (idemE D s) =
        algebraMap (𝓞 D.host.E) D.host.E 1 ⊗ₜ[D.host.F] indA D.host.F s := by
      rw [map_one]
      unfold idemE
      show (Algebra.TensorProduct.comm D.host.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.host.E)
        ((Algebra.TensorProduct.map (sndA D.host.F) (AlgHom.id D.host.F D.host.E))
          ((pairA D.host.F 0 (indA D.host.F s)) ⊗ₜ[D.host.F] (1 : D.host.E))) = _
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul]
      rfl
    rw [h1]
    exact Formalism.UG.P.levelaf_tmul_mem (E := D.host.E) 1 (indA_mem D.host.F s)
  have hy' : β * Formalism.UG.bc (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype y * β⁻¹ =
      Formalism.UG.bc ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) g.1 := hy
  obtain ⟨y', hy''⟩ := piece_conj (Formalism.L2.Herm.intAf D.host.F D.host.E)
    ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) (idemE_mul_self s) hm β g.1 y hy'
  exact ⟨y', hy''⟩
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IdemSupport
section Generic
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
end Generic
end GlobalTheory.IdemSupport
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IdemSupport
section Generic
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n]
end Generic
end GlobalTheory.IdemSupport
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IdemSupport
variable {D : D7}
end GlobalTheory.IdemSupport
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
theorem tendsto_cutAt (V : HSp D) {g : GA D V} (hg : g ∈ GfC V) : Tendsto (cutAt V g) atTop (𝓝 g) := by
  have key : ∀ h : GA D V, h ∈ GfC V →
      Tendsto (fun s => Formalism.L2.Theta.mt V (cutAt V h s)) atTop (𝓝 (Formalism.L2.Theta.mt V h)) := by
    intro h hh
    have : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
    have := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
    simp only [mt_cutAt]
    exact tendsto_mix tendsto_idemE _ (one_fin_supp V hh)
  have hinv : ∀ s, (cutAt V g s)⁻¹ = cutAt V g⁻¹ s := by
    intro s
    rw [inv_eq_iff_mul_eq_one]
    apply GlobalTheory.IdemSupport.mt_inj
    rw [GlobalTheory.IdemSupport.mt_mul, mt_cutAt, mt_cutAt, GlobalTheory.IdemSupport.mix_mul (idemE_mul_self s),
      ← GlobalTheory.IdemSupport.mt_mul, mul_inv_cancel, GlobalTheory.IdemSupport.mt_one, Matrix.mul_one,
      GlobalTheory.IdemSupport.mix_self]
  have hind : Topology.IsInducing (fun h : GA D V =>
      (Formalism.L2.Theta.mt V h, MulOpposite.op (Formalism.L2.Theta.mt V h⁻¹))) :=
    Units.isEmbedding_embedProduct.isInducing.comp Topology.IsInducing.subtypeVal
  rw [hind.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds (key g hg) ?_
  refine (MulOpposite.continuous_op.tendsto _).comp ?_
  simp only [hinv]
  exact key g⁻¹ (inv_mem hg)
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
theorem exists_local_approx : ∀ (D : D7) (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)), ∀ g ∈ GfC V, finE V g ∈ St β → ∃ γ : Finset (HeightOneSpectrum (𝓞 D.host.F)) → GA D V, Filter.Tendsto γ Filter.atTop (nhds g) ∧ ∀ s, γ s ∈ Subgroup.closure {k : GA D V | k ∈ GfC V ∧ finE V k ∈ St β ∧ ∃ v ε, IsPlaceIdem D v ε ∧ SuppPl ε V k} ∧ ∀ v ∈ s, ∀ ε, IsPlaceIdem D v ε → ∀ i j, algebraMap (AF D.host.F) (AE D) ε * Formalism.L2.Theta.mt V (γ s) i j = algebraMap (AF D.host.F) (AE D) ε * Formalism.L2.Theta.mt V g i j := by
  intro D V β g hg hst
  refine ⟨cutAt V g, tendsto_cutAt V hg, fun s => ⟨?_, fun v hv ε hε i j => ?_⟩⟩
  · induction s using Finset.cons_induction with
    | empty =>
      rw [cutAt_empty]
      exact Subgroup.one_mem _
    | cons v s h ih =>
      rw [cutAt_cons V g h]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨cutAt_mem_GfC V g {v}, cutAt_mem_St V β hst {v}, v,
        pairA D.host.F 0 (indA D.host.F {v}), isPlaceIdem_single v, cutAt_supp V g {v}⟩) ih
  · rw [mt_cutAt]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hx := placeIdem_mul_idemE (D := D) hv hε
    linear_combination ((Formalism.L2.Theta.mt V g) i j - (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) i j) * hx
end GlobalTheory.LocalApprox
end
end
section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_local_products_tendsto_frameStabiliser : ∀ (D : D7) (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)), ∀ g ∈ GfC V, finE V g ∈ St β → ∃ γ : Finset (HeightOneSpectrum (𝓞 D.host.F)) → GA D V, Filter.Tendsto γ Filter.atTop (nhds g) ∧ ∀ s, γ s ∈ Subgroup.closure {k : GA D V | k ∈ GfC V ∧ finE V k ∈ St β ∧ ∃ v ε, IsPlaceIdem D v ε ∧ SuppPl ε V k} ∧ ∀ v ∈ s, ∀ ε, IsPlaceIdem D v ε → ∀ i j, algebraMap (AF D.host.F) (AE D) ε * Formalism.L2.Theta.mt V (γ s) i j = algebraMap (AF D.host.F) (AE D) ε * Formalism.L2.Theta.mt V g i j := by
  first | exact @GlobalTheory.LocalApprox.exists_local_approx | exact GlobalTheory.LocalApprox.exists_local_approx | (intros; apply GlobalTheory.LocalApprox.exists_local_approx <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.VacLaw
variable {D : D7}
theorem law_of_local (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (e : AE D) (P : Finset (Pl D.host.E))
    (c : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) {W : Type} (ρ : GA D V →* Module.End ℂ (W → ℂ)) (f : W → ℂ)
    (he : IsIdemSum e P) (hc : ∀ w, Continuous fun k => ρ k f w)
    (hloc : ∀ k ∈ GfC V, finE V k ∈ St β → ∀ v ε, IsPlaceIdem D v ε → SuppPl ε V k →
      ρ k f = ((detScal V β P c k : ℂˣ) : ℂ) • f) :
    ∀ g ∈ GfC V, finE V g ∈ St β → ρ g f = ((detScal V β P c g : ℂˣ) : ℂ) • f := by
  intro g hg hgS
  obtain ⟨γ, hγ, hs⟩ := GlobalTheory.T.exists_local_products_tendsto_frameStabiliser D V β g hg hgS
  obtain ⟨⟨es, hes, rfl⟩, _⟩ := he

  have hfin : ∀ (k : GA D V) (i j : Fin V.rank),
      ((finE V k : GL (Fin V.rank) (Lev.EAf D)) : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)) i j =
        toEAf D (Formalism.L2.Theta.mt V k i j) := by
    intro k i j
    simp [finE, Formalism.UG.bc, finHom, Formalism.L2.Theta.mt, toEAf, swapAE, Formalism.L2.Theta.finPart]

  have hgen : ∀ k ∈ Subgroup.closure
      {k : GA D V | k ∈ GfC V ∧ finE V k ∈ St β ∧ ∃ v ε, IsPlaceIdem D v ε ∧ SuppPl ε V k},
      k ∈ GfC V ∧ finE V k ∈ St β ∧ ρ k f = ((detScal V β P c k : ℂˣ) : ℂ) • f := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem k hk =>
      obtain ⟨hk1, hk2, v, ε, hv, hsupp⟩ := hk
      exact ⟨hk1, hk2, hloc k hk1 hk2 v ε hv hsupp⟩
    | one =>
      refine ⟨(GfC V).one_mem, ?_, ?_⟩
      · rw [map_one]
        exact (St β).one_mem
      · simp [detScal_one]
    | mul k l _ _ hk hl =>
      obtain ⟨hk1, hk2, hk3⟩ := hk
      obtain ⟨hl1, hl2, hl3⟩ := hl
      refine ⟨(GfC V).mul_mem hk1 hl1, ?_, ?_⟩
      · rw [map_mul]
        exact (St β).mul_mem hk2 hl2
      · rw [detScal_mul V β P c hk2 hl2, ρ.map_mul, Module.End.mul_apply, hl3, LinearMap.map_smul, hk3, smul_smul,
          Units.val_mul, mul_comm]
    | inv k _ hk =>
      obtain ⟨hk1, hk2, hk3⟩ := hk
      have hk2' : finE V k⁻¹ ∈ St β := by
        rw [map_inv]
        exact (St β).inv_mem hk2
      refine ⟨(GfC V).inv_mem hk1, hk2', ?_⟩
      have hd : ((detScal V β P c k⁻¹ : ℂˣ) : ℂ) * ((detScal V β P c k : ℂˣ) : ℂ) = 1 := by
        rw [← Units.val_mul, ← detScal_mul V β P c hk2' hk2, inv_mul_cancel, detScal_one, Units.val_one]
      have h1 : f = ((detScal V β P c k : ℂˣ) : ℂ) • ρ k⁻¹ f := by
        calc f = ρ (k⁻¹ * k) f := by rw [inv_mul_cancel, ρ.map_one, Module.End.one_apply]
          _ = _ := by rw [ρ.map_mul, Module.End.mul_apply, hk3, LinearMap.map_smul]
      calc ρ k⁻¹ f = (((detScal V β P c k⁻¹ : ℂˣ) : ℂ) * ((detScal V β P c k : ℂˣ) : ℂ)) • ρ k⁻¹ f := by
            rw [hd, one_smul]
        _ = _ := by rw [mul_smul, ← h1]

  have hev : ∀ᶠ s in Filter.atTop, detScal V β P c (γ s) = detScal V β P c g := by
    have hP : ∀ PP ∈ P, ∀ᶠ s in Filter.atTop, redFn β PP (finE V (γ s)) = redFn β PP (finE V g) := by
      intro PP hPP
      obtain ⟨hsp, _⟩ := hes PP hPP
      obtain ⟨hee, hec, v, ε, hv, hsum⟩ := hsp
      obtain ⟨hint, hres⟩ := GlobalTheory.IdemRes.resS_idem_eq_one D (es PP) PP (hes PP hPP)
      have hfix : es PP * algebraMap (AF D.host.F) (AE D) ε = es PP := by
        rw [← hsum, mul_add, hee, hec, add_zero]
      filter_upwards [Filter.eventually_ge_atTop {v}] with s hsv
      have hvs : v ∈ s := Finset.singleton_subset_iff.mp hsv
      refine redFn_congr β PP ⟨toEAf D (es PP), hint⟩ hres (hgen (γ s) (hs s).1).2.1 hgS ?_
      intro i j
      have hij := (hs s).2 v hvs ε hv i j
      dsimp only
      rw [hfin, hfin, ← map_mul (toEAf D), ← map_mul (toEAf D), ← hfix, mul_assoc, mul_assoc, hij]
    filter_upwards [(Filter.eventually_all_finset P).2 hP] with s hs'
    unfold detScal
    exact Finset.prod_congr rfl fun PP hPP => by rw [hs' PP hPP]

  funext w
  have h1 : Filter.Tendsto (fun s => ρ (γ s) f w) Filter.atTop (nhds (ρ g f w)) :=
    ((hc w).tendsto g).comp hγ
  have h2 : Filter.Tendsto (fun s => ρ (γ s) f w) Filter.atTop
      (nhds ((((detScal V β P c g : ℂˣ) : ℂ) • f) w)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with s hs'
    rw [(hgen (γ s) (hs s).1).2.2, hs']
  exact tendsto_nhds_unique h1 h2
end GlobalTheory.VacLaw
end
end
section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.VacLaw
variable {D : D7}
theorem vac_law : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (θ : InfFam D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)) (e : AE D) (P : Finset (Pl D.host.E)) (cS cT : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (f : WO S T → ℂ), IsWeilDatumO ψ S T χS χT om → IsInfFam θ → S.SigOK → T.SigOK → (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → IsSelfDualC S ΛS → IsSelfDualC T ΛT → IsFrame βS ΛS → IsFrame βT ΛT → IsIdemSum e P → TameOn χS e P cS → TameOn χT e P cT → (∀ v ε, NonSplitAt D v ε → UnramAt ε χS → UnramAt ε χT → FixesVacAt ψ S T ΛS ΛT om v ε) → IsVacO ψ θ S T sS sT ΛS ΛT f → ∀ g ∈ GfC S, ∀ h ∈ GfC T, finE S g ∈ St βS → finE T h ∈ St βT → om (g, h) f = vacScal βS βT P cS cT g h • f := by
  intro D ψ S T χS χT om θ sS sT ΛS ΛT βS βT e P cS cT f hW hθ hS hT hsS hsT hΛS hΛT hfS hfT he htS htT hfx hvac g hg h hh hgS hhT

  have loc := GlobalTheory.T.weil_vacuum_eq_residueChar_det_smul D ψ S T χS χT om θ sS sT ΛS ΛT βS βT e P cS cT f hW hθ hS hT hsS hsT hΛS hΛT hfS hfT he
    htS htT hfx hvac

  have hcont : ∀ w, Continuous fun p : GA D S × GA D T => om p f w := hW.9 f hvac.2.2
  have hS1 : finE S 1 ∈ St βS := by
    rw [map_one]
    exact (St βS).one_mem
  have hT1 : finE T 1 ∈ St βT := by
    rw [map_one]
    exact (St βT).one_mem

  have lawS : ∀ k ∈ GfC S, finE S k ∈ St βS →
      om (k, 1) f = ((detScal S βS P (fun PP => (cT PP)⁻¹) k : ℂˣ) : ℂ) • f :=
    law_of_local S βS e P (fun PP => (cT PP)⁻¹) (om.comp (MonoidHom.inl (GA D S) (GA D T))) f he
      (fun w => (hcont w).comp (continuous_id.prodMk continuous_const)) (by
        intro k hk hkS v ε hv hsupp
        have hl := loc k hk 1 (GfC T).one_mem hkS hT1 v ε hv hsupp (suppPl_one ε T)
        rw [vacScal_eq, detScal_one, Units.val_one, mul_one] at hl
        exact hl)

  have lawT : ∀ k ∈ GfC T, finE T k ∈ St βT → om (1, k) f = ((detScal T βT P cS k : ℂˣ) : ℂ) • f :=
    law_of_local T βT e P cS (om.comp (MonoidHom.inr (GA D S) (GA D T))) f he
      (fun w => (hcont w).comp (continuous_const.prodMk continuous_id)) (by
        intro k hk hkT v ε hv hsupp
        have hl := loc 1 (GfC S).one_mem k hk hS1 hkT v ε hv (suppPl_one ε S) hsupp
        rw [vacScal_eq, detScal_one, Units.val_one, one_mul] at hl
        exact hl)

  have hsplit : ((g, h) : GA D S × GA D T) = (g, 1) * (1, h) := by
    simp
  rw [hsplit, om.map_mul, Module.End.mul_apply, lawT h hh hhT, LinearMap.map_smul, lawS g hg hgS, smul_smul, vacScal_eq,
    mul_comm]
end GlobalTheory.VacLaw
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
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (θ : InfFam D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)) (e : AE D) (P : Finset (Pl D.host.E)) (cS cT : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (f : WO S T → ℂ), IsWeilDatumO ψ S T χS χT om → IsInfFam θ → S.SigOK → T.SigOK → (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → IsSelfDualC S ΛS → IsSelfDualC T ΛT → IsFrame βS ΛS → IsFrame βT ΛT → IsIdemSum e P → TameOn χS e P cS → TameOn χT e P cT → (∀ v ε, NonSplitAt D v ε → UnramAt ε χS → UnramAt ε χT → FixesVacAt ψ S T ΛS ΛT om v ε) → IsVacO ψ θ S T sS sT ΛS ΛT f → ∀ g ∈ GfC S, ∀ h ∈ GfC T, finE S g ∈ St βS → finE T h ∈ St βT → om (g, h) f = vacScal βS βT P cS cT g h • f := by
  first | exact @GlobalTheory.VacLaw.vac_law | exact GlobalTheory.VacLaw.vac_law | (intros; apply GlobalTheory.VacLaw.vac_law <;> assumption)
