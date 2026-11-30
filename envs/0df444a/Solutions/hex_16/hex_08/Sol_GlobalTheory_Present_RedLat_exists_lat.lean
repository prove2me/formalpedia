-- Prove2me | solution 1 for GlobalTheory.Present.RedLat.exists_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:05:50.433968+00:00
-- url     : https://prove2.me/submissions/67a0f14e-50b6-40cf-8931-7c3db5324224

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_84.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLattice
import Theorems.hex_03.hex_f5.Thm_P2M_GlobalTheory_Present_RedLat__D_smulA_638003917c6e
import Theorems.hex_44.hex_7c.Thm_GlobalTheory_Present_RedLat_trace_mem
import Theorems.hex_3f.hex_cf.Thm_P2M_GlobalTheory_Present_RedLat_smul_mem_D__ab6cb0c6965f
import Theorems.hex_6e.hex_f7.Thm_GlobalTheory_Present_RedLat_approx
import Theorems.hex_f9.hex_45.Thm_GlobalTheory_Present_RedLat_exists_norm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_9a.Thm_P2M_GlobalTheory_WachTie_MatF__D_smulA_ce49ee7cff76
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Present GlobalTheory.Present.RedLat
open scoped LaurentSeries PowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀) {k : Type} [Field k] [Algebra O k]
namespace GlobalTheory.Present.RedLat
theorem _root_.solution {l n : ℕ} {R : RingPG k l} {F : DFun R n G} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} {τ : ZMod n → ZMod n₀}
    {γ : W.Gam} (p : Pres W F ι τ γ)
    (hred : ∀ a : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) →
      ∃ c : k⟦X⟧, ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) a : k⟦X⟧) : k⸨X⸩))
    (hlift : ∀ c : k⟦X⟧, ∃ a : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) ∧
      ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) a : k⟦X⟧) : k⸨X⸩))
    (hcard : ((W.DelF.card : ℕ) : k) ≠ 0) (hp : ((PD.p : ℕ) : k) = 0) (hb : GlobalTheory.WachUse.InvBasis W)
    (T : LocLat G Qp LL O) (A : Ob k G) (q : ↥T.L.T →ₗ[O] (Fin A.m → k)) (hq : Onto T A q)
    (hT : IsCrys PD T.ρ) (i : ZMod n) :
    ∃ N : Submodule k⟦X⟧ (Vc k A.m),
      (∀ y, y ∈ N ↔ ∃ x : ↥(DΔ W T), (x : W.DD T) ∈ W.N T ∧ p.j T A q i x = y) ∧ IsLat N := by
  obtain ⟨b, hbΔ, hli, hsp⟩ := hb T hT
  let b' : Fin (Module.finrank O ↥T.L.T) → ↥(DΔ W T) := fun j => ⟨b j, (hbΔ j).2⟩
  have hmem : ∀ y, y ∈ Submodule.span k⟦X⟧ (Set.range fun j => p.j T A q i (b' j)) ↔
      ∃ x : ↥(DΔ W T), (x : W.DD T) ∈ W.N T ∧ p.j T A q i x = y := by
    intro y
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      choose a ha hι using fun j => hlift (c j)
      let x : _ → ↥(DΔ W T) := fun j => ⟨((fun _ => a j) : LetA O n₀) • b j,
        smul_mem_DΔ W T (fun _ => ha j) (hbΔ j).2⟩
      refine ⟨∑ j, x j, ?_, ?_⟩
      · rw [AddSubgroup.val_finset_sum]
        exact sum_mem fun j _ => (W.N T).smul_mem _ (hbΔ j).1
      · rw [map_sum]
        exact Finset.sum_congr rfl fun j _ =>
          p.j_smul T A q hq i (fun _ => a j) (c j) (b' j) (x j) (hι j) rfl
    · rintro ⟨x, hx, rfl⟩
      rw [hsp, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨a, ha⟩ := hx
      have hinv : ∀ j t, ∀ δ ∈ W.DelF, W.γ₀ δ (a j t) = a j t := by
        intro j t δ hδ
        have h1 := x.2 δ hδ
        rw [← ha, map_sum] at h1
        simp_rw [γD_smulA, (hbΔ _).2 δ hδ] at h1
        have h2 := (Fintype.linearIndependent_iffₛ.1 hli) _ _ h1 j
        exact congrFun h2 t
      choose c hc using fun j => hred (a j (τ i)) (hinv j (τ i))
      let x' : _ → ↥(DΔ W T) := fun j => ⟨a j • b j, smul_mem_DΔ W T (hinv j) (hbΔ j).2⟩
      have hx' : x = ∑ j, x' j := by
        apply Subtype.ext
        rw [AddSubgroup.val_finset_sum, ← ha]
      refine ⟨c, ?_⟩
      rw [hx', map_sum]
      exact Finset.sum_congr rfl fun j _ =>
        (p.j_smul T A q hq i (a j) (c j) (b' j) (x' j) (hc j) rfl).symm
  refine ⟨_, hmem, Submodule.fg_span (Set.finite_range _), ?_⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := p.j_surj T A q hq i y
  obtain ⟨m, y, z, hy, h⟩ := approx W T hT x
  obtain ⟨u, u', hu, huu, hu0⟩ := exists_norm W (k := k)
  have hum : ∀ δ ∈ W.DelF, W.γ₀ δ (u ^ m) = u ^ m := fun δ hδ => by rw [map_pow, hu δ hδ]
  obtain ⟨c, hc⟩ := hred _ hum
  let a : LetA O n₀ := fun _ => u ^ m
  let a' : LetA O n₀ := fun _ => u' ^ m
  have haa : a = a' * letπ ^ m := by
    funext t
    simp [a, a', letπ, huu, mul_pow]
  let x₁ : ↥(DΔ W T) := ⟨a • (x : W.DD T), smul_mem_DΔ W T (fun _ => hum) x.2⟩
  let y₁ : ↥(DΔ W T) := ⟨_, trace_mem W T (a' • y)⟩
  let z₁ : ↥(DΔ W T) := ⟨_, trace_mem W T (a' • z)⟩
  have hx₁ : (x₁ : W.DD T) = a' • y + PD.p • a' • z := by
    change a • (x : W.DD T) = _
    rw [haa, mul_smul, h, smul_add, smul_comm a' PD.p]
  have key : W.DelF.card • x₁ = y₁ + PD.p • z₁ := by
    apply Subtype.ext
    change W.DelF.card • (x₁ : W.DD T) = ∑ δ ∈ W.DelF, W.γD T δ (a' • y) + PD.p • ∑ δ ∈ W.DelF, W.γD T δ (a' • z)
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    rw [← map_nsmul, ← map_add, ← hx₁, x₁.2 δ hδ]
  have hj := congrArg (p.j T A q i) key
  rw [map_nsmul, map_add, map_nsmul, p.j_smul T A q hq i a c x x₁ hc rfl,
    ← Nat.cast_smul_eq_nsmul k PD.p, hp, zero_smul, add_zero] at hj
  have hy₁ : p.j T A q i y₁ ∈ Submodule.span k⟦X⟧ (Set.range fun j => p.j T A q i (b' j)) :=
    (hmem _).2 ⟨y₁, sum_mem fun δ _ => W.N_Γ T δ _ ((W.N T).smul_mem _ hy), rfl⟩
  have hc0 : (c : k⸨X⸩) ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_pow] at hc
    apply pow_ne_zero m hu0
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero]
    exact hc.symm
  have hcard' : ((W.DelF.card : ℕ) : k⸨X⸩) ≠ 0 := by
    rw [← map_natCast (algebraMap k k⸨X⸩)]
    exact (map_ne_zero _).2 hcard
  have hj' : p.j T A q i x = (((W.DelF.card : ℕ) : k⸨X⸩) * (c : k⸨X⸩))⁻¹ • p.j T A q i y₁ := by
    rw [← hj, ← Nat.cast_smul_eq_nsmul k⸨X⸩, ← algebraMap_smul k⸨X⸩ c, smul_smul, smul_smul]
    change _ = ((((W.DelF.card : ℕ) : k⸨X⸩) * (c : k⸨X⸩))⁻¹ * _ * (c : k⸨X⸩)) • _
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hcard' hc0), one_smul]
  rw [hj']
  exact Submodule.smul_mem _ _ (Submodule.subset_span hy₁)
end GlobalTheory.Present.RedLat
