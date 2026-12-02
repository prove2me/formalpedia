-- Prove2me | solution 1 for UpperTheory.Prune.bkExt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:05:59.846757+00:00
-- url     : https://prove2.me/submissions/83d4ee60-7ed7-499b-974d-90cca7bfa868

import Mathlib
import Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionRuleStmt
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Definitions.hex_e2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardTorsionMulFinrank
import Definitions.hex_51.hex_9b.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_BkExtHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_33.Thm_Formalism_MainNotions_LiftingTheory_lext_crys
import Theorems.hex_91.hex_8c.Thm_Formalism_MainNotions_LiftingTheory_lext_lam
import Theorems.hex_37.hex_ee.Thm_Formalism_MainNotions_LiftingTheory_lext_ses
import Theorems.hex_18.hex_a7.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_fix
import Theorems.hex_a7.hex_9a.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_inv
import Theorems.hex_84.hex_89.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_map
import Theorems.hex_c3.hex_e2.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_H1fT
import Theorems.hex_1f.hex_bb.Thm_Formalism_MainNotions_LiftingTheory_lone_HOne0_holds
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_6d.hex_da.Thm_GlobalTheory_ExtDict_extension_rule
import Theorems.hex_b5.hex_27.Thm_GlobalTheory_HerrClass_herr_a
import Theorems.hex_46.hex_55.Thm_GlobalTheory_HerrClass_mem_herrCocycles_of_eq
import Theorems.hex_e1.hex_e6.Thm_GlobalTheory_TorsionCard_card_torsion_mul_finrank
import Theorems.hex_2f.hex_2f.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_mem_Z1D__35f357a5c68d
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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


section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing
section Generic
open TensorProduct Formalism.MainNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
private theorem UpperTheory.Prune.bk_gen (E : EtTie W RA RW inclR φR gR πA) (e : W.DD W.one)
    (hN : W.N W.one = Submodule.span (LetA O n) {e})
    (hfree : ∀ a : LetA O n, a • e = 0 → a = 0) (t : ↥W.one.L.T)
    (ht : E.jD W.one e = (1 : RW) ⊗ₜ[O] t) (u : ↥W.one.L.T) : ∃ o : O, u = o • t := by
  obtain ⟨e₁, f₀, hf₀, hj, hN₁⟩ := E.one_e
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (hf₀ ▸ Submodule.mem_top : t ∈ Submodule.span O {f₀})
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1
    (hf₀ ▸ Submodule.mem_top : u ∈ Submodule.span O {f₀})
  have he : e = c • e₁ := by
    apply E.jD_inj
    rw [map_smul, hj, ht, ← hc, TensorProduct.tmul_smul]
  have h1 : e₁ ∈ Submodule.span (LetA O n) {e} := by
    rw [← hN, hN₁]; exact Submodule.mem_span_singleton_self e₁
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  have h2 : (algebraMap O (LetA O n) c * a - 1) • e = 0 := by
    rw [sub_smul, one_smul, mul_smul, ha, algebraMap_smul, ← he, sub_self]
  have h3 := congrArg (fun x : LetA O n => PowerSeries.constantCoeff (x 0)) (hfree _ h2)
  have h4 : c * PowerSeries.constantCoeff (a 0) = 1 := by
    simpa [sub_eq_zero, Algebra.algebraMap_eq_smul_one] using h3
  refine ⟨d * PowerSeries.constantCoeff (a 0), ?_⟩
  rw [← hc, smul_smul, mul_assoc, mul_comm _ c, h4, mul_one, hd]
private theorem UpperTheory.Prune.bk_ext [IsTopologicalRing LL] [FiniteDimensional Qp LL]
    (h1 : IsCrys PD W.one.ρ) (t : ↥W.one.L.T) (ht : ∀ u : ↥W.one.L.T, ∃ o : O, u = o • t)
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (c : G → T.V) (hc : c ∈ latticeFiniteCocycles PD T.L) :
    ∃ (Y : LocLat G Qp LL O) (ι : LatHom T.L Y.L) (π : LatHom Y.L W.one.L),
      IsSESLat (Qp := Qp) ι π ∧ IsCrys PD Y.ρ ∧ ∃ x : ↥Y.L.T, (t : W.one.V) = π.f (x : Y.V) ∧
        ∀ g, ι.f (c g) = Y.ρ g (x : Y.V) - (x : Y.V) := by
  obtain ⟨f, lam₀, hTf, hlf, hlam₀⟩ := LiftingTheory.lext_lam W
  obtain ⟨o, ho⟩ := ht ⟨f, by rw [hTf]; exact Submodule.mem_span_singleton_self f⟩
  have ho' : f = o • (t : W.one.V) := congrArg Subtype.val ho
  let lam : W.one.V →ₗ[LL] LL := algebraMap O LL o • lam₀
  have hlt : lam t = 1 := by
    change algebraMap O LL o • lam₀ t = 1
    rw [← map_smul, algebraMap_smul, ← ho', hlf]
  have hlam : ∀ y ∈ W.one.L.T, ∃ o : O, lam y = algebraMap O LL o := by
    intro y hy
    obtain ⟨o', h'⟩ := hlam₀ y hy
    refine ⟨o * o', ?_⟩
    change algebraMap O LL o • lam₀ y = _
    rw [h', map_mul, smul_eq_mul]
  obtain ⟨x₀, hx₀⟩ := hc.2.2
  refine ⟨LiftingTheory.lext_Tp T W.one lam c hc.1 hlam, LiftingTheory.lext_ι T W.one lam c hc.1 hlam,
    LiftingTheory.lext_π T W.one lam c hc.1 hlam W.one_triv, LiftingTheory.lext_ses T W.one lam c hc.1 hlam W.one_triv,
    LiftingTheory.lext_crys T.ρ W.one.ρ _ lam c W.one_triv (fun g z => rfl) x₀ hx₀ hT h1,
    ⟨(0, t), T.L.T.zero_mem, t.2⟩, rfl, fun g => ?_⟩
  change (c g, (0 : W.one.V)) = (T.ρ g 0 + lam t • c g, (t : W.one.V)) - (0, (t : W.one.V))
  simp [hlt]
private theorem UpperTheory.Prune.bk_core [IsTopologicalRing LL] [FiniteDimensional Qp LL]
    (E : EtTie W RA RW inclR φR gR πA) (h1 : IsCrys PD W.one.ρ)
    (hker : ∀ b : TW RW W.one, TWmap φR W.one b = b → ∃ t : ↥W.one.L.T, b = (1 : RW) ⊗ₜ[O] t)
    (hF : InvariantsGenerators.FontCore W) (hX : tableLineDegreeTwo.HerrExt W E)
    (hH : ∀ (T : LocLat G Qp LL O) (pr : W.wachCocyclesDelta T), W.clK T pr = 0 →
      ∃ m, (∀ δ ∈ W.DelF, W.γD T δ m = m) ∧
        (pr : W.DD T × W.DD T) = (W.φD T m - m, W.γD T W.gamK m - m))
    (d : O) (hd : d * (W.DelF.card : O) = 1) (e : W.DD W.one)
    (hN : W.N W.one = Submodule.span (LetA O n) {e}) (hφ : W.φD W.one e = e)
    (hγ : ∀ g, W.γD W.one g e = e) (hfree : ∀ a : LetA O n, a • e = 0 → a = 0) : BKExt W e := by
  intro T hT w hw
  obtain ⟨c, hc, hcf, hcw⟩ := (LiftingTheory.liftb_mem_H1fT PD T _).1 hw
  obtain ⟨t, ht⟩ := hker (E.jD W.one e) (by rw [← E.jD_φ, hφ])
  obtain ⟨Y, ι, π, hs, hY, x, hx, hcx⟩ :=
    UpperTheory.Prune.bk_ext h1 t (UpperTheory.Prune.bk_gen E e hN hfree t ht) T hT c hcf
  obtain ⟨hi, hsu, hex⟩ := hF.2.1 T Y W.one ι π hs
  refine ⟨Y, ι, π, hs, ⟨Y.fdim, Y.mtop, Y.cont, hY⟩, hi, hex, ?_⟩
  obtain ⟨E₁, hE₁⟩ := hsu e
  let E₀ := LiftingTheory.lifta_avg W Y d E₁
  have hΔ : ∀ δ ∈ W.DelF, W.γD Y δ E₀ = E₀ := LiftingTheory.lifta_avg_inv W Y d E₁
  have hπ : W.map π E₀ = e := by
    rw [LiftingTheory.lifta_avg_map, hE₁, LiftingTheory.lifta_avg_fix W _ d hd e (fun δ _ => hγ δ)]
  obtain ⟨y, hy⟩ := (hex (W.φD Y E₀ - E₀)).1 (by rw [map_sub, W.map_φ, hπ, hφ, sub_self])
  obtain ⟨z, hz⟩ := (hex (W.γD Y W.gamK E₀ - E₀)).1 (by rw [map_sub, W.map_γ, hπ, hγ, sub_self])
  have hp : (y, z) ∈ W.wachCocyclesDelta T := by
    refine (LiftingTheory.lifta_mem_Z1DΔ W T y z).2 ⟨GlobalTheory.HerrClass.mem_herrCocycles_of_eq _ _ y z (hi ?_), fun δ hδ =>
      ⟨hi ?_, hi ?_⟩⟩
    · rw [map_sub, map_sub, W.map_γ, W.map_φ, hy, hz, map_sub, map_sub, W.φγ_comm]
      abel
    · rw [W.map_γ, hy, map_sub, ← W.φγ_comm, hΔ δ hδ]
    · rw [W.map_γ, hz, map_sub, ← W.γD_mul, mul_comm, W.γD_mul, hΔ δ hδ]
  obtain ⟨c', hc', hcx'⟩ := hX.2 T Y ι π hs x t hx E₀ hΔ (by rw [hπ, ht]) ⟨(y, z), hp⟩ hy hz
  have hcc : c' = ⟨c, hc⟩ := Subtype.ext (funext fun g => hs.1 (by rw [hcx', hcx]))
  have h0 : W.clK T (w - (⟨(y, z), hp⟩ : ↥(W.wachCocyclesDelta T)) : ↥(W.wachCocyclesDelta T)) = 0 :=
    (map_sub (W.clK T) w ⟨(y, z), hp⟩).trans
      (sub_eq_zero.2 (hcw.symm.trans ((congrArg _ hcc.symm).trans hc')))
  obtain ⟨m, hm, hmw⟩ := hH T _ h0
  have e1 : (w : W.DD T × W.DD T).1 - y = W.φD T m - m := congrArg Prod.fst hmw
  have e2 : (w : W.DD T × W.DD T).2 - z = W.γD T W.gamK m - m := congrArg Prod.snd hmw
  refine ⟨E₀ + W.map ι m, fun δ hδ => ?_, ?_, ?_, ?_⟩
  · rw [map_add, hΔ δ hδ, ← W.map_γ, hm δ hδ]
  · rw [map_add, hπ, (hex _).2 ⟨m, rfl⟩, add_zero]
  · rw [sub_eq_iff_eq_add.1 e1, map_add, map_sub, hy, map_add, W.map_φ]
    abel
  · rw [sub_eq_iff_eq_add.1 e2, map_add, map_sub, hz, map_add, W.map_γ]
    abel
end Generic
end

set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing
namespace UpperTheory.Prune
theorem _root_.solution :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h9 : Formalism.MainNotions.LocalSituation.adm9 D HW F) (hFont : Formalism.MainNotions.InvariantsGenerators.LitFont D HW F)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (h : CaseA K LL) (h5 : 5 ≤ l) (e) (he : UnitGen ((HW l).W K 1 LL h.2.2) e),
    BKExt ((HW l).W K 1 LL h.2.2) e := by
  intro D HW F h9 hFont l _ K LL h h5 e he
  have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hc := GlobalTheory.TorsionCard.card_torsion_mul_finrank (D.loc l) K LL ((HW l).W K 1 LL h.2.2) h.2.1
    h.2.2.2.2.1
  have hu : IsUnit (((l - 1 : ℕ)) : ℤ_[l]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hu' := hu.map (algebraMap ℤ_[l] ↥(OL LL))
  rw [map_natCast, ← hc, Nat.cast_mul] at hu'
  obtain ⟨d, hd⟩ := (isUnit_of_mul_isUnit_left hu').exists_left_inv
  have hH := (GlobalTheory.HerrClass.herr_a D HW F h9 l K 1 LL h.2.2).1
    (fun h2 => absurd (((D.loc l).PD_p K).symm.trans h2) h.2.1)
  exact UpperTheory.Prune.bk_core ((F l).E K 1 LL h.2.2).tie
    (Formalism.MainNotions.LiftingTheory.lone_HOne0_holds D HW F l K 1 LL h.2.2).1
    ((h9 l K 1 LL h.2.2).1 _).2.1 (hFont l K LL h)
    (GlobalTheory.ExtDict.extension_rule D HW F l K LL h)
    (fun T pr h0 => ((hH T).2.1 pr).1 h0) d hd e he.1 he.2.1 he.2.2.1 he.2.2.2
end UpperTheory.Prune
