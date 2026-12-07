-- Prove2me | solution 1 for GlobalTheory.DownLift.GenFinite.Inert.step_inert
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:09:02.137487+00:00
-- url     : https://prove2.me/submissions/f24ead57-bf33-444f-8656-bfd593b94c32

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_4b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalPairActsOnVacuaByHeisenbergComb
import Definitions.hex_66.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweUnramifiedAllVacua
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnramifiedLocalPairOfInertWeilDatum
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_0e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperspecialFixesVacuaGoodInertPlace
import Definitions.hex_c6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationInertPlaceOffLevel
import Theorems.hex_bc.hex_0f.Thm_GlobalTheory_DownLift_GenFinite_Inert_CommAt_vac
import Theorems.hex_87.hex_4e.Thm_GlobalTheory_DownLift_GenFinite_Inert_commAt_heis
import Theorems.hex_30.hex_58.Thm_GlobalTheory_DownLift_GenFinite_Inert_commAt_om
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_DownLift_GenFinite_Inert_commAt_one
import Theorems.hex_38.hex_dd.Thm_GlobalTheory_DownLift_GenFinite_Inert_exists_fixed
import Theorems.hex_1b.hex_5e.Thm_GlobalTheory_DownLift_GenFinite_Inert_howe_killed
import Theorems.hex_77.hex_72.Thm_GlobalTheory_DownLift_GenFinite_Inert_mem_dropPl
import Theorems.hex_78.hex_81.Thm_GlobalTheory_DownLift_GenFinite_Inert_pure_one
import Theorems.hex_5b.hex_7d.Thm_GlobalTheory_DownLift_GenFinite_Inert_rel_transfer
import Theorems.hex_84.hex_4b.Thm_GlobalTheory_DownLift_GenFinite_Inert_suppF_of_drop
import Theorems.hex_a0.hex_40.Thm_GlobalTheory_DownLift_GenFinite_Inert_suppIn_of_drop
import Theorems.hex_63.hex_f4.Thm_GlobalTheory_DownLift_GenFinite_Inert_suppIn_of_suppF
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_FinTranslate_isTheta_heisO_fin
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_FixAllGood_unrPl_chrTh
import Theorems.hex_da.hex_db.Thm_GlobalTheory_IdemSupport_cA_algebraMap
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_IdemSupport_exists_isPrimeIdem
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_f0.hex_8d.Thm_GlobalTheory_IdemSupport_placeIdem_unique
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_IdemSupport_place_idem
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_72.hex_15.Thm_GlobalTheory_IdemSupport_under_cP
import Theorems.hex_32.hex_15.Thm_GlobalTheory_InertLoc_Chart_half_fin
import Theorems.hex_23.hex_80.Thm_GlobalTheory_InertLoc_actO_kap
import Theorems.hex_4c.hex_09.Thm_GlobalTheory_InertLoc_exists_chart
import Theorems.hex_07.hex_7b.Thm_GlobalTheory_InertLoc_exists_delta_psi
import Theorems.hex_9b.hex_4d.Thm_GlobalTheory_InertLoc_exists_isGen
import Theorems.hex_8a.hex_71.Thm_GlobalTheory_InertLoc_half_add_half
import Theorems.hex_5a.hex_2d.Thm_GlobalTheory_InertLoc_kap_add
import Theorems.hex_90.hex_c4.Thm_GlobalTheory_InertLoc_kap_half
import Theorems.hex_95.hex_91.Thm_GlobalTheory_InertLoc_kap_mem_iff
import Theorems.hex_68.hex_c1.Thm_GlobalTheory_InertLoc_kap_surj
import Theorems.hex_f3.hex_62.Thm_GlobalTheory_InertLoc_kap_zero
import Theorems.hex_5a.hex_ac.Thm_GlobalTheory_InertLoc_mem_intL
import Theorems.hex_36.hex_e2.Thm_GlobalTheory_InertLoc_odd_of_v_two
import Theorems.hex_73.hex_4e.Thm_GlobalTheory_InertLoc_span_vacua
import Theorems.hex_00.hex_76.Thm_GlobalTheory_InertLoc_symplOH_kap
import Theorems.hex_61.hex_d4.Thm_GlobalTheory_InertLoc_th_cond
import Theorems.hex_13.hex_4b.Thm_GlobalTheory_InertLoc_th_conj
import Theorems.hex_1c.hex_ba.Thm_GlobalTheory_LevOp_level_operators
import Theorems.hex_88.hex_7e.Thm_GlobalTheory_SplitScalar_heisL_apply
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SplitScalar_symplO_zero_right
import Theorems.hex_c0.hex_46.Thm_GlobalTheory_T_splittingCharacters_unramified_offLevels
import Theorems.hex_51.hex_eb.Thm_GlobalTheory_VacFixInert_inert_data
import Theorems.hex_96.hex_df.Thm_GlobalTheory_VacFixInert_r_odd
import Theorems.hex_38.hex_c3.Thm_GlobalTheory_VacFixInert_vacFix_of_inert
import Theorems.hex_9e.hex_00.Thm_GlobalTheory_VacGood_fock_vacua_good
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1600000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
namespace GlobalTheory.DownLift.GenFinite.Inert
open GlobalTheory.Hk3
section Global
open GlobalTheory.InertLoc GlobalTheory.SplitScalar GlobalTheory.FinWeilO
variable {D : D7}
set_option maxHeartbeats 800000
theorem exists_pair (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (P : Pl D.host.E) (hW : IsWeilDatumO ψ S T χS χT om)
    (hP : Formalism.DivisionValues.conjPl P = P) (hfix : VacFix ψ om P) (e : AE D) (he : IsPrimeIdem P e e) :
    ∃ (ϖ : LP D P) (σ : LP D P →+* LP D P) (q : ℕ) (δ : LP D P) (JS : GL (Fin S.rank) (LP D P)) (JT : GL (Fin T.rank) (LP D P))
      (ψ' : AddChar (LP D P) ℂ) (ρ : Matrix (Fin T.rank) (Fin S.rank) (LP D P) → Module.End ℂ (thetaSub ψ S T))
      (ω : Formalism.UG.UJ σ (JS : Matrix (Fin S.rank) (Fin S.rank) (LP D P)) ×
        Formalism.UG.UJ σ (JT : Matrix (Fin T.rank) (Fin T.rank) (LP D P)) →* Module.End ℂ (thetaSub ψ S T))
      (ιS : Formalism.UG.UJ σ (JS : Matrix (Fin S.rank) (Fin S.rank) (LP D P)) →* GA D S)
      (ιT : Formalism.UG.UJ σ (JT : Matrix (Fin T.rank) (Fin T.rank) (LP D P)) →* GA D T)
      (κ : Matrix (Fin T.rank) (Fin S.rank) (LP D P) → WO S T), LocPair ϖ σ q δ JS JT ψ' ρ ω ∧
      (∀ g, ιS g ∈ hyp S P ↔ (g : GL (Fin S.rank) (LP D P)) ∈ Formalism.UG.GLint (Fin S.rank) (Formalism.UG.intL _)) ∧
      (∀ g h (m : thetaSub ψ S T), ((ω (g, h) m : thetaSub ψ S T) : WO S T → ℂ) = om (ιS g, ιT h) m) ∧
      (∀ m : thetaSub ψ S T, LocVac ρ m ↔ IsVacAt ψ S T P m) ∧
      (∀ x (m : thetaSub ψ S T), (ρ x m : WO S T → ℂ) = heisO ψ S T (κ x) m) ∧ (∀ x, IsHalf e (κ x)) ∧
      ∀ u, IsHalf e u → ∃ x, κ x = u := by
  obtain ⟨ϖ, σ, q, π, hU, h2, h, hV⟩ := exists_chart hP he
  obtain ⟨βS, ιS, hS, gS⟩ := hV S
  obtain ⟨βT, ιT, hT, gT⟩ := hV T
  obtain ⟨c, hc⟩ := exists_isGen D P
  have hψ := hW.std
  obtain ⟨δ, ψ', hδ, p1, p2, p3⟩ := exists_delta_psi hU h2 (th ψ h c) (th_conj h hU.1) (by
    obtain ⟨β, -, hβ, -⟩ := hV D.sp.X'
    refine th_cond hψ h hU.2.1 hβ ⟨0, ?_⟩ hc
    have h1 := D.R.m_add_three_le_k
    rw [D.sp.X'_rank, Ranks.rankX', Ranks.r]
    omega)
  let ρ : Matrix (Fin T.rank) (Fin S.rank) (LP D P) → Module.End ℂ (thetaSub ψ S T) := fun x =>
    (heisL ψ S T (kap h βS βT c x)).restrict fun _ hf =>
      GlobalTheory.FinTranslate.isTheta_heisO_fin hψ.1 (h.half_fin (kap_half h x)) hf
  have hρ : ∀ x (m : thetaSub ψ S T), (ρ x m : WO S T → ℂ) = heisO ψ S T (kap h βS βT c x) m := fun _ _ => rfl
  let ω : Formalism.UG.UJ σ (1 : Matrix (Fin S.rank) (Fin S.rank) (LP D P)) ×
      Formalism.UG.UJ σ (1 : Matrix (Fin T.rank) (Fin T.rank) (LP D P)) →* Module.End ℂ (thetaSub ψ S T) :=
    { toFun := fun p => (om (ιS p.1, ιT p.2)).restrict fun _ hf => hW.om_pres _ _ hf
      map_one' := LinearMap.ext fun m => Subtype.ext (by
        show om (ιS 1, ιT 1) m = m
        rw [map_one, map_one, Prod.mk_one_one, map_one, Module.End.one_apply])
      map_mul' := fun p p' => LinearMap.ext fun m => Subtype.ext (by
        show om (ιS (p.1 * p'.1), ιT (p.2 * p'.2)) m = om (ιS p.1, ιT p.2) (om (ιS p'.1, ιT p'.2) m)
        rw [map_mul, map_mul, ← Prod.mk_mul_mk, map_mul, Module.End.mul_apply]) }
  have hω : ∀ g k (m : thetaSub ψ S T), (ω (g, k) m : WO S T → ℂ) = om (ιS g, ιT k) m := fun _ _ _ => rfl
  have hlat := kap_mem_iff h hU.2.1 hS hT hc
  have hvac0 : ∀ m : thetaSub ψ S T, LocVac ρ m ↔
      ∀ u ∈ latO S T (L0c D S) (L0c D T) (fun _ => True), IsHalf e u → heisO ψ S T u m = m := fun m => by
    refine ⟨fun hm u hu hh => ?_, fun hm x hx => Subtype.ext (hm _ ((hlat x).2 hx) (kap_half h x))⟩
    obtain ⟨x, rfl⟩ := kap_surj (βS := βS) (βT := βT) h hc.1 hh
    exact congrArg Subtype.val (hm x ((hlat x).1 hu))
  have hvac : ∀ m : thetaSub ψ S T, LocVac ρ m ↔ IsVacAt ψ S T P m := fun m => by
    rw [hvac0]
    refine ⟨fun hm => ⟨m.2, fun e' f' he' u hu hh => hm u hu ?_⟩, fun hm u hu hh => hm.2 e e he u hu (Or.inl hh)⟩
    obtain ⟨rfl, -⟩ := ((GlobalTheory.IdemSupport.supported_group_and_prime_idempotents S).2.2.1 P e e he).2.2.2.1 e' f' he'
    rwa [h.1.2.1, or_self] at hh
  have hhyp : ∀ {V : HSp D} {β ι}, GrpChart V e σ π β ι → ∀ g, ι g ∈ hyp V P ↔
      g.1 ∈ Formalism.UG.GLint (Fin V.rank) (Formalism.UG.intL (LP D P)) := fun hι g =>
    ⟨fun hg => (hι.2.2.2 g).1 hg.1, fun hg => ⟨(hι.2.2.2 g).2 hg, e, e, he, hι.1 g⟩⟩
  have hone : ∀ (n : ℕ) (i j : Fin n), σ ((1 : Matrix (Fin n) (Fin n) (LP D P)) i j) = (1 : Matrix (Fin n) (Fin n) (LP D P)) j i :=
    fun n i j => by
      rw [Matrix.one_apply, Matrix.one_apply]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij.symm, σ.map_one]
      · rw [if_neg hij, if_neg (Ne.symm hij), σ.map_zero]
  refine ⟨ϖ, σ, q, δ, 1, 1, ψ', ρ, ω, ιS, ιT, kap h βS βT c,
    ⟨hU, odd_of_v_two hU h2, one_mem _, one_mem _, hone _, hone _, hδ, p1, p2, ?_, fun x y => ?_, ?_, fun g k x => ?_,
      fun g k hg hk s hs => ?_⟩, hhyp gS, hω, hvac, hρ, kap_half h, fun u hu => kap_surj h hc.1 hu⟩
  · refine LinearMap.ext fun m => Subtype.ext ?_
    rw [hρ, kap_zero, heisO_zero, Module.End.one_apply]
  · refine LinearMap.ext fun m => Subtype.ext ?_
    rw [Module.End.mul_apply, hρ, hρ, heisO_heisO, symplOH_kap h hS hT, LinearMap.smul_apply, Submodule.coe_smul, hρ, kap_add,
      locH, p3, inv_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  · refine span_vacua hψ h.1.1 h.1.2.1 (fun u hu hh => ?_) _ fun u hh s m hs hm => ?_
    · obtain ⟨x, rfl⟩ := kap_surj (βS := βS) (βT := βT) h hc.1 hh
      refine ⟨kap h βS βT c ((2⁻¹ : LP D P) • x), (hlat _).2 fun i j => mul_mem (mem_intL.2 ?_) ((hlat x).1 hu i j), ?_⟩
      · rw [map_inv₀, h2, inv_one]
      · rw [← kap_add, half_add_half]
    · obtain ⟨x, rfl⟩ := kap_surj (βS := βS) (βT := βT) h hc.1 hh
      exact Submodule.subset_span ⟨x, s, (hvac0 s).2 hs, Subtype.ext hm⟩
  · refine LinearMap.ext fun m => Subtype.ext ?_
    show om (ιS g, ιT k) (heisO ψ S T (kap h βS βT c x) m) = heisO ψ S T (kap h βS βT c _) (om (ιS g, ιT k) m)
    rw [hW.om_heis _ _ _ _ m.2, actO_kap h gS gT]
  · exact Subtype.ext (hfix _ ((hvac s).1 hs) _ ((hhyp gS g).2 hg) _ ((hhyp gT k).2 hk))
end Global
end GlobalTheory.DownLift.GenFinite.Inert
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
namespace GlobalTheory.DownLift.GenFinite.Inert
open GlobalTheory.Hk3
section Global
open GlobalTheory.InertLoc GlobalTheory.SplitScalar GlobalTheory.FinWeilO
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {P : Pl D.host.E} {e : AE D}
theorem gen_killed (hH : HoweUnram) (hW : IsWeilDatumO ψ S T χS χT om) (hP : Formalism.DivisionValues.conjPl P = P) (hfix : VacFix ψ om P)
    (he : IsPrimeIdem P e e) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (hK : ∀ k ∈ hyp S P, om (k, 1) f = f) :
    f ∈ Submodule.span ℂ {φ | ∃ g s, IsVacAt ψ S T P s ∧ (∀ A, CommAt ψ S T e A → A f = 0 → A s = 0) ∧ φ = om (1, g) s} := by
  have : CharZero (LP D P) := algebraRat.charZero _
  obtain ⟨ϖ, σ, q, δ, JS, JT, ψ', ρ, ω, ιS, ιT, κ, hp, hhyp, hω, hvac, hρ, hκ, -⟩ := exists_pair ψ S T χS χT om P hW hP hfix e he
  have h := howe_killed hH hp {B | ∃ A, CommAt ψ S T e A ∧ A f = 0 ∧ ∀ m, (B m : WO S T → ℂ) = A m}
    (by
      rintro B ⟨A, hA, -, hB⟩ x s
      refine Subtype.ext ?_
      rw [hB, hρ, hρ, hB, (hA _ s.2).2 _ (hκ x)])
    ⟨f, hf⟩ (by rintro B ⟨A, -, hA, hB⟩; exact Subtype.ext ((hB _).trans hA))
    fun g hg => Subtype.ext (by rw [hω, map_one]; exact hK _ ((hhyp g).2 hg))
  have h' := Submodule.mem_map_of_mem (f := (thetaSub ψ S T).subtype) h
  rw [Submodule.map_span] at h'
  refine Submodule.span_mono ?_ h'
  rintro _ ⟨_, ⟨g, s, hs, hA, rfl⟩, rfl⟩
  refine ⟨ιT g, s, (hvac s).1 hs, fun A h1 h2 => ?_, ?_⟩
  · exact congrArg Subtype.val (hA (A.restrict fun _ hm => (h1 _ hm).1) ⟨A, h1, h2, fun _ => rfl⟩)
  · rw [Submodule.subtype_apply, hω, map_one]
end Global
end GlobalTheory.DownLift.GenFinite.Inert
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
namespace GlobalTheory.DownLift.GenFinite.Inert
open GlobalTheory.Hk3
section Global
open GlobalTheory.InertLoc GlobalTheory.SplitScalar GlobalTheory.FinWeilO
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {P : Pl D.host.E} {e : AE D}
theorem rel_transfer_at (hW : IsWeilDatumO ψ S T χS χT om) (hP : Formalism.DivisionValues.conjPl P = P) (hfix : VacFix ψ om P)
    (he : IsPrimeIdem P e e) {ι : Type} [Fintype ι] (u : ι → WO S T) (hu : ∀ k, IsHalf e (u k)) (t t' : ι → WO S T → ℂ)
    (ht : ∀ k, IsVacAt ψ S T P (t k)) (ht' : ∀ k, IsVacAt ψ S T P (t' k))
    (hr : ∀ a : ι → ℂ, ∑ k, a k • t k = 0 → ∑ k, a k • t' k = 0) (h0 : ∑ k, heisO ψ S T (u k) (t k) = 0) :
    ∑ k, heisO ψ S T (u k) (t' k) = 0 := by
  have : CharZero (LP D P) := algebraRat.charZero _
  obtain ⟨ϖ, σ, q, δ, JS, JT, ψ', ρ, ω, ιS, ιT, κ, hp, -, -, hvac, hρ, -, hκ⟩ := exists_pair ψ S T χS χT om P hW hP hfix e he
  choose x hx using fun k => hκ _ (hu k)
  have h := rel_transfer hp x (fun k => ⟨t k, (ht k).1⟩) (fun k => ⟨t' k, (ht' k).1⟩) (fun k => (hvac _).2 (ht k))
    (fun k => (hvac _).2 (ht' k)) (fun a ha => Subtype.ext (by
      have := congrArg Subtype.val ha
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this ⊢
      exact hr a this)) (Subtype.ext (by
      simp only [Submodule.coe_sum, hρ, hx]
      exact h0))
  have := congrArg Subtype.val h
  simp only [Submodule.coe_sum, hρ, hx] at this
  exact this
end Global
end GlobalTheory.DownLift.GenFinite.Inert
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenFinite GlobalTheory.DownLift.GenFinite.Inert
open GlobalTheory.Hk3
open GlobalTheory.SplitScalar GlobalTheory.FinWeilO GlobalTheory.IdemSupport
variable {D : D7}
set_option maxHeartbeats 1600000
theorem solution : GlobalTheory.Hk3.HoweUnram → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.LiftRows.Given R F → R.FullP → ∀ (i : Fin D.R.m) (t : T) (Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))) (v : HeightOneSpectrum (𝓞 D.host.F)), v ∈ Sb → (∀ ε, IsPlaceIdem D v ε → ∀ e, IsSplitIdem D e → e * algebraMap (AF D.host.F) (AE D) ε = 0) → (∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → ¬ GlobalTheory.DownLift.GenFinite.Over PP v) → ∀ (f : WO (Vc D i) (Wc D i) → ℂ), GlobalTheory.DownLift.GenFinite.TypeIn R i t Sb f → GlobalTheory.DownLift.GenFinite.CleanIn R i t Sb f → GlobalTheory.DownLift.GenFinite.LikeOff R i t Sb f → f ∈ Submodule.span ℂ (GlobalTheory.DownLift.GenFinite.StepGen R i t (GlobalTheory.DownLift.GenFinite.dropPl Sb v)) := by
  intro hH D G _ _ Pl0 T A Ks _ _ _ R F hG hFP i t Sb v hv hns hoff f hT hCl hL
  classical
  have hC := hG.core
  obtain ⟨Φ, hΦ⟩ := exists_comp D
  obtain ⟨P, rfl, hP⟩ := exists_fixed hns
  obtain ⟨ε, hε, -, hc, hpi⟩ := GlobalTheory.VacFixInert.inert_data hP
  obtain ⟨e, e', he⟩ := exists_isPrimeIdem hΦ P
  obtain ⟨rfl, rfl⟩ := hpi e e' he
  set e := algebraMap (AF D.host.F) (AE D) ε with he_def
  have hee : e * e = e := place_idem hΦ hε
  have hce : cA D e = e := GlobalTheory.IdemSupport.cA_algebraMap ε
  have hgood : Good R t P := fun PP h => by
    refine ⟨fun h' => hoff PP h (by rw [h']; rfl), fun h' => hoff PP h ?_⟩
    have h1 := under_cP PP
    rw [← (isConjPl_iff PP P).1 h'] at h1
    exact congrArg HeightOneSpectrum.asIdeal h1.symm
  have hV : (Vc D i).rank = D.R.r + D.R.t := D.sp.V_rank _ (Nat.le_add_left _ _) i.2
  have hWr : (Wc D i).rank = D.R.r := D.sp.W_rank _ (Nat.le_add_left _ _) i.2
  have unr := GlobalTheory.FixAllGood.unrPl_chrTh ((GlobalTheory.T.splittingCharacters_unramified_offLevels R F hC.lev t P hgood).2 ((i : ℕ) + 1) (by omega) i.2)
      (GlobalTheory.T.splittingCharacters_unramified_offLevels R F hC.lev t P hgood).1
  have hr : Odd D.R.r := GlobalTheory.VacFixInert.r_odd
  have ht : Odd D.R.t := D.R.t_odd
  have hfx : VacFix R.ψ (R.ωP i t) P :=
    GlobalTheory.VacFixInert.vacFix_of_inert R.ψ (R.ωP i t) P (hFP i t).inert
      (by rw [hV, hWr]; have := ht.pos; omega) (by left; rw [hV]; exact hr.add_odd ht) hP unr.1 unr.2
  have hW := (hFP i t).datum
  obtain ⟨n, hβ⟩ := hC.lev.βV i
  have hlev := (GlobalTheory.LevOp.level_operators (Vc D i) (R.βV i) (R.ΛV i) (1 ^ n) (R.datVt i t) hβ P
      (by rw [one_pow, Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top) hgood).1
  have hvP : IsVacAt R.ψ _ _ P (R.vP i t) := by
    have h := (GlobalTheory.VacGood.fock_vacua_good R F hC t P hgood).2.2 i 1
    have e1 : R.ptP i t 1 = R.vP i t := pure_one _ _
    rwa [e1] at h
  have hK : ∀ k ∈ hyp (Vc D i) P, R.ωP i t (k, 1) f = f := fun k hk => by
    obtain ⟨-, a, a', ha, sk⟩ := id hk
    rw [(hpi a a' ha).2] at sk
    rw [hT.2 k (hlev k hk).1 (suppIn_of_suppF hv hε sk), (hlev k hk).2, inv_one, one_smul]
  refine Submodule.span_mono ?_ (gen_killed hH hW hP hfx he hT.1 hK)
  rintro _ ⟨g, s, hs, hA, rfl⟩
  refine ⟨g, s, ⟨hs.1, fun κ hκ hsup => ?_⟩, fun PP a ha tr z hz hov κ hκ hsup => ?_, ⟨hs.1, fun c hc h0 => ?_⟩, rfl⟩
  · have h := hA (R.ωP i t (κ, 1) - (levChi (Vc D i) (R.βV i) (R.datVt i t) κ)⁻¹ • 1)
      ((commSub _ _ _ e).sub_mem (commAt_om hW (suppF_of_drop hsup hε)) ((commSub _ _ _ e).smul_mem _ commAt_one))
      (sub_eq_zero.2 (hT.2 κ hκ (suppIn_of_drop hsup)))
    exact sub_eq_zero.1 h
  · have e1 : ∀ φ, avgW R i t PP a tr z κ φ = (∑ g, (mirC R i PP a tr z g *
        (levChi (Vc D i) (R.βV i) (flagL (R.datVt i t)) (κ g))⁻¹) • R.ωP i t ((κ g)⁻¹, 1)) φ := fun φ => by
      rw [LinearMap.sum_apply]; rfl
    rw [e1]
    refine hA _ ((commSub _ _ _ e).sum_mem fun g _ => ?_) ?_
    · by_cases hg : mirC R i PP a tr z g = 0
      · rw [hg, zero_mul, zero_smul]; exact (commSub _ _ _ e).zero_mem
      · exact (commSub _ _ _ e).smul_mem _
          (commAt_om hW ((suppGroup _ (1 - e)).inv_mem (suppF_of_drop (hsup g hg) hε)))
    · rw [← e1]
      obtain ⟨w, hw, how⟩ := hov
      exact hCl PP a ha tr z hz ⟨w, (mem_dropPl.1 hw).2, how⟩ κ hκ fun g hg => suppIn_of_drop (hsup g hg)
  · have hz : ∀ u : WO (Vc D i) (Wc D i), e • (1 - e) • u = 0 := fun u => by
      rw [smul_smul, mul_sub, mul_one, hee, sub_self, zero_smul]
    have hh : ∀ u : WO (Vc D i) (Wc D i), IsHalf e (e • u) := fun u => by rw [isHalf_iff, smul_smul, hee]
    have hoffu : ∀ u : c.support, OffPl Sb ((1 - e) • (u : WO (Vc D i) (Wc D i))) := fun u => by
      refine ⟨(finSub _ _).smul_mem (1 - e) (hc u u.2).1, fun w hw ε' hε' a b => ?_⟩
      by_cases hwv : w = P.under (𝓞 D.host.F)
      · subst hwv
        rw [placeIdem_unique hε' hε]
        exact congrFun (congrFun (hz u) a) b
      · rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm, (hc u u.2).2 w (mem_dropPl.2 ⟨hwv, hw⟩) ε' hε' a b, mul_zero]
    have hcm : ∀ u : c.support, CommAt R.ψ _ _ e (c u • heisL R.ψ _ _ ((1 - e) • (u : WO (Vc D i) (Wc D i)))) := fun u =>
      (commSub _ _ _ e).smul_mem _ (commAt_heis hW.std hce (hoffu u).1 (hz u))
    have hdec : ∀ φ, (c.sum fun u z => z • heisO R.ψ (Vc D i) (Wc D i) u φ) =
        ∑ u : c.support, heisO R.ψ _ _ (e • (u : WO (Vc D i) (Wc D i)))
          ((c u • heisL R.ψ _ _ ((1 - e) • (u : WO (Vc D i) (Wc D i)))) φ) := fun φ => by
      rw [Finsupp.sum, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : symplO _ _ (e • (u : WO (Vc D i) (Wc D i))) ((1 - e) • (u : WO (Vc D i) (Wc D i))) = 0 := by
        rw [symplO_smul, hce, hz, symplO_zero_right]
      rw [LinearMap.smul_apply, heisO_smul, heisL_apply, ← heisO_add_of_orth _ _ _ h1, ← add_smul, add_sub_cancel, one_smul]
    have hpi' : ∀ e' f', IsPrimeIdem P e' f' → e' = e := fun e' f' h => (hpi e' f' h).1
    rw [hdec] at h0 ⊢
    refine rel_transfer_at hW hP hfx he _ (fun u => hh _) _ _ (fun u => (hcm u).vac hpi' hce hvP)
      (fun u => (hcm u).vac hpi' hce hs) (fun a ha => ?_) h0
    have e1 : ∀ φ, ∑ u : c.support, a u • (c u • heisL R.ψ _ _ ((1 - e) • (u : WO (Vc D i) (Wc D i)))) φ =
        (∑ u : c.support, a u • (c u • heisL R.ψ _ _ ((1 - e) • (u : WO (Vc D i) (Wc D i))))) φ := fun φ => by
      rw [LinearMap.sum_apply]; rfl
    let c' : WO (Vc D i) (Wc D i) →₀ ℂ :=
      ∑ u : c.support, Finsupp.single ((1 - e) • (u : WO (Vc D i) (Wc D i))) (a u * c u)
    have e2 : ∀ φ, (c'.sum fun u z => z • heisO R.ψ (Vc D i) (Wc D i) u φ) =
        ∑ u : c.support, a u • (c u • heisL R.ψ _ _ ((1 - e) • (u : WO (Vc D i) (Wc D i)))) φ := fun φ => by
      rw [← Finsupp.linearCombination_apply ℂ, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finsupp.linearCombination_single, mul_smul]
      rfl
    have hc' : c' ∈ Finsupp.supported ℂ ℂ {u | OffPl Sb u} :=
      Submodule.sum_mem _ fun u _ => Finsupp.single_mem_supported ℂ _ (hoffu u)
    rw [e1]
    refine hA _ ((commSub _ _ _ e).sum_mem fun u _ => (commSub _ _ _ e).smul_mem _ (hcm u)) ?_
    rw [← e1, ← e2]
    exact hL.2 c' (fun u hu => hc' hu) ((e2 _).trans ha)
