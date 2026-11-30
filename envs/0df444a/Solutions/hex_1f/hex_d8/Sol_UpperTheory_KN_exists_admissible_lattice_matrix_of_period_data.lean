-- Prove2me | solution 1 for UpperTheory.KN.exists_admissible_lattice_matrix_of_period_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:32:54.145327+00:00
-- url     : https://prove2.me/submissions/750bc13c-54d5-4eca-8de4-61975eea7180

import Mathlib
import Definitions.hex_53.hex_01.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPres
import Definitions.hex_a7.hex_55.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsGaloisStableLatticeOfPeriodData
import Definitions.hex_4d.hex_ed.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsAdmissibleLatticeMatrixOfPeriodData
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_80.hex_83.Thm_UpperTheory_KN_exists_galois_stable_lattice_of_period_data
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


section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct UpperTheory.KN
private theorem span_pi_submodule_eq_top {O LL : Type} [CommRing O] [Field LL] [Algebra O LL] {m : ℕ} {V : Fin m → Type}
    [∀ k, AddCommGroup (V k)] [∀ k, Module LL (V k)] [∀ k, Module O (V k)]
    (T : ∀ k, Submodule O (V k)) (h : ∀ k, Submodule.span LL (T k : Set (V k)) = ⊤) :
    Submodule.span LL ((Submodule.pi Set.univ T : Submodule O (∀ k, V k)) : Set (∀ k, V k)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hx : x k ∈ Submodule.span LL (T k : Set (V k)) := by rw [h k]; trivial
  have h2 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.single LL V k) hx
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨y, hy, rfl⟩
  intro i _
  by_cases hi : i = k
  · subst hi
    simpa using hy
  · simp [Pi.single_eq_of_ne hi]
private theorem free_of_finitely_generated_pid {O LL : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field LL]
    [Algebra O LL] [IsFractionRing O LL] {V : Type} [AddCommGroup V] [Module LL V] [Module O V]
    [IsScalarTower O LL V] (T : Submodule O V) (h : T.FG) : Module.Free O T := by
  haveI : Module.Finite O T := Module.Finite.iff_fg.mpr h
  haveI : Module.IsTorsionFree O V := Module.IsTorsionFree.trans_faithfulSMul O LL V
  infer_instance
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct UpperTheory.KN
namespace _root_.UpperTheory.KN
theorem _root_.solution :
    ∀ {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
      [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
      {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
      [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
      [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : PeriodData G Qp K₀ K B BdR)
      {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
      {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Algebra O LL] [IsFractionRing O LL] {nn : ℕ}
      (emb : ZMod nn → (K₀ →ₐ[Qp] LL)) (lam : O) (jT : ZMod nn → ℤ → ℤ) (cT : G → Polynomial LL)
      {ι : Type} [Fintype ι] {n : ℕ} (N : ι → (G →* Matrix (Fin n) (Fin n) O))
      {A : Type} [AddCommGroup A] [Module O A] [Module.Finite O A] (j : A →ₗ[O] (ι → Fin n → LL)) (actA : G → A → A)
      {E : Type} [AddCommGroup E] [Module O E] (act : G → E → E) (S : Submodule O E) (q : A →ₗ[O] (E ⧸ S)) (c : O),
      (∀ k, tableLineDegreeTwo.IsFull PD emb lam jT cT (matRep (mapM (algebraMap O LL) (N k)))) →
      Function.Injective j → (∀ g a, j (actA g a) = actN LL N g (j a)) → Function.Surjective q →
      (∀ g a x, q a = Submodule.Quotient.mk x → q (actA g a) = Submodule.Quotient.mk (act g x)) →
      c ≠ 0 → (∀ y : E ⧸ S, c • y = 0) → tableLineDegreeTwo.AdmQ PD emb lam jT cT act S := by
  intro G _ _ Qp K₀ K _ _ _ _ _ _ _ B BdR _ _ _ _ _ _ _ _ _ _ _ PD LL _ _ _ _ O _ _ _ _ _ nn emb lam jT cT
    ι _ n N A _ _ _ j actA E _ _ act S q c hfull hj hact hq hqa hc hcy
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let F : Fin (Fintype.card ι) → tableLineDegreeTwo.FullRep PD emb lam jT cT := fun k =>
    { V := Fin n → LL
      ρ := matRep (mapM (algebraMap O LL) (N (σ k)))
      full := hfull (σ k) }
  let L : ∀ k, Lattice (O := O) (F k).ρ := fun k => stdLatG (IsFractionRing.injective O LL) (N (σ k))
  have hfg : (Submodule.pi Set.univ fun k => (L k).T).FG := Submodule.fg_pi fun k => (L k).fg
  let Λ : Lattice (O := O) (tableLineDegreeTwo.piRep F) :=
    { T := Submodule.pi Set.univ fun k => (L k).T
      stable := fun g x hx k _ => (L k).stable g (x k) (hx k trivial)
      fg := hfg
      free := free_of_finitely_generated_pid (LL := LL) _ hfg
      span := span_pi_submodule_eq_top _ fun k => (L k).span }
  let j' : A →ₗ[O] (∀ k, (F k).V) := LinearMap.pi fun k => (LinearMap.proj (σ k)).comp j
  refine UpperTheory.KN.exists_galois_stable_lattice_of_period_data PD emb lam jT cT F Λ j' actA act S q c ?_ ?_ hq hqa hc hcy
  · intro a b hab
    apply hj
    funext i
    have := congrFun hab (σ.symm i)
    change j a (σ (σ.symm i)) = j b (σ (σ.symm i)) at this
    rwa [Equiv.apply_symm_apply] at this
  · intro g a
    funext k
    change j (actA g a) (σ k) = _
    rw [hact]
    rfl
end _root_.UpperTheory.KN
