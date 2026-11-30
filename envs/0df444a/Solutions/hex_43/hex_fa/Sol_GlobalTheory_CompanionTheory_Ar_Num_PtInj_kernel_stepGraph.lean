-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtInj.kernel_stepGraph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:56:19.336181+00:00
-- url     : https://prove2.me/submissions/1ca7a7ad-0b42-4ffc-883e-0e3797a070cc

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Theorems.hex_0c.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_proj_mem
import Theorems.hex_81.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_proj_sub
import Theorems.hex_00.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_proj_eig
import Theorems.hex_46.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_proj_on
import Theorems.hex_a9.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_sq_res
import Theorems.hex_50.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_smul_fun
import Theorems.hex_9d.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_step_bound
import Theorems.hex_7a.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_mem_flagSub
import Theorems.hex_8a.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_mem_xIdeal_res
import Theorems.hex_fc.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_mem_vanSub
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_mem_xId
import Theorems.hex_e4.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_mem_stepGraph
import Theorems.hex_82.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_exists_unit
import Theorems.hex_54.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_xId_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Num_StepOnto_mem_vanSub
import Theorems.hex_18.hex_28.Thm_GlobalTheory_T_hopf_order_lattice_base
import Theorems.hex_09.hex_d7.Thm_ReciprocityTheory_PGsh_Up_PullbackHopfOrder_mem_augIdeal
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
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj
namespace GlobalTheory.CompanionTheory.Ar.Num.PtInj
theorem _root_.solution : ∀ {o C : Type} [CommRing o] [Field C] [Algebra o C] [IsAlgClosed C] [CharZero C] (RC : Subalgebra o C) (v : Valuation C NNReal), (∀ c, c ∈ RC ↔ v c ≤ 1) → ∀ (p : ℕ) [Fact p.Prime], v (p : C) < 1 → ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F p] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData C F n Sg r s) (w : C) (χ : Sg → F → C) (φ : Equiv.Perm Sg), D.Base RC p w → ∀ AA : HopfOrder (C := C) RC (Fin n → F), AA.carrier.toAddSubgroup = D.M → FStable F AA.carrier → ∀ (σ : MulChar F RC), IsFund p σ → FlagConcl v p AA.carrier (Pi.basisFun F (Fin n)) σ → ∀ e : Sg → ℕ, (∀ τ a, χ τ a = ((σ ^ p ^ e τ) a : RC)) → (∀ τ, σ ^ p ^ e (φ τ) = σ ^ p ^ (e τ + 1)) → (∀ τ, (∀ g ∈ sqIdeal (augIdeal AA.carrier), (g, 0) ∈ D.Th τ) ∧ (∀ (a : F) g m, (g, m) ∈ D.Th τ → ((fun x => g (a • x)), χ τ a • m) ∈ D.Th τ) ∧ ∀ g ∈ eig AA.carrier (σ ^ p ^ e τ), (g, 0) ∈ D.Th τ → g ∈ sqIdeal (augIdeal AA.carrier)) → ∀ τ i, (D.stepGraph (φ τ) (χ (φ τ)) i).comap (AddMonoidHom.inl _ _) = powSpan RC p (D.xId (χ τ) i) := by
  intro o C _ _ _ _ _ RC v hRC p _ hp1 F _ _ _ _ n Sg r s D w χ φ hB AA hM hFs σ hσ hfl e hχ hφ hTh τ i
  have hpt := GlobalTheory.T.hopf_order_lattice_base RC v hRC p hp1 D w χ φ hB AA hM hFs σ hσ hfl e hχ hφ hTh (φ τ) i
  obtain ⟨c, δ, hc, -, hlen⟩ := hfl
  have hv : v.Integers RC :=
    ⟨Subtype.val_injective, fun x => (hRC _).1 x.2, fun {c} hc => ⟨⟨c, (hRC c).2 hc⟩, rfl⟩⟩
  obtain ⟨u, hu, hcard⟩ := exists_unit RC v hRC p hp1 F
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hMD : ∀ g, g ∈ D.M ↔ g ∈ AA.carrier := by
    intro g
    rw [← hM]
    rfl
  have hle : ∀ g ∈ D.M, ∀ x, g x ∈ RC := fun g hg x =>
    (AddSubgroup.mem_pi _).1 (hB.M_le hg) x trivial
  set s₀ := e τ with hs₀
  set σ' := σ ^ p ^ (s₀ + 1) with hσ'
  have hχ' : ∀ a, χ (φ τ) a = ((σ' a : RC) : C) := fun a => by rw [hχ (φ τ) a, hφ τ]
  have hχ0 : ∀ a, χ τ a = (((σ ^ p ^ s₀) a : RC) : C) := hχ τ
  have hpow : ∀ a, χ τ a ^ p = χ (φ τ) a := by
    intro a
    rw [hχ0, hχ', hσ', pow_succ, pow_mul, MulChar.pow_apply' _ hp0]
    rfl
  obtain ⟨hH1, hH2, hH3⟩ := hTh (φ τ)
  rw [hφ τ] at hH3
  obtain ⟨hth1, -, -⟩ := hB.th (φ τ)
  have hTproj : ∀ g, (g, (0 : Fin (r (φ τ)) → C)) ∈ D.Th (φ τ) →
      (proj σ' g, (0 : Fin (r (φ τ)) → C)) ∈ D.Th (φ τ) := by
    intro g hg
    refine proj_mem ((D.Th (φ τ)).comap (AddMonoidHom.inl _ _)) σ' hu ?_ ?_ hg
    · intro a g hg
      have := ((hB.stable (φ τ) a a.2).2.2) (g, 0) hg
      have e1 : (a : C) • (g, (0 : Fin (r (φ τ)) → C)) =
          ((fun x => algebraMap RC C a * g x), 0) := by
        ext <;> simp [Algebra.smul_def]
      rw [e1] at this
      exact this
    · intro a g hg
      have := hH2 a g 0 hg
      rw [smul_zero] at this
      exact this
  have hMproj : ∀ g ∈ AA.carrier, proj σ' g ∈ AA.carrier := fun g hg =>
    proj_mem AA.carrier.toAddSubgroup σ' hu (fun a g hg => by
      rw [smul_fun]; exact AA.carrier.smul_mem a hg) hFs hg
  have hxid := fun (s' : ℕ) (σ₁ : MulChar F RC) (χ₁ : F → C) (h₁ : ∀ a, χ₁ a = (σ₁ a : RC))
    (h₂ : σ₁ = σ ^ p ^ s') (t : C) =>
    xId_iff RC D hle AA.carrier hMD i σ₁ χ₁ h₁ (c i s') (by rw [h₂]; exact (hc i s').2.2.1) t
  have hxid' := hxid (s₀ + 1) σ' (χ (φ τ)) hχ' rfl
  have hxid₀ := hxid s₀ (σ ^ p ^ s₀) (χ τ) hχ0 rfl
  apply le_antisymm
  · intro t ht
    have ht' : (t, (0 : Fin (r (φ τ)) → C)) ∈ D.stepGraph (φ τ) (χ (φ τ)) i := ht
    obtain ⟨g, hgTh, hgx⟩ := (mem_stepGraph D _ _ _ _ _).1 ht'
    obtain ⟨hgM, hg0⟩ := (hth1 g).1 ⟨0, hgTh⟩
    obtain ⟨k, rfl⟩ := (hxid' t).1 ((mem_xId D _ _ _).2 ⟨g, hgM, hgx⟩)
    set c' := c i (s₀ + 1) with hc'
    let a₁ : flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1) → C :=
      fun x => (c' : C) * ((σ' ((x : Fin n → F) i) : RC) : C)
    have hx1 : c' ∈ xIdeal (stepOrderRes AA.carrier (flagSub (Pi.basisFun F (Fin n)) i)
        (Pi.basisFun F (Fin n) i)) σ' := by
      rw [(hc i (s₀ + 1)).2.2.1]
      exact Ideal.mem_span_singleton_self _
    have ha₁ : a₁ ∈ eig (AA.carrier.map (LinearMap.funLeft RC C (Subtype.val :
        flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1) → (Fin n → F)))) σ' := by
      obtain ⟨g', hg', h'⟩ := (mem_xIdeal_res AA.carrier i σ' c').1 hx1
      refine ⟨⟨g', hg', funext fun x => h' x.1 x.2⟩, fun a x => ?_⟩
      show (c' : C) * ((σ' (a * (x : Fin n → F) i) : RC) : C) = _
      rw [map_mul]
      show _ = ((σ' a : RC) : C) * ((c' : C) * ((σ' ((x : Fin n → F) i) : RC) : C))
      push_cast
      ring
    have h01 : flagSub (Pi.basisFun F (Fin n)) i ≤ flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1) := by
      intro x hx
      exact mem_flagSub.2 fun l hl => mem_flagSub.1 hx l (by omega)
    have hprojS : ∀ g, (g, (0 : Fin (r (φ τ)) → C)) ∈ D.Th (φ τ) →
        proj σ' g ∈ sqIdeal (augIdeal AA.carrier) := by
      intro g hg
      obtain ⟨hgM, hg0⟩ := (hth1 g).1 ⟨0, hg⟩
      exact hH3 _ ⟨hMproj g ((hMD g).1 hgM), proj_eig σ' hg0⟩ (hTproj g hg)
    have hker : ∀ g ∈ augIdeal AA.carrier, (∀ x ∈ flagSub (Pi.basisFun F (Fin n)) i, g x = 0) →
        ∃ r : RC, ∃ g' ∈ sqIdeal (augIdeal AA.carrier),
          ∀ x : flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1),
            proj σ' g (x : Fin n → F) = algebraMap RC C r * a₁ x + g' (x : Fin n → F) := by
      intro g hg hgv
      obtain ⟨hgA, hgA0⟩ := PullbackHopfOrder.mem_augIdeal.1 hg
      obtain ⟨m, hm⟩ := (hth1 g).2 ⟨(hMD g).2 hgA, hgA0⟩
      have hmk : m ∈ D.kk (φ τ) i := ⟨(g, m), ⟨hm, mem_vanSub.2 hgv, trivial⟩, rfl⟩
      rw [← hpt] at hmk
      obtain ⟨⟨t, m'⟩, hst, rfl⟩ := hmk
      obtain ⟨g3, hg3, hg3x⟩ := (mem_stepGraph D _ _ _ _ _).1 hst
      obtain ⟨hg3M, hg30⟩ := (hth1 g3).1 ⟨_, hg3⟩
      obtain ⟨r₁, rfl⟩ := (hxid' t).1 ((mem_xId D _ _ _).2 ⟨g3, hg3M, hg3x⟩)
      have hd : (g - g3, (0 : Fin (r (φ τ)) → C)) ∈ D.Th (φ τ) := by
        have := (D.Th (φ τ)).sub_mem hm hg3
        simpa using this
      refine ⟨r₁, proj σ' (g - g3), hprojS _ hd, fun x => ?_⟩
      have e1 : proj σ' g3 (x : Fin n → F) = g3 x := by
        refine proj_on σ' hcard
          (flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1) : Set (Fin n → F)) (fun a y hy => ?_) x.2
        have hy' : (a : F) • y ∈ flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1) :=
          Submodule.smul_mem _ _ hy
        rw [hg3x _ hy', hg3x y hy, hχ', hχ']
        show _ * ((σ' ((a : F) * y i) : RC) : C) = _
        rw [map_mul]
        show _ = ((σ' (a : F) : RC) : C) * _
        push_cast
        ring
      rw [proj_sub, e1, hg3x x.1 x.2, hχ']
      show _ = ((r₁ : C) * ((c' : C) * ((σ' ((x : Fin n → F) i) : RC) : C))) + _
      push_cast
      ring
    have hS₁ : proj σ' g ∈ sqIdeal (augIdeal AA.carrier) := hprojS g hgTh
    have hres : k • a₁ = LinearMap.funLeft RC C (Subtype.val :
        flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1) → (Fin n → F)) (proj σ' g) := by
      funext x
      have e1 : proj σ' g (x : Fin n → F) = g x := by
        refine proj_on σ' hcard
          (flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1) : Set (Fin n → F)) (fun a y hy => ?_) x.2
        have hy' : (a : F) • y ∈ flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1) :=
          Submodule.smul_mem _ _ hy
        rw [hgx _ hy', hgx y hy, hχ', hχ']
        show _ * ((σ' ((a : F) * y i) : RC) : C) = _
        rw [map_mul]
        show _ = ((σ' (a : F) : RC) : C) * _
        push_cast
        ring
      show (k : C) * ((c' : C) * ((σ' ((x : Fin n → F) i) : RC) : C)) = proj σ' g (x : Fin n → F)
      rw [e1, hgx x.1 x.2, hχ']
      ring
    have hbound := step_bound hv hFs AA.mul_mem σ' hu hcard h01 a₁ ha₁ hker
      (hlen ((i : ℕ) + 1) s₀) (hlen i s₀) k (by rw [hres]; exact sq_res _ rfl _ hS₁)
    have hδ : ∀ (l : Fin n), δ l s₀ ≠ 0 := by
      intro l h0
      have h1 := (hc l s₀).2.2.2.2.1
      rw [h0, zero_mul] at h1
      exact (hc l s₀).1 (pow_eq_zero_iff hp0 |>.1 h1)
    have hvδ : ∀ l, v (algebraMap RC C (δ l s₀)) ≠ 0 := fun l =>
      (Valuation.ne_zero_iff v).2 (fun h => hδ l (Subtype.ext h))
    have hfilter : Finset.univ.filter (fun l : Fin n => (l : ℕ) < (i : ℕ) + 1) =
        insert i (Finset.univ.filter (fun l : Fin n => (l : ℕ) < (i : ℕ))) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hfilter, Finset.prod_insert (by simp)] at hbound
    have hY : (∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < (i : ℕ)),
        v (algebraMap RC C (δ l s₀))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hvδ l
    have hkle : v (algebraMap RC C k) ≤ v (algebraMap RC C (δ i s₀)) :=
      le_of_mul_le_mul_right hbound (pos_iff_ne_zero.2 hY)
    have hδC : ((δ i s₀ : RC) : C) ≠ 0 := fun h => hδ i (Subtype.ext h)
    have hu' : (k : C) / (δ i s₀ : RC) ∈ RC := by
      refine (hRC _).2 ?_
      rw [map_div₀]
      exact div_le_one_of_le₀ hkle zero_le
    have hcs : ((c i s₀ : RC) : C) ∈ D.xId (χ τ) i := (hxid₀ _).2 ⟨1, by simp⟩
    have hcp : ((c i s₀ : RC) : C) ^ p = (δ i s₀ : RC) * (c' : C) := by
      have := congrArg (Subtype.val) (hc i s₀).2.2.2.2.1
      simpa using this
    refine AddSubgroup.subset_closure ⟨(k : C) / (δ i s₀ : RC), hu', _, ⟨_, hcs, rfl⟩, ?_⟩
    simp only [smul_eq_mul]
    rw [hcp]
    field_simp
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, ha, _, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨g, hgM, hg⟩ := (mem_xId D _ _ _).1 hy
    have hz : (0 : Fin n → F) ∈ flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1) := Submodule.zero_mem _
    have hχz : χ τ 0 = 0 := by
      rw [hχ0, MulChar.map_nonunit _ not_isUnit_zero]
      rfl
    have hg0 : g 0 = 0 := by
      have := hg 0 hz
      simpa [hχz] using this
    have hgA : g ∈ augIdeal AA.carrier := PullbackHopfOrder.mem_augIdeal.2 ⟨(hMD g).1 hgM, hg0⟩
    have hgpow : ∀ m : ℕ, g ^ (m + 1) ∈ augIdeal AA.carrier := by
      intro m
      induction m with
      | zero => simpa using hgA
      | succ m ih =>
        obtain ⟨h1, h2⟩ := PullbackHopfOrder.mem_augIdeal.1 ih
        rw [pow_succ]
        exact PullbackHopfOrder.mem_augIdeal.2 ⟨AA.mul_mem _ _ h1 ((hMD g).1 hgM), by simp [hg0]⟩
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    have hS : g ^ (m + 2) ∈ sqIdeal (augIdeal AA.carrier) :=
      Submodule.subset_span ⟨g, hgA, g ^ (m + 1), hgpow m, by rw [pow_succ' g (m + 1)]⟩
    have hS' : (⟨a, ha⟩ : RC) • g ^ (m + 2) ∈ sqIdeal (augIdeal AA.carrier) :=
      Submodule.smul_mem _ _ hS
    refine (mem_stepGraph D _ _ _ _ _).2 ⟨_, hH1 _ hS', fun x hx => ?_⟩
    have e1 : ((⟨a, ha⟩ : RC) • g ^ (m + 2)) x = a * g x ^ (m + 2) := rfl
    rw [e1, hg x hx, ← hpow, mul_pow, smul_eq_mul]
    ring
end GlobalTheory.CompanionTheory.Ar.Num.PtInj
