-- Prove2me | Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:34:28.829064+00:00
-- url     : https://prove2.me/theorems/1c579c6a-0a54-51fd-a359-220d9d8ffb62
-- title:
--   Pend Tie
-- statement:
--   Definitions and structural lemmas for Pend Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_d4.hex_8c.Thm_Formalism_L2_NG_IsLabelOf_unique
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_b3.hex_fa.Thm_GlobalTheory_GoodCharsCompare_Tr_unique
import Theorems.hex_7f.hex_f5.Thm_GlobalTheory_IsLogBounded_conj
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e2.hex_25.Thm_PI_GreenLabelMapW_charpoly_fin_one
import Theorems.hex_f7.hex_53.Thm_PI_GreenLabelMapW_isCuspidal_fin_one
import Theorems.hex_5b.hex_ac.Thm_ReciprocityTheory_Ty_Fin_CuspIso_symm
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
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Polynomial CategoryTheory
namespace Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
section Pick
variable {K : Type} [Field K]
def pickPoly (Q : K[X] → Prop) : K[X] := open Classical in if h : ∃ P, Q P then Classical.choose h else X
theorem pickPoly_spec {Q : K[X] → Prop} (h : ∃ P, Q P) : Q (pickPoly Q) := by
  classical
  unfold pickPoly
  rw [dif_pos h]
  exact Classical.choose_spec h
theorem pickPoly_eq {Q : K[X] → Prop} {P : K[X]} (hP : Q P) (hu : ∀ P', Q P' → P' = P) : pickPoly Q = P :=
  hu _ (pickPoly_spec ⟨P, hP⟩)
end Pick
section GreenO
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem hasCuspLabel_iso (cv : LabelConv K) {ι : Type} [Fintype ι] [DecidableEq ι] {τ τ' : FDRep ℂ (GL ι K)}
    (i : τ ≅ τ') (P : K[X]) : HasCuspLabel cv τ P ↔ HasCuspLabel cv τ' P := by
  have h : ∀ γ, LinearMap.trace ℂ τ (τ.ρ γ) = LinearMap.trace ℂ τ' (τ'.ρ γ) :=
    fun γ => congrFun (FDRep.char_iso i) γ
  unfold HasCuspLabel
  simp only [h]
theorem isCuspidal_fin_one (τ : FDRep ℂ (GL (Fin 1) K)) : IsCuspidal K τ := by
  intro s b hb hs
  have := Fintype.card_le_of_surjective b hb
  simp only [Fintype.card_fin] at this
  omega
theorem charpoly_fin_one (M : Matrix (Fin 1) (Fin 1) K) : M.charpoly = X - Polynomial.C (M 0 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
theorem hasCuspLabel_one (cv : LabelConv K) (τ : FDRep ℂ (GL (Fin 1) K)) (x : K) (hx : x ≠ 0)
    (htr : ∀ (γ : GL (Fin 1) K) (m : ℕ),
      cv.gen 1 ^ m = algebraMap K (AlgebraicClosure K) (Matrix.det (γ : Matrix (Fin 1) (Fin 1) K)) →
      LinearMap.trace ℂ τ (τ.ρ γ) = cv.ι (algebraMap K (AlgebraicClosure K) x) ^ m) :
    HasCuspLabel cv τ (X - Polynomial.C x) := by
  refine ⟨monic_X_sub_C x, irreducible_X_sub_C x, ?_, by simp, ?_⟩
  · intro h
    apply hx
    have := congrArg (fun p : K[X] => p.coeff 0) h
    simpa using this
  · intro y hy γ _ z hz m hm
    have hy' : y = algebraMap K (AlgebraicClosure K) x := by
      simpa [sub_eq_zero] using hy
    rw [charpoly_fin_one] at hz
    have hz' : z = algebraMap K (AlgebraicClosure K) ((γ : Matrix (Fin 1) (Fin 1) K) 0 0) := by
      simpa [sub_eq_zero] using hz
    simp only [Fintype.card_fin] at hm
    simp only [Fintype.card_fin, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, Nat.sub_self, one_mul]
    rw [hy', htr γ m (by rw [hm, hz', Matrix.det_fin_one])]
def greenO (cv : LabelConv K) (hC : CuspParam K cv) : LabelMap K cv where
  lab d τ := pickPoly (HasCuspLabel cv τ)
  lab_iso d τ τ' h := congrArg pickPoly (funext fun P => propext (hasCuspLabel_iso cv h.some P))
  lab_spec d τ hd hs hc := by
    obtain ⟨h1, h2, h3, h4, -⟩ := pickPoly_spec ((hC d hd).1 τ hs hc).1.exists
    exact ⟨h1, h2, h3, by simpa using h4⟩
  lab_inj d τ τ' hd hs hc hs' hc' he := by
    have a := pickPoly_spec ((hC d hd).1 τ hs hc).1.exists
    have b := pickPoly_spec ((hC d hd).1 τ' hs' hc').1.exists
    have he' : pickPoly (HasCuspLabel cv τ) = pickPoly (HasCuspLabel cv τ') := he
    rw [he'] at a
    exact (hC d hd).2.2 τ τ' _ hs hc hs' hc' a b
  lab_one τ x hs hx htr := by
    have hL := hasCuspLabel_one cv τ x hx htr
    exact pickPoly_eq hL fun P' hP' => ((hC 1 le_rfl).1 τ hs (isCuspidal_fin_one τ)).1.unique hP' hL
end GreenO
section Conv
variable {D : D7} {jE : D.host.E →+* Formalism.L2.Host.Qb}
def convOf (T : Formalism.L2.NormalizedTypesCompatibility D jE) (k : Fin 2) :
    haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    LabelConv (ZMod (D.host.g k)) :=
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  Formalism.L2.NT.convC (D.ntypes.teichC k) (D.ntypes.teichC_inj k) (T.ζ k) (T.ζ_gen k)
end Conv
section Comparison₂
structure LzTieC {g : ℕ} [Fact g.Prime] {C : LabelConv (ZMod g)} (O : LabelMap (ZMod g) C) (L : LzData g) where
  rep : ∀ {a : ℕ}, L.Irr a → FDRep ℂ (GL (Fin a) (ZMod g))
  rep_simple : ∀ {a : ℕ} (τ : L.Irr a), Simple (rep τ)
  rep_surj : ∀ {a : ℕ} (σ : FDRep ℂ (GL (Fin a) (ZMod g))), Simple σ → ∃ τ, RepIso σ.ρ (rep τ).ρ
  idem_eq : ∀ {a : ℕ} (τ : L.Irr a), L.idem τ = zIdem (rep τ)
  lab_eq : ∀ {a : ℕ} (τ : L.Irr a), 1 ≤ a → HasLabelO O (rep τ) (L.lab τ)
  real : ∀ {a : ℕ}, L.Rep a → FDRep ℂ (GL (Fin a) (ZMod g))
  real_ext : ∀ {a : ℕ} (R R' : L.Rep a), RepIso (real R).ρ (real R').ρ → R = R'
  real_ofIrr : ∀ {a : ℕ} (τ : L.Irr a), RepIso (real (L.ofIrr τ)).ρ (rep τ).ρ
  cons_iff : ∀ {a : ℕ} (R : L.Rep a) (σ : L.Irr a), L.cons R σ ↔ IsConstituent (rep σ) (real R).ρ
  real_hc : ∀ {a b : ℕ} (τ : L.Irr a) (τ' : L.Irr b), 1 ≤ a → 1 ≤ b →
    RepIso (real (L.hc τ τ')).ρ (hcRep (ZMod g) (twoBlock (a + b) a) (pairRep (rep τ) (rep τ')))
  hc_zero_left : ∀ {b : ℕ} (τ : L.Irr 0) (τ' : L.Irr b),
    L.hc τ τ' = L.ofIrr (castIrr L (Nat.zero_add b).symm τ')
  hc_zero_right : ∀ {a : ℕ} (τ : L.Irr a) (τ' : L.Irr 0), L.hc τ τ' = L.ofIrr τ
variable {Γ : Type} [Group Γ] [Fintype Γ]
theorem zIdem_eq_of_repIso {τ σ : FDRep ℂ Γ} (h : RepIso τ.ρ σ.ρ) : zIdem τ = zIdem σ := by
  obtain ⟨e, he⟩ := h
  have hρ : ∀ γ, σ.ρ γ = e.conj (τ.ρ γ) := by
    intro γ
    ext v
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    have h1 := he γ (e.symm v)
    rw [LinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  unfold zIdem
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hρ, LinearMap.trace_conj', LinearEquiv.finrank_eq e]
variable {g : ℕ} [Fact g.Prime] {C : LabelConv (ZMod g)} {O : LabelMap (ZMod g) C} {L : LzData g}
theorem LzTieC.rep_inj (t : LzTieC O L) {a : ℕ} (τ σ : L.Irr a) (h : RepIso (t.rep τ).ρ (t.rep σ).ρ) :
    τ = σ := by
  by_contra hne
  have he : L.idem τ = L.idem σ := by rw [t.idem_eq, t.idem_eq, zIdem_eq_of_repIso h]
  have h0 := L.idem_orth τ σ hne
  rw [← he, L.idem_idem] at h0
  exact L.idem_ne τ h0
def LzTieC.toLzTie (t : LzTieC O L) : LzTie O L where
  rep := t.rep
  rep_simple := t.rep_simple
  rep_inj := t.rep_inj
  rep_surj := t.rep_surj
  idem_eq := t.idem_eq
  lab_eq τ ha := t.lab_eq τ ha
  real := t.real
  real_ext := t.real_ext
  real_ofIrr := t.real_ofIrr
  cons_iff := t.cons_iff
  real_hc := t.real_hc
  hc_zero_left := t.hc_zero_left
  hc_zero_right := t.hc_zero_right
end Comparison₂
section Pend
variable {D : D7} {jE : D.host.E →+* Formalism.L2.Host.Qb}
def PendingDataCompatible (T : Formalism.L2.NormalizedTypesCompatibility D jE) (P : Pend D) : Prop :=
  ∀ k : Fin 2, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    Nonempty (LzTieC (T.O k) (P.lz k))
end Pend
section Ser
def SerBridge {g : ℕ} [Fact g.Prime] (cv : LabelConv (ZMod g)) (r : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (ρ : I → FDRep ℂ (GL (Fin r) (ZMod g))),
    (∀ i, Simple (ρ i)) → (∀ i j, RepIso (ρ i).ρ (ρ j).ρ → i = j) →
    (∀ σ : FDRep ℂ (GL (Fin r) (ZMod g)), Simple σ → ∃ i, RepIso σ.ρ (ρ i).ρ) →
    ∀ f, Formalism.L2.NT.eSerC cv.ι cv.gen r f =
      ∑ i, (open Classical in if HasLabel cv (ρ i) f then zIdem (ρ i) else 0)
variable {g : ℕ} [Fact g.Prime] {C : LabelConv (ZMod g)} {O : LabelMap (ZMod g) C} {L : LzData g}
variable {D : D7} {jE : D.host.E →+* Formalism.L2.Host.Qb}
end Ser
end Formalism.L2.PT
end
namespace Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
end Formalism.L2.PT


