-- Prove2me | Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:46.942259+00:00
-- url     : https://prove2.me/theorems/cef161dc-59d3-5bb4-b748-79047b78ccac
-- title:
--   Exists Above Ne
-- statement:
--   Definitions and structural lemmas for Exists Above Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsAboveNe.lean

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2f.hex_43.Thm_Formalism_L2_Col_DecoSet_up_val
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_c8.hex_27.Thm_Formalism_L2_Col_T_notMem_vGs
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a0.hex_27.Thm_GlobalTheory_BranchFormula_expOf_apply
import Theorems.hex_81.hex_99.Thm_GlobalTheory_BranchFormula_splitLast_X_lastCol
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_BranchFormula_splitLast_X_lastRow
import Theorems.hex_23.hex_37.Thm_GlobalTheory_BranchFormula_splitLast_X_up
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_KerT_Hyp_T_mem
import Theorems.hex_85.hex_6d.Thm_GlobalTheory_Mem_Col2_LevLaws_mv_dia
import Theorems.hex_86.hex_ec.Thm_GlobalTheory_Mem_Col2_LevLaws_ufGL_mulVec
import Theorems.hex_df.hex_62.Thm_GlobalTheory_Mem_Col2_PtY_mv_dia
import Theorems.hex_c6.hex_cd.Thm_GlobalTheory_Mem_Col2_ne_of_T_notMem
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BranchFormula.expOf_apply
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastCol
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastRow
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_up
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
namespace GlobalTheory.LvT.Built.Model
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
section Split
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
def offY (y : Ys X n) : Setoid (PtY ST SG Q y) where
  r p q := SameOff ST p.1.1.deco.1.N q.1.1.deco.1.N ∧ p.1.1.deco.1.be = q.1.1.deco.1.be ∧ p.1.1.fr = q.1.1.fr ∧ p.1.2 = q.1.2
  iseqv := ⟨fun _ => ⟨fun _ _ => rfl, rfl, rfl, rfl⟩,
    fun h => ⟨fun w hw => (h.1 w hw).symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩,
    fun h h' => ⟨fun w hw => (h.1 w hw).trans (h'.1 w hw), h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩⟩
theorem off_mv (y : Ys X n) (p : PtY ST SG Q y) (d : DecoSet X.E n ST SG) (h1 : SameOff ST p.1.1.deco.1.N d.1.N)
    (h2 : p.1.1.deco.1.be = d.1.be) : (offY y).r p (p.mv d) := by
  classical
  by_cases h : (∀ (P : Q) (x : Sp X.E n), p.1.1.1.2 P x ∈ d.1.at P.1 ↔ x ∈ stdAt X.E n P.1) ∧ p.1.2 ∈ y.ys d.1.N
  · rw [show p.mv d = ⟨(⟨(d, p.1.1.1.2), h.1⟩, p.1.2), h.2⟩ from dif_pos h]
    exact ⟨h1, h2, rfl, rfl⟩
  · rw [show p.mv d = p from dif_neg h]
theorem ok_repl {d : Deco X.E n ST SG} (hd : d.Ok) {e : Deco X.E n ST ∅} (he : e.Ok)
    (hG : ∀ w : SG, localization₂ w.1.asIdeal d.N = localization₂ w.1.asIdeal e.N) : Deco.Ok (⟨e.N, e.f, d.be⟩ : Deco X.E n ST SG) := by
  let d0 : Deco X.E n ∅ SG := ⟨d.N, fun P => absurd P.2 (Finset.notMem_empty _), d.be⟩
  have h0 : d0.Ok := ⟨hd.lat, hd.uni, fun P => absurd P.2 (Finset.notMem_empty _), fun P => absurd P.2 (Finset.notMem_empty _),
    fun P => absurd P.2 (Finset.notMem_empty _), fun P => absurd P.2 (Finset.notMem_empty _), hd.be_add, hd.be_smul, hd.be_off,
    hd.be_surj, hd.be_ker⟩
  have h1 := GlobalTheory.GO.decoration_admissible_of_localization_eq h0 he.lat he.uni (fun P => absurd P.2 (Finset.notMem_empty _)) hG
  exact ⟨he.lat, he.uni, he.f_add, he.f_smul, he.f_off, he.f_ne, h1.be_add, h1.be_smul, h1.be_off, h1.be_surj, h1.be_ker⟩
theorem exists_uf (γ : GL (Fin n) X.E) (h : (γ : Matrix (Fin n) (Fin n) X.E)ᴴ * (γ : Matrix (Fin n) (Fin n) X.E) = 1) :
    ∃ g : UF X.E n, ufGL X.E n g = γ := by
  refine ⟨⟨(Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv, fun x y => ?_⟩, ?_⟩
  · show hStd X.E n (γ.1 *ᵥ x) (γ.1 *ᵥ y) = hStd X.E n x y
    have e : ∀ a b : Fin n → X.E, hStd X.E n a b = star a ⬝ᵥ b := fun _ _ => rfl
    rw [e, e, star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, vecMul_one]
  · apply Units.ext
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, LevLaws.ufGL_mulVec]
    rfl
def splitY (T : ℕ) (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG)
    (Θ : β → LevQFam X.E X.K n Q) (pref : DecoF X.E n ST SG Q → Prop) (hP : ∀ P : ST, MoveHyp ST SG P)
    (hQ : ∀ (P : ST) (w : Q), w.1 ≠ P.1 ∧ w.1 ≠ conjPrime₂ P.1)
    (hy : ∀ N N', SameOff ST N N' → y.ys N = y.ys N')
    (h1 : ∀ P ∈ ST, (T : 𝓞 X.E) ∈ P.asIdeal) (h2 : ∀ P ∈ ST, (T : 𝓞 X.E) ∉ P.asIdeal ^ 2) :
    Split (tdatY ST T y β Λ Θ pref) T where
  off _ := offY y
  off_act b g d d' h := by
    refine ⟨fun w hw => ?_, ?_, ?_, ?_⟩
    · ext x
      change x ∈ localization₂ w.asIdeal (gmap g.1.1 d.1.1.deco.1.N) ↔ x ∈ localization₂ w.asIdeal (gmap g.1.1 d'.1.1.deco.1.N)
      rw [mem_localization_gmap, mem_localization_gmap, h.1 w hw]
    · change (d.1.1.deco.1.act g.1.1 g.2.1.1).be = (d'.1.1.deco.1.act g.1.1 g.2.1.1).be
      simp only [Deco.act, h.2.1]
    · funext P
      change g.1.1 * d.1.1.fr P * _ = g.1.1 * d'.1.1.fr P * _
      rw [h.2.2.1]
    · change (fun v => g.1.1 v) '' d.1.2 = (fun v => g.1.1 v) '' d'.1.2
      rw [h.2.2.2]
  off_lat _ _ _ h := h.1
  ext b d d' h e := by
    have eN : d.1.1.deco.1.N = d'.1.1.deco.1.N := (congrArg Deco.N e :)
    have ef : d.1.1.deco.1.f = d'.1.1.deco.1.f := (congrArg Deco.f e :)
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (Subtype.ext (Deco.ext eN ef h.2.1)) h.2.2.1)) h.2.2.2)
  surj b d e he hs := by
    refine ⟨⟨(⟨(⟨_, ok_repl d.1.1.deco.2 he fun w => hs _ fun P hP' => (hP ⟨P, hP'⟩).sg w⟩, d.1.1.fr), fun P x => ?_⟩, d.1.2), ?_⟩,
      ⟨hs, rfl, rfl, rfl⟩, Deco.ext rfl rfl (funext fun w => absurd w.2 (Finset.notMem_empty _))⟩
    · have := hs P.1 fun P' hP' => hQ ⟨P', hP'⟩ P
      change _ ∈ localization₂ P.1.asIdeal e.N ↔ _
      rw [← this]
      exact d.1.1.2 P x
    · change d.1.2 ∈ y.ys e.N
      rw [← hy _ _ hs]
      exact d.2
  off_up b d P x hx hf := by
    have e := DecoSet.up_val d.1.1.deco P (hP P) (h1 _ P.2) (h2 _ P.2) hx hf
    refine off_mv y d _ (fun w hw => ?_) (by rw [e]; rfl)
    rw [e]
    exact ((upN_spec d.1.1.deco.2.lat d.1.1.deco.2.uni P.1 (hP P).ne hx).2.2.1 w (hw _ P.2).1 (hw _ P.2).2).localization_eq.symm
  off_dn b d P g _ := by
    show (offY y).r d (d.mv (d.1.1.deco.dn P g))
    unfold DecoSet.dn
    split_ifs with h
    · exact off_mv y d _ (fun w hw =>
        ((d.1.1.deco.2.dnN_spec P (hP P).ne).2.2.1 w (hw _ P.2).1 (hw _ P.2).2).localization_eq.symm) rfl
    · exact off_mv y d _ (fun _ _ => rfl) rfl
  off_dia b d P a := off_mv y d _ (fun _ _ => rfl) rfl
  dia_deco b d P P' a h := by
    classical
    show (d.mv (DecoSet.dia1 P a d.1.1.deco)).1.1.deco.1.f P' = d.1.1.deco.1.f P'
    unfold DecoSet.dia1
    rw [LevLaws.mv_dia]
    funext x
    show ((Pi.mulSingle P a : DiaG X.E ST) P').1 * _ = _
    rw [Pi.mulSingle_eq_of_ne h, Units.val_one, one_mul]
  gam_surj b γ h := by
    obtain ⟨g, hg⟩ := exists_uf γ h
    exact ⟨(g, 1), hg⟩
  T_mem := h1
  T_nsq := h2
  nonconj P hP' Q' hQ' := (hP ⟨P, hP'⟩).st ⟨Q', hQ'⟩
end Split
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)))
theorem localization_eq_of_sameOff (hPr : Pr.Ok) (u : Pr.Word) (hQ : ∀ w ∈ QE sel (mu : Chr X.F X.E X.K), (Pr.T u : 𝓞 X.E) ∉ w.asIdeal) {n : ℕ}
    {N N' : Submodule (𝓞 X.E) (Sp X.E n)} (h : SameOff (Pr.vT u) N N') (w : rowSG Pr sel mu) :
    localization₂ w.1.asIdeal N = localization₂ w.1.asIdeal N' := by
  classical
  have h2 : (Pr.T u : 𝓞 X.E) ∉ w.1.asIdeal := (Finset.mem_union.1 w.2).elim (fun h => T_notMem_vGs hPr u ⟨w.1, h⟩) (hQ w.1)
  exact h w.1 fun P hP => ne_of_T_notMem hPr u ⟨P, hP⟩ h2
def splitAt (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word)
    (hQ : ∀ w ∈ QE sel (mu : Chr X.F X.E X.K), (Pr.T u : 𝓞 X.E) ∉ w.asIdeal) (j : ℕ) :
    Split (tdatAt sel mu cst L Tp u j) (Pr.T u) :=
  splitY _ _ _ _ _ _ (moveHyp_of_ok hPr u) (fun P w => ne_of_T_notMem hPr u P (hQ w.1 w.2))
    (fun N N' h => by
      have h1 := localization_eq_of_sameOff sel mu hPr u hQ h
      unfold ysAt
      split_ifs
      · show ybSet sel mu cst N = ybSet sel mu cst N'
        simp only [ybSet, locLat, h1]
      · rfl)
    (fun P hP => (T_unif hX hPr u ⟨P, hP⟩).1) (fun P hP => (T_unif hX hPr u ⟨P, hP⟩).2)
end Chain
section Side
variable {D : D7} {u : D.what₂.Word} {B : Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
end Side
namespace KerInh
section K
variable {D : D7} {u : D.what₂.Word} (B : Dat D u)
def id1 {ι R : Type} [CommRing R] {n : ℕ} : ι × Fin n × Fin n → R := fun x => (1 : Matrix (Fin n) (Fin n) R) x.2.1 x.2.2
def I' : ChainIn B.E D.what₂.LL D.what₂.Tau D.R :=
  { B.I with
    rho := fun _ _ => 1
    rho' := fun _ _ => 1
    jet := fun i _ _ => LinearMap.smulRight (MvPolynomial.aeval (R := ℂ) (id1 (R := ℂ))).toLinearMap
      (MvPolynomial.map D.what₂.embLL (extV D.what₂.LL (B.lam (i+1))).1) }
def B' : Dat D u where
  E := B.E
  emb := B.emb
  fok := B.fok
  I := I' B
  J := ⟨B.J.T, B.J.ST, B.J.A, B.J.psi, B.J.duStar, B.J.Dstar, B.J.GamP⟩
  Q := ⟨B.Q.S', B.Q.b0, B.Q.til, B.Q.ext, B.Q.sg, B.Q.tz, B.Q.H⟩
  Z := ⟨B.Z.1, B.Z.2, B.Z.3, B.Z.4, B.Z.5, B.Z.6⟩
  hI := ⟨B.hI.1, fun _ _ _ => norm_one, fun _ _ _ => norm_one, B.hI.4, B.hI.5⟩
  hJ := ⟨B.hJ.1, B.hJ.2, B.hJ.3, B.hJ.4, B.hJ.5, B.hJ.6, B.hJ.7, B.hJ.8, B.hJ.9, B.hJ.10⟩
  hQ := ⟨B.hQ.1, B.hQ.2, B.hQ.3, B.hQ.4, B.hQ.5, B.hQ.6, B.hQ.7, B.hQ.8, B.hQ.9, B.hQ.10, B.hQ.11⟩
  l := ⟨B.l.1, B.l.2, B.l.3, B.l.4⟩
  lf := ⟨B.lf.1, B.lf.2, B.lf.3, B.lf.4, B.lf.5, B.lf.6, B.lf.7, B.lf.8, B.lf.9, B.lf.10, B.lf.11⟩
  hT := ⟨B.hT.1, B.hT.2, B.hT.3⟩
def k0 (i : ℕ) : B.V i →ₗ[D.what₂.LL] B.V (i+1) :=
  LinearMap.smulRight ((MvPolynomial.aeval (R := D.what₂.LL) (id1 (R := D.what₂.LL))).toLinearMap ∘ₗ (Formalism.L2.DIV.VV _ _).subtype) (extV _ _)
def kk (i : ℕ) : B.Ker i := fun b b' d d' =>
  (B.I.S (i+1)).rho B.emb (B.lam (i+1)) b' ((B.I.S (i+1)).mv b' d') ∘ₗ k0 B i ∘ₗ (B.I.S i).rho B.emb (B.lam i) b ((B.I.S i).mv b d)⁻¹
end K
end KerInh
end GlobalTheory.LvT.Built.Model


