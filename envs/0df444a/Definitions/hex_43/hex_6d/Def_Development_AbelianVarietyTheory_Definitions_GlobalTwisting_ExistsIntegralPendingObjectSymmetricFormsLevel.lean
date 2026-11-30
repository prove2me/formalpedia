-- Prove2me | Definitions.hex_43.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsIntegralPendingObjectSymmetricFormsLevel
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsIntegralPendingObjectSymmetricFormsLevel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:45:38.83105+00:00
-- url     : https://prove2.me/theorems/436dcced-a91b-5374-ae57-d00c40cefc10
-- title:
--   Exists Integral Pending Object Symmetric Forms Level
-- statement:
--   Definitions and structural lemmas for Exists Integral Pending Object Symmetric Forms Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsIntegralPendingObjectSymmetricFormsLevel.lean

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
namespace GlobalTheory.LvT.PendExample
open Formalism.BasicNotions Classical NumberField GlobalTheory.MemberTorsor
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
section Span
variable (D : D7) {n : ℕ} (lam : D.what₂.Tau → DomWeight n)
def GSpan : AddSubgroup (MvPolynomial (D.what₂.Tau × Fin n × Fin n) ℂ) :=
  AddSubgroup.closure {p | ∃ (r : 𝓞 D.what₂.LL) (f : D.what₂.Tau → MvPolynomial (Fin n × Fin n) ℤ),
    (∀ τ, f τ ∈ delSq ℤ n (lam τ)) ∧
    p = D.what₂.embLL (r : D.what₂.LL) • ten (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ))}
variable {D lam}
theorem gspan_smul (d : 𝓞 D.what₂.LL) {p} (hp : p ∈ GSpan D lam) : D.what₂.embLL (d : D.what₂.LL) • p ∈ GSpan D lam := by
  induction hp using AddSubgroup.closure_induction with
  | mem q hq =>
    obtain ⟨r, f, hf, rfl⟩ := hq
    exact AddSubgroup.subset_closure ⟨d * r, f, hf, by rw [smul_smul, ← map_mul]; rfl⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | neg a _ ha => rw [smul_neg]; exact neg_mem ha
variable (lam) in

def idl (G : MvPolynomial (D.what₂.Tau × Fin n × Fin n) ℂ) : Submodule (𝓞 D.what₂.LL) (Unit → D.what₂.LL) where
  carrier := {x | D.what₂.embLL (x ()) • G ∈ GSpan D lam}
  add_mem' {a b} ha hb := by
    show D.what₂.embLL (a () + b ()) • G ∈ GSpan D lam
    rw [map_add, add_smul]; exact add_mem ha hb
  zero_mem' := by
    show D.what₂.embLL 0 • G ∈ GSpan D lam
    rw [map_zero, zero_smul]; exact zero_mem _
  smul_mem' d a ha := by
    show D.what₂.embLL ((d : D.what₂.LL) * a ()) • G ∈ GSpan D lam
    rw [map_mul, mul_smul]; exact gspan_smul d ha
variable {g : D.what₂.Tau → MvPolynomial (Fin n × Fin n) ℤ}
end Span
section Lat
variable (K : Type) [Field K] [NumberField K] [StarRing K] (κ : Type) [Fintype κ] [DecidableEq κ]
@[reducible] def sLat (a : ℝ) (L : Submodule (𝓞 K) (κ → K)) : HLat K where
  V := κ → K
  ι := κ
  b := Pi.basisFun K κ
  X := fun _ => ((a : ℂ)⁻¹) • 1
  L := L
variable {K κ}
theorem sLat_good {a : ℝ} (ha : a ≠ 0) {L : Submodule (𝓞 K) (κ → K)} (h1 : L.FG)
    (h2 : Submodule.span K (L : Set (κ → K)) = ⊤) : (sLat K κ a L).Good := by
  refine ⟨fun v => ?_, h1, h2⟩
  show IsUnit (Matrix.det (((a : ℂ)⁻¹) • (1 : Matrix κ κ ℂ)))
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  simp [this]
theorem sLat_norm {a : ℝ} (ha : a ≠ 0) (L : Submodule (𝓞 K) (κ → K)) (σ : K →+* ℂ) (x : κ → K) :
    (Formalism.HermitianLatticesTheory.majAt (sLat K κ a L).b (sLat K κ a L).X (InfinitePlace.mk σ) x x).re =
      (∑ c, (((a ^ 2 : ℝ) : ℂ) • ipUnit) (stdEmb κ σ x c) (stdEmb κ σ x c)).re := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hi : (((a : ℂ)⁻¹) • (1 : Matrix κ κ ℂ))⁻¹ = (a : ℂ) • (1 : Matrix κ κ ℂ) :=
    Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha']; simp)
  unfold Formalism.HermitianLatticesTheory.majAt Formalism.HermitianLatticesTheory.fcoord
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have h1 : ((sLat K κ a L).X (InfinitePlace.mk σ))⁻¹.mulVec
      (Formalism.HermitianLatticesTheory.vecAt (sLat K κ a L).b (InfinitePlace.mk σ) x) c =
      a * (InfinitePlace.mk σ).embedding (x c) := by
    show ((((a : ℂ)⁻¹) • (1 : Matrix κ κ ℂ))⁻¹.mulVec _) c = _
    rw [hi, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [h1]
  show (starRingEnd ℂ _ * _).re = (((a ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (σ _) * σ _)).re
  rw [Complex.conj_mul', Complex.conj_mul', norm_mul, InfinitePlace.norm_embedding_eq, InfinitePlace.apply]
  congr 1
  rw [Complex.norm_real, Real.norm_eq_abs]
  push_cast
  rw [mul_pow, ← Complex.ofReal_pow, sq_abs]
  push_cast
  rfl
end Lat
section Chain
variable (D : D7) (u : D.what₂.Word) (T : ℕ) [Fact T.Prime]
def mk (sg : D.what₂.Tau → DomWeight (D.R.N D.R.m - 1)) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (L : Submodule (𝓞 D.what₂.LL) (Unit → D.what₂.LL)) (h1 : L.FG)
    (h2 : Submodule.span D.what₂.LL (L : Set (Unit → D.what₂.LL)) = ⊤) (be : D.what₂.Tau → ℝ) (hbe : ∀ τ, 0 ≤ be τ) :
    Ch D u where
  C := chain D.R D.what₂.Tau (D.hcW u) T
  A := atT D.R D.what₂.Tau (D.hcW u) T D.what₂.card_Tau
  P := period D.R D.what₂.Tau (D.hcW u) T
  fm := { forms D.R D.what₂.Tau (D.hcW u) T D.what₂.card_Tau D.what₂.LL D.what₂.embLL D.what₂.places with
    sg := sg
    ipV := fun _ _ => ((a ^ 2 : ℝ) : ℂ) • ipUnit
    lat := fun _ => sLat D.what₂.LL (D.what₂.Tau → (ZMod T)ˣ) a (stdLat D.what₂.LL _).L
    lat_good := fun _ => sLat_good ha (stdLat_good D.what₂.LL _).2.1 (stdLat_good D.what₂.LL _).2.2
    emb := fun _ => stdEmb _ D.what₂.embLL
    emb_basis := fun _ => stdEmb_basis _ D.what₂.embLL
    emb_norm := fun i x => by
      rw [sLat_norm ha]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have : (chain D.R D.what₂.Tau (D.hcW u) T).wt i c = 1 := by
        show ((Nat.card PUnit : ℕ) : ℂ)⁻¹ = 1
        simp
      rw [this, one_mul]
    rhoT_lat := (forms D.R D.what₂.Tau (D.hcW u) T D.what₂.card_Tau D.what₂.LL D.what₂.embLL D.what₂.places).rhoT_lat
    Bw := (forms D.R D.what₂.Tau (D.hcW u) T D.what₂.card_Tau D.what₂.LL D.what₂.embLL D.what₂.places).Bw
    Bw_span := (forms D.R D.what₂.Tau (D.hcW u) T D.what₂.card_Tau D.what₂.LL D.what₂.embLL D.what₂.places).Bw_span
    ipP := ((((b ^ 2 : ℝ) : ℂ) • ipUnit).comp (LinearMap.proj (R := ℂ) (φ := fun _ : Unit => Unit → ℂ) ())).compl₂
      (LinearMap.proj (R := ℂ) (φ := fun _ : Unit => Unit → ℂ) ())
    ptLat := sLat D.what₂.LL Unit b L
    ptLat_good := sLat_good hb h1 h2
    ptEmb := stdEmb _ D.what₂.embLL
    ptEmb_basis := stdEmb_basis _ D.what₂.embLL
    ptEmb_norm := fun x => by
      rw [sLat_norm hb, Fintype.sum_unique]
      rfl
    beOn := be
    beOn_nonneg := hbe }
def base (sg : D.what₂.Tau → DomWeight (D.R.N D.R.m - 1)) : Ch D u :=
  mk D u T sg 1 1 one_ne_zero one_ne_zero (stdLat D.what₂.LL Unit).L (stdLat_good D.what₂.LL _).2.1
    (stdLat_good D.what₂.LL _).2.2 0 fun _ => le_rfl
end Chain
def frameL {n : ℕ} (l : DomWeight n) (g : GL (Fin n) ℂ) :
    MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ :=
  detPow ℂ n g l.detShift • (Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) (g : Matrix (Fin n) (Fin n) ℂ).transpose).toLinearMap
def tailW {N : ℕ} (l : DomWeight N) : DomWeight (N - 1) where
  w i := l.w ⟨i.1 + 1, by omega⟩
  anti _ _ h := l.anti (Nat.succ_le_succ h)
def tailSg (D : D7) (u : D.what₂.Word) : D.what₂.Tau → DomWeight (D.R.N D.R.m - 1) :=
  fun τ => tailW (Examples₂.lamOf (D.hcW u τ) D.R.m)
end GlobalTheory.LvT.PendExample


