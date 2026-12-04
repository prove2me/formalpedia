-- Prove2me | Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:14:41.098903+00:00
-- url     : https://prove2.me/theorems/116e97ac-0272-5cbd-90e9-1dcb0926eba7
-- title:
--   Frames Exist Of Diagonal Type Places
-- statement:
--   Definitions and structural lemmas for Frames Exist Of Diagonal Type Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
namespace Formalism.IndefR.Seed.FrmC
section Vec
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def sv (n p : ℕ) (c : E) : Fin n → E := fun x => if (x : ℕ) = p then c else 0
def ixPos (a i : ℕ) : ℕ := a + i
def ixNeg (a c i : ℕ) : ℕ := a + (c - c / 2) + i
def ixZ (a c : ℕ) : ℕ := a + c / 2
def rawE (n a c i : ℕ) : Fin n → E := sv n (ixPos a i) 1 + sv n (ixNeg a c i) 1
def rawEv (n a c : ℕ) (lam : E) (i : ℕ) : Fin n → E := lam • sv n (ixPos a i) 1 - star lam • sv n (ixNeg a c i) 1
def rawZ (n a c : ℕ) (pz : E) : Fin n → E := sv n (ixZ a c) pz
variable (n a c : ℕ) (neg : Fin n → Bool) (hn : n = a + c) (hneg : ∀ x : Fin n, neg x = decide (a + c / 2 ≤ (x : ℕ)))
end Vec
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section SpL
variable (R : Ranks) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def hypFL (lam : E) (i : Fin R.rS) : Fin (R.rankY 0) → E :=
  lam • Pi.single (Examples₂.ixP R i) 1 + (-star lam) • Pi.single (Examples₂.ixN R i) 1
theorem hypFL_ff (lam : E) (i i' : Fin R.rS) : Examples₂.f0 (E := E) R (hypFL R lam i) (hypFL R lam i') = 0 := by
  simp only [hypFL, map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, Examples₂.baseForm_positive_positive_pairing, Examples₂.baseForm_negative_negative_pairing, Examples₂.baseForm_positive_negative_zero,
    Examples₂.baseForm_negative_positive_zero, smul_eq_mul, starRingEnd_apply, star_neg, star_star, RingHom.id_apply]
  split_ifs <;> ring
theorem hypFL_ef (lam : E) (hlam : lam + star lam = 1) (i i' : Fin R.rS) :
    Examples₂.f0 (E := E) R (Examples₂.hypEv R i) (hypFL R lam i') = if i = i' then 1 else 0 := by
  simp only [Examples₂.hypEv, hypFL, map_add, map_smul, LinearMap.add_apply, Examples₂.baseForm_positive_positive_pairing, Examples₂.baseForm_negative_negative_pairing, Examples₂.baseForm_positive_negative_zero, Examples₂.baseForm_negative_positive_zero,
    smul_eq_mul]
  split_ifs
  · linear_combination hlam
  · ring
theorem hypFL_orthX (lam : E) (i : Fin R.rS) (x : Fin (R.N 0) → E) :
    Examples₂.f0 R (Examples₂.extLE (R.N 0) (R.rankY 0) x) (Examples₂.hypEv R i) = 0 ∧
      Examples₂.f0 R (Examples₂.extLE (R.N 0) (R.rankY 0) x) (hypFL R lam i) = 0 := by
  have h1 := Examples₂.baseForm_extension_orthogonal_single R x (Examples₂.ixP R i) (Nat.le_add_right _ _) 1
  have h2 := Examples₂.baseForm_extension_orthogonal_single R x (Examples₂.ixN R i) (by show R.k ≤ R.k + R.rS + 1 + (i : ℕ); omega) 1
  constructor
  · simp only [Examples₂.hypEv, map_add, h1, h2, add_zero]
  · simp only [hypFL, map_add, map_smul, h1, h2, smul_zero, add_zero]
theorem hypFL_orthz (pz lam : E) (i : Fin R.rS) :
    Examples₂.f0 R (Pi.single (Examples₂.ixZ R) pz) (Examples₂.hypEv R i) = 0 ∧ Examples₂.f0 R (Pi.single (Examples₂.ixZ R) pz) (hypFL R lam i) = 0 := by
  have h1 := Examples₂.baseForm_anisotropic_orthogonal_single R pz (Examples₂.ixP R i) (Examples₂.posIndex_ne_zeroIndex R i) 1
  have h2 := Examples₂.baseForm_anisotropic_orthogonal_single R pz (Examples₂.ixN R i) (Examples₂.ixN_ne_ixZ R i) 1
  constructor
  · simp only [Examples₂.hypEv, map_add, h1, h2, add_zero]
  · simp only [hypFL, map_add, map_smul, h1, h2, smul_zero, add_zero]
def spL (hstar : ∀ x : E, IsIntegral ℤ x → IsIntegral ℤ (star x)) (cm : CMData F E) (T : ℕ) (hT : T.Prime) (pz : E)
    (hpz : star pz * pz = (T : E))
    (hy : ∃ y : E ⊗[F] FiniteAdeleRing (𝓞 F) F, Formalism.UG.sigR cm.sig (FiniteAdeleRing (𝓞 F) F) y * y = -1) (lam : E)
    (hlam : lam + star lam = 1) : Spaces R F E :=
  { Examples₂.spacesOfRanks R hstar cm T hT pz hpz hy with
    hypF := hypFL R lam
    hyp_ff := hypFL_ff R lam
    hyp_ef := hypFL_ef R lam hlam
    hyp_orthX := hypFL_orthX R lam
    hyp_orthz := hypFL_orthz R pz lam }
end SpL
def IsG2 (D : D7) : Prop :=
  ∃ (hstar : ∀ x : D.host.E, IsIntegral ℤ x → IsIntegral ℤ (star x)) (cm : CMData D.host.F D.host.E) (T : ℕ)
    (hT : T.Prime) (pz : D.host.E) (_ : IsIntegral ℤ pz) (hpz : star pz * pz = (T : D.host.E))
    (hy : ∃ y : D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F,
      Formalism.UG.sigR cm.sig (FiniteAdeleRing (𝓞 D.host.F) D.host.F) y * y = -1) (lam : D.host.E) (_ : IsIntegral ℤ lam)
    (hlam : lam + star lam = 1),
    D.sp = spL D.R hstar cm T hT pz hpz hy lam hlam
def AdaptedVectorsExistOverSpaces (R : Ranks) (host : Host R) (sp : @Spaces R host.F host.E _ _ _ _ host.cmStar _) : Prop :=
  ∃ (e ev : ∀ j : ℕ, ℕ → Fin (sp.Y j).rank → host.E) (z : ∀ j : ℕ, Fin (sp.Y j).rank → host.E),
    ∀ j, 1 ≤ j → j < R.m →
      (∀ i < (R.m - 1 - j) / 2, ∀ l < (R.m - 1 - j) / 2,
        (sp.Y j).hT ((sp.Y j).frame.equivFun.symm (e j i)) ((sp.Y j).frame.equivFun.symm (ev j l)) =
            (if i = l then 1 else 0) ∧
          (sp.Y j).hT ((sp.Y j).frame.equivFun.symm (e j i)) ((sp.Y j).frame.equivFun.symm (e j l)) = 0 ∧
          (sp.Y j).hT ((sp.Y j).frame.equivFun.symm (ev j i)) ((sp.Y j).frame.equivFun.symm (ev j l)) = 0) ∧
      ((R.m - 1 - j) % 2 = 1 →
        (sp.Y j).hT ((sp.Y j).frame.equivFun.symm (z j)) ((sp.Y j).frame.equivFun.symm (z j)) = -(sp.T : host.E) ∧
        ∀ i < (R.m - 1 - j) / 2,
          (sp.Y j).hT ((sp.Y j).frame.equivFun.symm (z j)) ((sp.Y j).frame.equivFun.symm (e j i)) = 0 ∧
            (sp.Y j).hT ((sp.Y j).frame.equivFun.symm (z j)) ((sp.Y j).frame.equivFun.symm (ev j i)) = 0) ∧
      ∀ x : (sp.X j).V, ∀ i' < R.m - 1 - j,
        (sp.Y j).hT (sp.iXY j x) ((sp.Y j).frame.equivFun.symm
          (if i' < (R.m - 1 - j) / 2 then e j i'
            else if (R.m - 1 - j) % 2 = 1 ∧ i' = (R.m - 1 - j) / 2 then z j
            else ev j (R.m - 1 - j - 1 - i'))) = 0
section Key
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Key
def StdLat {D : D7} (V : HSp D) : Prop :=
  ∀ x : Fin V.rank → D.host.E, x ∈ Formalism.MainNotions.StandardLattice.L0c D V ↔ ∀ i, IsIntegral ℤ (x i)
structure DiagonalEntries (D : D7) (pz lam : D.host.E) : Prop where
  pzI : IsIntegral ℤ pz
  pzcI : IsIntegral ℤ (star pz)
  hpz : star pz * pz = (D.sp.T : D.host.E)
  rkY : ∀ j, (D.sp.Y j).rank = D.R.rankY j
  rkX : ∀ j, (D.sp.X j).rank = D.R.N j
  rkW : ∀ j, (D.sp.W j).rank = D.R.r
  hT : ∀ j (x y : Fin (D.sp.Y j).rank → D.host.E),
    (D.sp.Y j).hT ((D.sp.Y j).frame.equivFun.symm x) ((D.sp.Y j).frame.equivFun.symm y) =
      Examples₂.diagForm _ (fun r => decide (D.R.rankY j - (D.R.m - j) / 2 ≤ (r : ℕ))) x y
  xInY : ∀ j (l : Fin (D.sp.X j).rank) (r : Fin (D.sp.Y j).rank),
    (D.sp.Y j).frame.repr (D.sp.iXY j ((D.sp.X j).frame l)) r = if (r : ℕ) = (l : ℕ) then 1 else 0
  hypE : ∀ i (h : i < D.R.rS) (r : Fin (D.sp.Y 0).rank), (D.sp.Y 0).frame.repr (D.sp.hypE ⟨i, h⟩) r =
    sv _ (D.R.k + i) 1 r + sv _ (D.R.k + D.R.rS + 1 + i) 1 r
  hypF : ∀ i (h : i < D.R.rS) (r : Fin (D.sp.Y 0).rank), (D.sp.Y 0).frame.repr (D.sp.hypF ⟨i, h⟩) r =
    lam * sv _ (D.R.k + i) 1 r - star lam * sv _ (D.R.k + D.R.rS + 1 + i) 1 r
  zm : ∀ r : Fin (D.sp.Y 0).rank, (D.sp.Y 0).frame.repr D.sp.zm r = sv _ (D.R.k + D.R.rS) pz r
  iXYhi : ∀ j (x : (D.sp.X j).V) (r : Fin (D.sp.Y j).rank), D.R.N j ≤ (r : ℕ) → (D.sp.Y j).frame.repr (D.sp.iXY j x) r = 0
  standard_lattice_Y : ∀ j, StdLat (D := D) (D.sp.Y j)
  standard_lattice_X : StdLat (D := D) D.sp.X'
  standard_lattice_V : ∀ j, StdLat (D := D) (D.sp.V j)
  standard_lattice_W : ∀ j, StdLat (D := D) (D.sp.W j)
  lamI : IsIntegral ℤ lam
  lamcI : IsIntegral ℤ (star lam)
  hlam : lam + star lam = 1
section Cols
variable {E : Type} [Field E]
def svN (p : ℕ) (x : E) (r : ℕ) : E := if r = p then x else 0
def eN (a c i : ℕ) (r : ℕ) : E := svN (ixPos a i) 1 r + svN (ixNeg a c i) 1 r
def evN (a c : ℕ) (l1 l2 : E) (i : ℕ) (r : ℕ) : E := l1 * svN (ixPos a i) 1 r - l2 * svN (ixNeg a c i) 1 r
def adaptedVectorOnIndices (a c : ℕ) (l1 l2 pz : E) (i : ℕ) (r : ℕ) : E :=
  if i < c / 2 then eN a c i r
  else if c % 2 = 1 ∧ i = c / 2 then svN (ixZ a c) pz r
  else evN a c l1 l2 (c - 1 - i) r
def colN (k a c : ℕ) (l1 l2 : E) (sc : ℕ → E) (pz : E) (cc : ℕ) (r : ℕ) : E :=
  if cc < k then svN cc 1 r
  else if cc < k + c then sc (cc - k) * adaptedVectorOnIndices a c l1 l2 pz (cc - k) r
  else svN (cc - c) 1 r
variable (k a c : ℕ) (l1 l2 : E) (sc : ℕ → E) (pz : E)
end Cols
section Unimod
variable {E : Type} [Field E] [NumberField E]
def IntAt (PP : HeightOneSpectrum (𝓞 E)) (x : E) : Prop := PP.valuation E x ≤ 1
def UnimodAt (PP : HeightOneSpectrum (𝓞 E)) {n : ℕ} (M : Matrix (Fin n) (Fin n) E) : Prop :=
  (∀ r c, IntAt PP (M r c)) ∧ ∀ b : Fin n, ∃ a : Fin n → E, (∀ c, IntAt PP (a c)) ∧ M.mulVec a = Pi.single b 1
def frMat (n k a c : ℕ) (l1 l2 : E) (sc : ℕ → E) (pz : E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun r cc => colN k a c l1 l2 sc pz cc r
variable (O : Subring E) (n k a c : ℕ) (l1 l2 : E) (sc : ℕ → E) (pz : E)
end Unimod
open Classical in

def FramePatch (D : D7) : Prop :=
  ∀ (V : HSp D), StdLat V → ∀ (N : ℕ), 0 < N → ∀ (S : Set (Pl D.host.E)) (B : Finset (Pl D.host.E))
    (M0 : Matrix (Fin V.rank) (Fin V.rank) D.host.E) (M : Pl D.host.E → Matrix (Fin V.rank) (Fin V.rank) D.host.E),
    (∀ PP ∈ S, PP ∉ B → UnimodAt PP M0) → (∀ PP ∈ B, (M PP).det ≠ 0) →
    (∀ PP ∈ B, ((N : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal → UnimodAt PP (M PP)) →
    (∀ PP ∈ B, ((N : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal → ∀ PP', Lev.IsConjPl PP PP' → PP' ≠ PP → PP' ∉ S ∧ PP' ∉ B) →
    ∃ (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)),
      IsSDFrame V β Λ N ∧ ∀ PP ∈ S, ∀ ei : AE D, Formalism.L2.NTheta.IsIdemAt ei PP → ∀ r c,
        toEAf D ei * β.val r c = toEAf D ei * eToEAf D (if PP ∈ B then M PP r c else M0 r c)
def VertexPatch (D : D7) : Prop :=
  ∀ (j : ℕ), 1 ≤ j → j ≤ D.R.m → ∀ (βY0 : GL (Fin (D.sp.Y 0).rank) (EAf D)) (βW : GL (Fin (D.sp.W j).rank) (EAf D))
    (Pg : Finset (Pl D.host.E)), (∀ PP ∈ Pg, ∀ PP', Lev.IsConjPl PP PP' → PP' ≠ PP → PP' ∉ Pg) →
    ∃ (e : Fin (D.sp.Y 0).rank ≃ Fin (D.sp.W j).rank) (ι : GL (Fin (D.sp.W j).rank) (EAf D)), VertexAt j βY0 βW e ι Pg
def scJ (D : D7) (j i : ℕ) : D.host.E := if j = 0 ∧ (D.R.m - 1 - j) / 2 < i then -(D.sp.T : D.host.E) else 1
open Classical in

def scAt (D : D7) (Pg : Finset (Pl D.host.E)) (j : ℕ) (PP : Pl D.host.E) (i : ℕ) : D.host.E :=
  (if PP ∈ Pg then ((Ideal.absNorm PP.asIdeal : ℕ) : D.host.E) ^ (i + 1) else 1) * scJ D j i
def eD (D : D7) : ∀ j : ℕ, ℕ → Fin (D.sp.Y j).rank → D.host.E := fun j i => rawE _ (D.R.N j) (D.R.m - 1 - j) i
def evD (D : D7) (lam : D.host.E) : ∀ j : ℕ, ℕ → Fin (D.sp.Y j).rank → D.host.E :=
  fun j i => rawEv _ (D.R.N j) (D.R.m - 1 - j) lam i
def zD (D : D7) (pz : D.host.E) : ∀ j : ℕ, Fin (D.sp.Y j).rank → D.host.E := fun j => rawZ _ (D.R.N j) (D.R.m - 1 - j) pz
section Val
variable {E : Type} [Field E] [NumberField E]
end Val
end Formalism.IndefR.Seed.FrmC
end


