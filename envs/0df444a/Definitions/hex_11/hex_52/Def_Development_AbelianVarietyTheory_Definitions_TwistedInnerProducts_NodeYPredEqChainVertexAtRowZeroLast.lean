-- Prove2me | Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:39:15.272017+00:00
-- url     : https://prove2.me/theorems/1152cd3e-5db4-585e-aac3-4d496354ccd9
-- title:
--   Node YPred Eq Chain Vertex At Row Zero Last
-- statement:
--   Definitions and structural lemmas for Node YPred Eq Chain Vertex At Row Zero Last, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NodeYPredEqChainVertexAtRowZeroLast.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HermitianOrthogonalExtensionData
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_72.hex_4a.Thm_Formalism_IndefR_Lift_chrStep_eq_att
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_e8.hex_b7.Thm_GlobalTheory_Grid_finite_coset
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Grid
open GlobalTheory.SignedHC
variable {D : D7}
section Numbers
variable (D)
def sLen : ℕ := D.R.r + 6
abbrev gridOf (γ : ℕ) (c : ℕ → ℤ) (τ : D.what₂.Tau) : GridData := GridData.ofHCParam (D.hc τ) (sLen D) γ c
def bigN : ℕ := D.R.k + D.R.m * (D.R.t + sLen D + 1)
def GapCond (γ : ℕ) : Prop :=
  (∀ τ : D.what₂.Tau, (bigN D : ℝ) ^ 3 + ((D.R.r : ℝ) + 1) ^ 7 + ((D.R.r : ℝ) + 1) ^ 3 *
      Real.sqrt (((gridOf D 0 0 τ).v 2 - (gridOf D 0 0 τ).v D.R.k : ℤ) : ℝ) ≤ γ) ∧
    2 * bigN D ^ 3 + 2 * sLen D + 2 < γ ∧ 48 * ((D.R.r : ℝ) + 1) ^ 2 * Real.sqrt D.R.m ≤ γ
def gap : ℕ := sInf {γ | GapCond D γ}
def cen (τ : D.what₂.Tau) (i : ℕ) : ℤ := ⌊(gridOf D (gap D) 0 τ).mid i⌋
def grid (τ : D.what₂.Tau) : GridData := gridOf D (gap D) (cen D τ) τ
def rkV (i j : ℕ) : ℕ := D.R.r + j * D.R.t + i * sLen D
def rkP (i : ℕ) : ℕ := D.R.r + 1 + i * (sLen D - 1)
def rkX (j : ℕ) : ℕ := rkP D D.R.m + j * (D.R.t + 1)
def parV (i j : ℕ) (τ : D.what₂.Tau) : SPar :=
  dualPar (shift (if Odd (i + j) then -(1 / 2) else 0) ((grid D τ).parD i j))
def parP (i : ℕ) (τ : D.what₂.Tau) : SPar := (grid D τ).parPi i
def parXp (j : ℕ) (τ : D.what₂.Tau) : SPar := (grid D τ).parX j
end Numbers
variable (D) in

structure PlaceDat where

  q0 : ℕ

  w0 : Pl D.host.E

  e0 : ℕ

  Wd : Finset (Pl D.host.E)
namespace PlaceDat
variable (Z : PlaceDat D) (Pg : Finset (Pl D.host.E))
open Classical in

def W : Finset (Pl D.host.E) := Pg ∪ Z.Wd ∪ {Z.w0}
open Classical in

def depth (w : Pl D.host.E) : ℕ := if w = Z.w0 then Z.e0 else 2
def ideal : Ideal (𝓞 D.host.E) := ∏ w ∈ Z.W Pg, w.asIdeal ^ Z.depth w
def S0 : Finset (HeightOneSpectrum (𝓞 D.host.F)) := by
  classical exact (Z.W Pg).image fun w => w.under (𝓞 D.host.F)
theorem ideal_ne_bot : Z.ideal Pg ≠ ⊥ :=
  Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ w.ne_bot
structure Is {T : Type} (Q : T → Finset (Pl D.host.E)) (e : AE D) : Prop where

  prime : Z.q0.Prime

  five_le : 5 ≤ Z.q0

  referencePlaceOverPrime : Formalism.L2.Host.OverP D.host Z.q0 Z.w0

  split : Formalism.L2.Host.SplitsCompletely {Z.w0}

  ne_g : ∀ k, Z.q0 ≠ D.host.g k

  ne_pde : Z.q0 ≠ D.host.pde ∧ Z.q0 ≠ D.host.pde'

  referencePrimeNeTwist : Z.q0 ≠ D.sp.T ∧ ∀ u : D.what₂.Word, Z.q0 ≠ (D.mem u).A.T

  coprime : Nat.Coprime (Ideal.absNorm D.host.ccK) Z.q0

  offQ : ∀ t, ∀ w ∈ Q t, w.under (𝓞 D.host.F) ≠ Z.w0.under (𝓞 D.host.F)

  depth_pos : 1 ≤ Z.e0

  Wd_over : ∀ w ∈ Z.Wd, Formalism.L2.Host.OverP D.host D.host.pde w ∨ Formalism.L2.Host.OverP D.host D.host.pde' w

  Wd_all : ∀ p ∈ ({D.host.pde, D.host.pde'} : Set ℕ),
    (∀ w, Formalism.L2.Host.OverP D.host p w → ∃ w' ∈ Z.Wd, w'.under (𝓞 D.host.F) = w.under (𝓞 D.host.F)) ∧
    (∃ 𝔭 : HeightOneSpectrum (𝓞 D.host.K), ∀ w ∈ Z.Wd, Formalism.L2.Host.OverP D.host p w → w.under (𝓞 D.host.K) = 𝔭) ∧
    ∀ t, ∀ w ∈ Q t, Formalism.L2.Host.OverP D.host p w → w ∈ Z.Wd

  idem : IsIdemSum e (Z.W Pg)
structure IsGridPlaceAuxiliaryHeckeCharacter (c : D.what₂.Tau → ℤ) (χ : Formalism.L2.Host.HChar D.host.E) : Prop where

  unitary : χ.IsUnitary

  triv : χ.TrivOn D.host.F

  inf : χ.HasInfQ (tauE D) fun τ => (c τ : ℚ)

  unr : ∀ w : Pl D.host.E, w.under (𝓞 D.host.F) ∉ Z.S0 Pg → χ.UnrAt w

  two : ∀ w, w ∈ Pg ∨ w ∈ Z.Wd → χ.LevelLe w 2 ∧ ¬ χ.LevelLe w 1

  teich : ∀ w ∈ Z.Wd, ∀ x, x ^ (Nat.card (kP w) - 1) = 1 → χ.loc w x = 1

  tame : χ.TameAt Z.w0 ∧ ¬ χ.UnrAt Z.w0
end PlaceDat
variable {G₀ : Type} [Group G₀] [Fintype G₀] {Pl0 T : Type} {A : FamIn D.what₂.LL G₀ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
@[reducible] def nodeY (j : ℕ) : Node D := ⟨Yc D j, _, R.MY j, R.ΛY j, R.βY j⟩
@[reducible] def nodeX : Node D := ⟨D.sp.X', _, R.MX, R.ΛX, R.βX⟩
def row0 : ℕ → Node D
  | 0 => nodeY R 0
  | j + 1 => if j + 1 < D.R.m then nodeY R (j + 1) else nodeX R
theorem nodeY_eq_chainVertexAtRowZero_of_lt {j : ℕ} (h : j < D.R.m) : nodeY R j = row0 R j := by
  cases j with
  | zero => rfl
  | succ j => simp only [row0, if_pos h]
theorem nodeX_eq_chainVertexAtRowZero_of_ge {j : ℕ} (h : ¬ j + 1 < D.R.m) : nodeX R = row0 R (j + 1) := by simp only [row0, if_neg h]
def stepY (t : T) (k : ℕ) : ArrS (nodeY R k) (nodeY R (k + 1)) := ⟨R.ωY t k, R.vac k, R.ItY k⟩
def stepX (t : T) : ArrS (nodeY R (D.R.m - 1)) (nodeX R) := ⟨R.ωX t, R.vacX, R.ItX⟩
theorem nodeY_pred_eq_chainVertexAtRowZero_last {j : ℕ} (h : j + 1 = D.R.m) : nodeY R (D.R.m - 1) = row0 R j := by
  rw [show D.R.m - 1 = j by omega]; exact nodeY_eq_chainVertexAtRowZero_of_lt R (by omega)
def th0 (t : T) (j : ℕ) : ArrS (row0 R j) (row0 R (j + 1)) :=
  if h : j + 1 < D.R.m then (stepY R t j).cast (nodeY_eq_chainVertexAtRowZero_of_lt R (by omega)) (nodeY_eq_chainVertexAtRowZero_of_lt R h)
  else if h' : j + 1 = D.R.m then (stepX R t).cast (nodeY_pred_eq_chainVertexAtRowZero_last R h') (nodeX_eq_chainVertexAtRowZero_of_ge R h) else ⟨1, 0, 0⟩
def meas0 (t : T) (j : ℕ) : (row0 R (j + 1)).MeasDat :=
  if h : j + 1 < D.R.m then Node.MeasDat.cast (nodeY_eq_chainVertexAtRowZero_of_lt R h) ⟨R.νY t (j + 1), R.fdY t (j + 1)⟩
  else Node.MeasDat.cast (nodeX_eq_chainVertexAtRowZero_of_ge R h) ⟨R.νX t, R.fdX t⟩
def datum0 (t : T) (j : ℕ) : WO (row0 R j).V (row0 R (j + 1)).V → ℂ :=
  if h : j + 1 < D.R.m then castFun (nodeY_eq_chainVertexAtRowZero_of_lt R (by omega)) (nodeY_eq_chainVertexAtRowZero_of_lt R h) (R.vY t j)
  else if h' : j + 1 = D.R.m then castFun (nodeY_pred_eq_chainVertexAtRowZero_last R h') (nodeX_eq_chainVertexAtRowZero_of_ge R h) (R.vX t) else 0
variable (D) in

structure GridSp extends PlaceDat D where

  nV : ℕ → ℕ → Node D

  P : ℕ → Node D

  nX : ℕ → Node D
namespace GridSp
variable (G : GridSp D)
@[reducible] def vert : ℕ → ℕ → Node D
  | 0, j => row0 R j
  | i + 1, j => G.nV i j
@[reducible] def Xp : ℕ → Node D
  | 0 => G.P D.R.m
  | j + 1 => G.nX j
abbrev lvl : Ideal (𝓞 D.host.E) := G.toPlaceDat.ideal R.Pg
abbrev Cos (i : ℕ) : Type := Coset (G.vert R (i + 1) 0) (G.vert R i 0) (G.lvl R)
def Data : Type := ∀ i : Fin D.R.m, G.Cos R i
instance : Finite (G.Data R) :=
  have : ∀ i : Fin D.R.m, Finite (G.Cos R i) := fun _ => finite_coset (G.toPlaceDat.ideal_ne_bot _)
  Pi.finite
instance : Nonempty (G.Data R) := ⟨fun _ => 0⟩
end GridSp
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure GridPre extends GridSp D where

  idem : AE D

  chiH : ℕ → Formalism.L2.Host.HChar D.host.E

  chi : ℕ → ((AE D)ˣ →* Circle)

  decP : HermitianOrthogonalExtensionData (toGridSp.vert R 0 0) (P 0) 1

  decV : ∀ i, HermitianOrthogonalExtensionData (P i) (toGridSp.vert R i 0) (i - 1)

  decX : ∀ j, HermitianOrthogonalExtensionData (nX j) (toGridSp.vert R D.R.m (j + 1)) (D.R.m - 1 - (j + 1))

  decZ : HermitianOrthogonalExtensionData (toGridSp.vert R D.R.m D.R.m) (toGridSp.Xp D.R.m) 1

  X : ∀ i j, ArrS (toGridSp.vert R (i + 1) j) (toGridSp.vert R i j)

  ωT : T → ∀ i j, WRep (nV i j).V (nV i (j + 1)).V

  vacT : ∀ i j, WO (nV i j).V (nV i (j + 1)).V → ℂ

  ItT : ∀ i j, Pol (nV i j) (nV i (j + 1)) →ₗ[ℂ] SmT (nV i (j + 1)).M →ₗ[ℂ] SmT (nV i j).M

  ωC : T → ∀ j, WRep (toGridSp.Xp j).V (nX j).V

  vacC : ∀ j, WO (toGridSp.Xp j).V (nX j).V → ℂ

  ItC : ∀ j, Pol (toGridSp.Xp j) (nX j) →ₗ[ℂ] SmT (toGridSp.Xp j).M →ₗ[ℂ] SmT (nX j).M

  dn : ∀ i, ArrT (P (i + 1)) (P i)

  ItU : ∀ i, Pol (P (i + 1)) (P i) →ₗ⋆[ℂ] SmT (P i).M →ₗ[ℂ] SmT (P (i + 1)).M

  m00 : (toGridSp.vert R 0 0).MeasDat

  mV : ∀ i j, (nV i j).MeasDat

  mP : ∀ i, (P i).MeasDat

  mX : ∀ j, (nX j).MeasDat

  vC : ∀ i, toGridSp.Cos R i → (WO (toGridSp.vert R (i + 1) 0).V (toGridSp.vert R i 0).V → ℂ)
namespace GridPre
variable {R} (G : GridPre R)
abbrev V (i j : ℕ) : Node D := G.toGridSp.vert R i j
def th (t : T) : ∀ i j, ArrS (G.V i j) (G.V i (j + 1))
  | 0, j => th0 R t j
  | i + 1, j => ⟨G.ωT t i j, G.vacT i j, G.ItT i j⟩
def col (t : T) (j : ℕ) : ArrT (G.Xp j) (G.Xp (j + 1)) := ⟨G.ωC t j, G.vacC j, G.ItC j⟩
def measCol : ∀ i, (G.V i 0).MeasDat
  | 0 => G.m00
  | i + 1 => G.mV i 0
def meas (t : T) : ∀ i j, (G.V i j).MeasDat
  | 0, 0 => G.m00
  | 0, j + 1 => meas0 R t j
  | i + 1, j => G.mV i j
def measX : ∀ j, (G.Xp j).MeasDat
  | 0 => G.mP D.R.m
  | j + 1 => G.mX j
def decRow : ∀ j, HermitianOrthogonalExtensionData (G.Xp j) (G.V D.R.m j) (D.R.m - 1 - j)
  | 0 => G.decV D.R.m
  | j + 1 => G.decX j
abbrev muAt (R : RealDat D A Ks) (t : T) (j n : ℕ) : (AE D)ˣ →* Circle := Lift.attChr (R.toLevCh.mu t j) R.eta n
abbrev chiAt (i n : ℕ) : (AE D)ˣ →* Circle := Lift.attChr (G.chi i) R.eta n
structure IsSpaces : Prop where

  vert : ∀ i j, i + 1 ≤ D.R.m → j ≤ D.R.m → (G.nV i j).Is (rkV D (i + 1) j) ((D.R.m - j) / 2) (parV D (i + 1) j)

  P : ∀ i, i ≤ D.R.m → (G.P i).Is (rkP D i) ((D.R.m - i + 1) / 2) (parP D i)

  X : ∀ j, j + 1 ≤ D.R.m → (G.nX j).Is (rkX D (j + 1)) 0 (parXp D (j + 1))

  decP : G.decP.Is (fun _ _ => 1) fun _ => 1

  decV : ∀ i, 1 ≤ i → i ≤ D.R.m → (G.decV i).Is (antiDiagonalSignGramMatrix _ _) (staircaseExtensionIdeal (G.lvl R) _)

  decX : ∀ j, j + 1 < D.R.m → (G.decX j).Is (antiDiagonalSignGramMatrix _ _) (staircaseExtensionIdeal ⊤ _)

  decZ : G.decZ.Is (fun _ _ => 1) fun _ => 1
structure IsChars : Prop where

  places : G.toPlaceDat.Is R.Pg R.Q G.idem

  aux : ∀ i, 1 ≤ i → i ≤ D.R.m → G.toPlaceDat.IsGridPlaceAuxiliaryHeckeCharacter R.Pg (fun τ => cen D τ i) (G.chiH i)

  tie : ∀ i, 1 ≤ i → i ≤ D.R.m → ChrEq (G.chi i) (G.chiH i)
structure IsArrows : Prop where

  X : ∀ i j, i < D.R.m → j ≤ D.R.m →
    (G.X i j).Is R.ψ R.θ true (G.chiAt (D.R.m - i) (rkV D (i + 1) j)) (G.chiAt (D.R.m - i) (rkV D i j))

  th : ∀ t i j, i ≤ D.R.m → j < D.R.m →
    (G.th t i j).Is R.ψ R.θ false (muAt R t (j + 1) (rkV D i j)) (muAt R t (j + 1) (rkV D i (j + 1)))

  col : ∀ t j, j < D.R.m → (G.col t j).Is R.ψ R.θ false (R.toLevCh.mu t (j + 1)) (R.toLevCh.mu t (j + 1))

  dn : ∀ i, i < D.R.m → (G.dn i).Is R.ψ R.θ true (G.chi (D.R.m - i)) (G.chi (D.R.m - i))

  up : ∀ i, i < D.R.m → (G.dn i).IsAdj (G.ItU i)
structure IsMeas : Prop where

  col : ∀ i, i ≤ D.R.m → (G.measCol i).Is False ((G.V i 0).princ (G.lvl R))

  vert : ∀ i j, i + 1 ≤ D.R.m → j + 1 ≤ D.R.m → (G.mV i (j + 1)).Is (D.R.m - 1 ≤ j + 1) ((G.nV i (j + 1)).princ ⊤)

  P : ∀ i, i ≤ D.R.m → (G.mP i).Is (i = D.R.m) ((G.P i).princ (G.lvl R))

  X : ∀ j, j + 1 ≤ D.R.m → (G.mX j).Is True ((G.nX j).princ ⊤)
def IsData : Prop :=
  ∀ i, i < D.R.m → ∀ c, IsCosetVec R.ψ true (G.V (i + 1) 0) (G.V i 0) G.idem (G.lvl R) c (G.X i 0).vac (G.vC i c)
structure Is : Prop where

  spaces : G.IsSpaces

  chars : G.IsChars

  arrows : G.IsArrows

  meas : G.IsMeas

  data : G.IsData
def ValuesInField : Prop :=
  (∀ i, 1 ≤ i → i ≤ D.R.m → (G.chiH i).ValuesIn 0 D.what₂.embLL) ∧
    ∀ w ∈ G.toPlaceDat.W R.Pg, ∃ z : D.what₂.LL, IsPrimitiveRoot z (Nat.card (kP w) ^ G.toPlaceDat.depth w)
def datum (Φ : G.Data R) (i : ℕ) : WO (G.V (i + 1) 0).V (G.V i 0).V → ℂ :=
  if h : i < D.R.m then G.vC i (Φ ⟨i, h⟩) else 0
abbrev CV (i j : ℕ) : Submodule ℂ (G.V i j).Maps := (G.V i j).Cusp R.θ
structure HasLifts : Prop where

  X : ∀ t i j, i < D.R.m → j ≤ D.R.m → ∀ f, IsFinVec R.ψ R.θ true (G.V (i + 1) j) (G.V i j) f →
    ∃ io, (G.X i j).IsLift R.ψ R.θ true (G.meas t i j) f io

  th : ∀ t i j, i ≤ D.R.m → j < D.R.m → ∀ f, IsFinVec R.ψ R.θ false (G.V i j) (G.V i (j + 1)) f →
    ∃ io, (G.th t i j).IsLift R.ψ R.θ false (G.meas t i (j + 1)) f io

  col : ∀ t j, j < D.R.m → ∀ f, IsFinVec R.ψ R.θ false (G.Xp j) (G.Xp (j + 1)) f →
    ∃ io, (G.col t j).IsLift R.ψ R.θ false (G.measX j) f io

  dn : ∀ i, i < D.R.m → ∀ f, IsFinVec R.ψ R.θ true (G.P (i + 1)) (G.P i) f →
    ∃ io, (G.dn i).IsLift R.ψ R.θ true (G.mP (i + 1)) f io

  up : ∀ i, i < D.R.m → ∀ f, IsFinVec R.ψ R.θ true (G.P (i + 1)) (G.P i) f →
    ∃ io, (G.dn i).IsLiftConj R.ψ R.θ true (G.ItU i) (G.mP i) f io
structure RealVec where

  pol : ∀ i, Pol (G.V (i + 1) 0) (G.V i 0)

  w : (R.MY 0).Vec
def RealVec.vec {G : GridPre R} (r : G.RealVec) (i : ℕ) : SmT (G.V i 0).M :=
  Nat.rec (motive := fun i => SmT (G.V i 0).M) (PiTensorProduct.tprod ℂ r.w) (fun i v => (G.X i 0).It (r.pol i) v) i
end GridPre
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure GridDat extends GridPre R where

  gridInclusionColumnZero : ∀ i, (WO (toGridPre.V (i + 1) 0).V (toGridPre.V i 0).V → ℂ) → toGridPre.CV i 0 →ₗ[ℂ] toGridPre.CV (i + 1) 0

  gridInclusionColumnSucc : T → ∀ i j, (WO (toGridPre.V (i + 1) (j + 1)).V (toGridPre.V i (j + 1)).V → ℂ) →
    toGridPre.CV i (j + 1) →ₗ[ℂ] toGridPre.CV (i + 1) (j + 1)

  ioT : T → ∀ i j, (WO (toGridPre.V i j).V (toGridPre.V i (j + 1)).V → ℂ) → toGridPre.CV i (j + 1) →ₗ[ℂ] toGridPre.CV i j

  ioC : T → ∀ j, (WO (toGridPre.Xp j).V (toGridPre.Xp (j + 1)).V → ℂ) →
    (toGridPre.Xp j).Cusp R.θ →ₗ[ℂ] (toGridPre.Xp (j + 1)).Cusp R.θ

  ioD : ∀ i, (WO (P (i + 1)).V (P i).V → ℂ) → (P (i + 1)).Cusp R.θ →ₗ[ℂ] (P i).Cusp R.θ

  ioU : ∀ i, (WO (P (i + 1)).V (P i).V → ℂ) → (P i).Cusp R.θ →ₗ[ℂ] (P (i + 1)).Cusp R.θ
namespace GridDat
variable {R} (G : GridDat R)
def ioX (t : T) (i : ℕ) : ∀ j, (WO (G.V (i + 1) j).V (G.V i j).V → ℂ) → G.CV i j →ₗ[ℂ] G.CV (i + 1) j
  | 0 => G.gridInclusionColumnZero i
  | j + 1 => G.gridInclusionColumnSucc t i j
structure IsLifts : Prop where

  X : ∀ t i j, i < D.R.m → j ≤ D.R.m → ∀ f, IsFinVec R.ψ R.θ true (G.V (i + 1) j) (G.V i j) f →
    (G.X i j).IsLift R.ψ R.θ true (G.meas t i j) f (G.ioX t i j f)

  th : ∀ t i j, i ≤ D.R.m → j < D.R.m → ∀ f, IsFinVec R.ψ R.θ false (G.V i j) (G.V i (j + 1)) f →
    (G.th t i j).IsLift R.ψ R.θ false (G.meas t i (j + 1)) f (G.ioT t i j f)

  col : ∀ t j, j < D.R.m → ∀ f, IsFinVec R.ψ R.θ false (G.Xp j) (G.Xp (j + 1)) f →
    (G.col t j).IsLift R.ψ R.θ false (G.measX j) f (G.ioC t j f)

  dn : ∀ i, i < D.R.m → ∀ f, IsFinVec R.ψ R.θ true (G.P (i + 1)) (G.P i) f →
    (G.dn i).IsLift R.ψ R.θ true (G.mP (i + 1)) f (G.ioD i f)

  up : ∀ i, i < D.R.m → ∀ f, IsFinVec R.ψ R.θ true (G.P (i + 1)) (G.P i) f →
    (G.dn i).IsLiftConj R.ψ R.θ true (G.ItU i) (G.mP i) f (G.ioU i f)
structure Is : Prop where

  pre : G.toGridPre.Is

  lifts : G.IsLifts
def colLift (t : T) (j : ℕ) (f : ∀ i, WO (G.V (i + 1) j).V (G.V i j).V → ℂ) (n : ℕ) : G.CV 0 j →ₗ[ℂ] G.CV n j :=
  Nat.rec (motive := fun n => G.CV 0 j →ₗ[ℂ] G.CV n j) LinearMap.id (fun n L => G.ioX t n j (f n) ∘ₗ L) n
def rowLift (t : T) (i : ℕ) (f : ∀ j, WO (G.V i j).V (G.V i (j + 1)).V → ℂ) (n : ℕ) : G.CV i n →ₗ[ℂ] G.CV i 0 :=
  Nat.rec (motive := fun n => G.CV i n →ₗ[ℂ] G.CV i 0) LinearMap.id (fun n L => L ∘ₗ G.ioT t i n (f n)) n
def chiLift (Φ : G.Data R) (n : ℕ) : G.CV 0 0 →ₗ[ℂ] G.CV n 0 :=
  Nat.rec (motive := fun n => G.CV 0 0 →ₗ[ℂ] G.CV n 0) LinearMap.id (fun n L => G.gridInclusionColumnZero n (G.datum Φ n) ∘ₗ L) n
end GridDat
example (G : GridPre R) : (G.V 0 0).V = Yc D 0 ∧ (G.V 0 0).M = R.MY 0 := ⟨rfl, rfl⟩
example (t : T) (j : ℕ) : (GridPre.muAt R t (j + 1) (rkV D 0 j), GridPre.muAt R t (j + 1) (rkV D 0 (j + 1))) =
    Lift.chrStep (R.toLevCh.mu t) R.eta (j + 1) := by
  have hr : Odd D.R.r := by
    have h1 := D.R.k_even; have h2 := D.R.m_even; have h3 := D.R.two_le_m
    unfold Ranks.r; grind
  rw [Lift.chrStep_eq_att _ _ hr D.R.t_odd (Nat.le_add_left 1 j)]
  simp [rkV]
example (i : ℕ) : rkP D (i + 1) + i = rkV D (i + 1) 0 ∧ rkV D D.R.m D.R.m + 1 = rkX D D.R.m := by
  have e : sLen D - 1 = D.R.r + 5 := rfl
  refine ⟨?_, ?_⟩ <;> simp only [rkP, rkV, rkX, e] <;> simp only [sLen] <;> ring
example (t : T) (P : PolF D (Yc D 1).rank (Yc D 0).rank) :
    fock R.ψ R.θ false (nodeY R 0) (nodeY R 1) (R.vY t 0) P = R.ptY t 0 P := rfl
end GlobalTheory.Grid
end


