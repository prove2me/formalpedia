-- Prove2me | Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T17:58:25.684184+00:00
-- url     : https://prove2.me/theorems/931342d7-9531-5e97-a881-1c0212548350
-- title:
--   Pair Structure On Line
-- statement:
--   Definitions and structural lemmas for Pair Structure On Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairStructureOnLine.lean

import Mathlib
import Definitions.hex_5f.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_NoSecondTypeWeight
import Definitions.hex_9e.hex_96.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOnePOf
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Finset
namespace GlobalTheory.CompanionTheory.RealMult
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
abbrev Lt (n : ℕ) : Type := Bool × Fin n × Fin n
abbrev Ix (n : ℕ) : Type := Bool × Pos n
abbrev Cr (n : ℕ) (V : Type) : Type := Finset (Ix n) → V
def keyR (i : Ix n) : ℕ := (if i.1 then n * n else 0) + CompanionTheory.D.LK.key i.2
def sgR (i : Ix n) (A : Finset (Ix n)) : ℂ := (-1) ^ (A.filter fun j => keyR j < keyR i).card
def cp (p q r : Pos n) : ℂ :=
  (if p.1.2 = q.1.1 ∧ r.1 = (p.1.1, q.1.2) then 1 else 0) - (if q.1.2 = p.1.1 ∧ r.1 = (q.1.1, p.1.2) then 1 else 0)
def cst (i j k : Ix n) : ℂ := if k.1 = (i.1 && j.1) then cp i.2 j.2 k.2 else 0
def dl (c : Fin n) (p : Pos n) : ℂ := (if p.1.1 = c then 1 else 0) - (if p.1.2 = c then 1 else 0)
def dA (s : Bool) (c : Fin n) (i k : Ix n) : ℂ :=
  if i.2 = k.2 then
    (if s then (if i.1 then (if k.1 then dl c i.2 else -dl c i.2) else 0)
      else (if k.1 then 0 else dl c i.2))
  else 0
section Chains
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def annR (i : Ix n) : Module.End ℂ (Cr n V) where
  toFun x := fun A => if i ∈ A then 0 else sgR i A • x (insert i A)
  map_add' x y := by funext A; by_cases h : i ∈ A <;> simp [h]
  map_smul' c x := by funext A; by_cases h : i ∈ A <;> simp [h, smul_comm c]
def creR (i : Ix n) : Module.End ℂ (Cr n V) where
  toFun x := fun A => if i ∈ A then sgR i A • x (A.erase i) else 0
  map_add' x y := by funext A; by_cases h : i ∈ A <;> simp [h]
  map_smul' c x := by funext A; by_cases h : i ∈ A <;> simp [h, smul_comm c]
def liftR (n : ℕ) {V' : Type} [AddCommGroup V'] [Module ℂ V'] (T : V →ₗ[ℂ] V') : Cr n V →ₗ[ℂ] Cr n V' :=
  T.compLeft (Finset (Ix n))
def rl (E1 E2 : Fin n → Fin n → Module.End ℂ V) (i : Ix n) : Module.End ℂ V :=
  if i.1 then E1 i.2.1.1 i.2.1.2 + E2 i.2.1.1 i.2.1.2 else E2 i.2.1.1 i.2.1.2
def bdR (E1 E2 : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ (Cr n V) :=
  (∑ i : Ix n, (liftR n (rl E1 E2 i) : Module.End ℂ (Cr n V)) * annR i) +
    (1 / 2 : ℂ) • ∑ i : Ix n, ∑ j : Ix n, ∑ k : Ix n, cst i j k • (creR k * annR j * annR i)
def trR (E1 E2 : Fin n → Fin n → Module.End ℂ V) (s : Bool) (c : Fin n) : Module.End ℂ (Cr n V) :=
  (liftR n (if s then E1 c c else E2 c c) : Module.End ℂ (Cr n V)) +
    ∑ i : Ix n, ∑ k : Ix n, dA s c i k • (creR k * annR i)
def torEv (E1 E2 : Fin n → Fin n → Module.End ℂ V) : FreeAlgebra ℂ (Bool × Fin n) →ₐ[ℂ] Module.End ℂ (Cr n V) :=
  FreeAlgebra.lift ℂ fun p => trR E1 E2 p.1 p.2
def torV (E1 E2 : Fin n → Fin n → Module.End ℂ V) : FreeAlgebra ℂ (Bool × Fin n) →ₐ[ℂ] Module.End ℂ V :=
  FreeAlgebra.lift ℂ fun p => if p.1 then E1 p.2 p.2 else E2 p.2 p.2
def ev2 (E1 E2 : Fin n → Fin n → Module.End ℂ V) : FreeAlgebra ℂ (Lt n) →ₐ[ℂ] Module.End ℂ V :=
  FreeAlgebra.lift ℂ fun p => if p.1 then E1 p.2.1 p.2.2 else E2 p.2.1 p.2.2
structure Pair2 (E1 E2 : Fin n → Fin n → Module.End ℂ V) : Prop where
  gl1 : GlRel E1
  gl2 : GlRel E2
  comm : ∀ a b c d, E1 a b * E2 c d = E2 c d * E1 a b
def rV (E1 E2 : Fin n → Fin n → Module.End ℂ V) : Submodule ℂ V := ⨆ i : Ix n, LinearMap.range (rl E1 E2 i)
end Chains
def omR (n : ℕ) : Finset (Ix n) := univ.filter fun i => i.1 = true
def Inv2 (a : FreeAlgebra ℂ (Lt n)) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V), Pair2 E1 E2 →
    ∀ c d, Commute (E1 c d + E2 c d) (ev2 E1 E2 a)
def cval (lam : Fin n → ℤ) : FreeAlgebra ℂ (Bool × Fin n) →ₐ[ℂ] ℂ :=
  FreeAlgebra.lift ℂ fun p => (((lam p.2 : ℝ) + 2 * rhoV n p.2 : ℝ) : ℂ)
def levB (n : ℕ) : Fin n → ℕ := fun a => (a : ℕ)
def DegR {V : Type} [AddCommGroup V] [Module ℂ V] (j : ℕ) (x : Cr n V) : Prop := ∀ A, x A ≠ 0 → A.card = j
def SuppR {V : Type} [AddCommGroup V] [Module ℂ V] (S : Ix n → Prop) (x : Cr n V) : Prop := ∀ A, x A ≠ 0 → ∀ i ∈ A, S i
def BdSqR : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V), Pair2 E1 E2 →
    bdR E1 E2 * bdR E1 E2 = 0
def TorComm : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V), Pair2 E1 E2 →
    ∀ s c, Commute (trR E1 E2 s c) (bdR E1 E2) ∧ ∀ s' c', Commute (trR E1 E2 s c) (trR E1 E2 s' c')
def CoverR : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V), Pair2 E1 E2 →
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (F1 F2 : Fin n → Fin n → Module.End ℂ Y) (π : Y →ₗ[ℂ] V),
      Pair2 F1 F2 ∧ Function.Surjective π ∧ (∀ a b y, π (F1 a b y) = E1 a b (π y)) ∧
      (∀ a b y, π (F2 a b y) = E2 a b (π y)) ∧
      ∀ (j : ℕ) (x : Cr n Y), DegR (j + 1) x → bdR F1 F2 x = 0 → ∃ t : Cr n Y, DegR (j + 2) t ∧ bdR F1 F2 t = x
def COGen : Prop :=
  ∀ (n : ℕ) (a : FreeAlgebra ℂ (Lt n)) (b : FreeAlgebra ℂ (Bool × Fin n)) (S : Ix n → Prop),
    (∀ i j k, S i → S j → cst i j k ≠ 0 → S k) →
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V), Pair2 E1 E2 →
      (∀ i, S i → Commute (rl E1 E2 i) (ev2 E1 E2 a)) ∧ ∀ x : V, ev2 E1 E2 a x - torV E1 E2 b x ∈ rV E1 E2) →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V), Pair2 E1 E2 →
      ∀ (j : ℕ) (x : Cr n V), DegR j x → SuppR S x → bdR E1 E2 x = 0 →
        ∃ w : Cr n V, DegR (j + 1) w ∧ liftR n (ev2 E1 E2 a) x - torEv E1 E2 b x = bdR E1 E2 w
def HCR : Prop :=
  ∀ (n : ℕ) (a : FreeAlgebra ℂ (Lt n)), Inv2 a → ∃ b : FreeAlgebra ℂ (Bool × Fin n),
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V), Pair2 E1 E2 →
      ∀ x : V, ev2 E1 E2 a x - torV E1 E2 b x ∈ rV E1 E2
def DiracK : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E1 E2 : Fin n → Fin n → Module.End ℂ V) (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A : V →ₗ[ℂ] V),
    IsCoreMod (infOf lam) E1 E2 σ A → ∀ (ν : Fin n → ℝ) (x : V), x ≠ 0 → x ∈ hwSp E1 E2 ν →
      ∃ π : Equiv.Perm (Fin n), 4 * Formalism.REAL.nsq (fun a => (lam a : ℝ) + rhoV n a) ≤
        Formalism.REAL.nsq (ν - rhoV n + rhoV n ∘ π)
def NumShort : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), StrictAnti lam → ∀ ν : Fin n → ℝ, IsSecondTypeWeight lam (levB n) ν → ∀ π : Equiv.Perm (Fin n),
    Formalism.REAL.nsq (ν - rhoV n + rhoV n ∘ π) < 4 * Formalism.REAL.nsq (fun a => (lam a : ℝ) + rhoV n a)
def LiftInv : Prop :=
  ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V),
    Pair2 E1 E2 → (∀ a b (x y : V), inner ℂ (kF E1 E2 a b x) y = inner ℂ x (kF E1 E2 b a y)) →
    (∀ x : V, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ x ∈ S ∧ ∀ a b, ∀ w ∈ S, kF E1 E2 a b w ∈ S) →
    ∀ (μ : Fin n → ℝ) (v w : V), v ≠ 0 → v ∈ hwSp E1 E2 μ → w ∈ hwSp E1 E2 μ → (∃ x ∈ alg E1 E2, x v = w) →
      ∃ a : FreeAlgebra ℂ (Lt n), Inv2 a ∧ ev2 E1 E2 a v = w
def COTop : Prop :=
  ∀ (n : ℕ) (a : FreeAlgebra ℂ (Lt n)), Inv2 a → ∃ b : FreeAlgebra ℂ (Bool × Fin n),
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V), Pair2 E1 E2 →
      ∀ v : V, (∀ p : Pos n, (E1 p.1.1 p.1.2 + E2 p.1.1 p.1.2) v = 0) →
        ∃ w : Cr n V, liftR n (ev2 E1 E2 a) (Pi.single (omR n) v) - torEv E1 E2 b (Pi.single (omR n) v) = bdR E1 E2 w
def ScalTop : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), StrictAnti lam → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E1 E2 : Fin n → Fin n → Module.End ℂ V), AdmFor lam (levB n) E1 E2 → ∀ v ∈ hwSp E1 E2 (m0 lam),
      ∀ b : FreeAlgebra ℂ (Bool × Fin n), ∃ w : Cr n V,
        torEv E1 E2 b (Pi.single (omR n) v) - cval lam b • (Pi.single (omR n) v : Cr n V) = bdR E1 E2 w
def VanKostant : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), StrictAnti lam → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E1 E2 : Fin n → Fin n → Module.End ℂ V), AdmFor lam (levB n) E1 E2 → ∀ (B : Finset (Pos n)) (j : ℕ)
      (z : CompanionTheory.D.LK.Cn n V), B.Nonempty → CompanionTheory.D.LK.Sup (CompanionTheory.D.LK.allT n) ∅ j z →
      CompanionTheory.D.LK.Wt (CompanionTheory.D.LK.allT n) (kF E1 E2) (m0 lam + (2 : ℝ) • rhoV n - CompanionTheory.D.LK.wt B) z →
      CompanionTheory.D.LK.bd (CompanionTheory.D.LK.allT n) (kF E1 E2) z = 0 →
      ∃ t : CompanionTheory.D.LK.Cn n V, CompanionTheory.D.LK.Sup (CompanionTheory.D.LK.allT n) ∅ (j + 1) t ∧
        CompanionTheory.D.LK.Wt (CompanionTheory.D.LK.allT n) (kF E1 E2) (m0 lam + (2 : ℝ) • rhoV n - CompanionTheory.D.LK.wt B) t ∧
        CompanionTheory.D.LK.bd (CompanionTheory.D.LK.allT n) (kF E1 E2) t = z
def InjTop : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), StrictAnti lam → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E1 E2 : Fin n → Fin n → Module.End ℂ V), AdmFor lam (levB n) E1 E2 → ∀ u ∈ hwSp E1 E2 (m0 lam),
      ∀ w : Cr n V, (Pi.single (omR n) u : Cr n V) = bdR E1 E2 w → u = 0
end GlobalTheory.CompanionTheory.RealMult


