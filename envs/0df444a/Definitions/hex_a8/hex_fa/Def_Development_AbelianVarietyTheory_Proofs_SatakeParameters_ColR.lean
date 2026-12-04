-- Prove2me | Definitions.hex_a8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColR
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColR
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:09:22.600152+00:00
-- url     : https://prove2.me/theorems/a8fa9770-b881-59c3-a95a-78ee0d2433e1
-- title:
--   Col R
-- statement:
--   Definitions and structural lemmas for Col R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColR.lean

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.MainNotions.G (HH)
noncomputable section
namespace GlobalTheory.DFrame
variable (D : D7)
def rho {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (z : Bool × HH D) : D.host.E →+* ℂ_[p] :=
  (ι : ℂ →+* ℂ_[p]).comp (TaylorLogMetric.embT D (tauPl D z))
abbrev JJ (n : Bool × HH D → ℕ) (N N' : ℕ) : Type :=
  (Σ z : Bool × HH D, Fin (n z)) × ((Bool × HH D) × Fin N) × ((Bool × HH D) × Fin N')
def rowL {N : ℕ} (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (σ : Bool × HH D → 𝓞 D.host.E)
    (l : (Bool × HH D) × Fin N) : Fin N → D.host.E :=
  fun j => (σ l.1 : D.host.E) * (P (tauPl D l.1))⁻¹ l.2 j
def colR {N' : ℕ} (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E) (σ' : Bool × HH D → 𝓞 D.host.E)
    (r : (Bool × HH D) × Fin N') : Fin N' → D.host.E :=
  fun i => (σ' r.1 : D.host.E) * P' (tauPl D r.1) i r.2
def mat {n : Bool × HH D → ℕ} {N N' : ℕ} (a : ∀ z, Fin (n z) → D.host.E)
    (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E)
    (σ σ' : Bool × HH D → 𝓞 D.host.E) (j : JJ D n N N') : Matrix (Fin N') (Fin N) D.host.E :=
  Matrix.of fun i k => a j.1.1 j.1.2 * colR D P' σ' j.2.2 i * rowL D P σ j.2.1 k
def vecF {X : Fields} (s : Seam D X) {N N' : ℕ} (M : Matrix (Fin N') (Fin N) D.host.E) : DVar X.Tau N N' → ℂ :=
  fun k => TaylorLogMetric.embT D (s.iT k.1) (M k.2.1 k.2.2)
def act {X : Fields} (s : Seam D X) (N N' : ℕ) (e : 𝓞 D.host.E) : (DVar X.Tau N N' → ℂ) →ₗ[ℂ] (DVar X.Tau N N' → ℂ) where
  toFun x := fun k => TaylorLogMetric.embT D (s.iT k.1) (e : D.host.E) * x k
  map_add' x y := by funext k; simp [mul_add]
  map_smul' c x := by funext k; simp; ring
def gc {p : ℕ} [Fact p.Prime] {n : Bool × HH D → ℕ} (cκ : Bool × HH D → ℂ_[p]) (r : ∀ z, Fin (n z) → ℂ_[p])
    (z : Bool × HH D) (α : Σ z : Bool × HH D, Fin (n z)) : ℂ_[p] :=
  if α.1 = z then cκ z * r α.1 α.2 else 0
def pc {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) {N : ℕ} (σ : Bool × HH D → 𝓞 D.host.E) (z : Bool × HH D)
    (l : (Bool × HH D) × Fin N) (a : Fin N) : ℂ_[p] :=
  if l = (z, a) then (rho D ι z (σ z : D.host.E))⁻¹ else 0
def coef {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) {n : Bool × HH D → ℕ} {N N' : ℕ} (cκ : Bool × HH D → ℂ_[p])
    (r : ∀ z, Fin (n z) → ℂ_[p]) (σ σ' : Bool × HH D → 𝓞 D.host.E) (j : JJ D n N N')
    (x : (Bool × HH D) × Fin N × Fin N') : ℂ_[p] :=
  gc D cκ r x.1 j.1 * pc D ι σ x.1 j.2.1 x.2.1 * pc D ι σ' x.1 j.2.2 x.2.2
def uu {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) {n : Bool × HH D → ℕ} (cκ : Bool × HH D → ℂ_[p])
    (r : ∀ z, Fin (n z) → ℂ_[p]) (a : ∀ z, Fin (n z) → D.host.E) (t : HH D) : ℂ_[p] :=
  ∑ α, ∑ α', gc D cκ r (false, t) α * rho D ι (false, t) (a α.1 α.2 * D.host.conj (a α'.1 α'.2)) *
    gc D cκ r (true, t) α'
end GlobalTheory.DFrame


