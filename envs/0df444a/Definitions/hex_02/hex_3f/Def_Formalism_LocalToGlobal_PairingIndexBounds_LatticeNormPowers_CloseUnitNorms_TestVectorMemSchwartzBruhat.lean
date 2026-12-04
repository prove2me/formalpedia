-- Prove2me | Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:04:25.721923+00:00
-- url     : https://prove2.me/theorems/023fed60-4a62-59f0-9f80-b0cf7d339664
-- title:
--   Test Vector Mem Schwartz Bruhat
-- statement:
--   Definitions and structural lemmas for Test Vector Mem Schwartz Bruhat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/TestVectorMemSchwartzBruhat.lean

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_27.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_add_right
import Theorems.hex_27.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_herm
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
open scoped BigOperators
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable (D : D7)
theorem test_vector_mem_schwartz_bruhat (x : D.host.E) : D.host.φ₀ x ∈ Qbar := by
  rw [mem_algebraicClosure_iff]
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom D.host.φ₀.toRatAlgHom
def Lp {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) : D.host.E →+* ℂ_[p] :=
  lam.comp (D.host.φ₀.codRestrict (Qbar : IntermediateField ℚ ℂ) (test_vector_mem_schwartz_bruhat D))
variable {p : ℕ} [hp : Fact p.Prime]
section Kstr
variable (D : D7)
abbrev bet : D.host.E := D.host.sqd
abbrev oE (z : 𝓞 D.host.K) : D.host.E := ((z : D.host.K) : D.host.E)
end Kstr
section PadicK
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
end PadicK
section Alg
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
end Alg
section Lat
variable {D : D7} {N N' : ℕ}
theorem Hf_smul_left (T : Tor D) (c : ℂ) (x y : VC D N N') :
    Hf D T (c • x) y = c * Hf D T x y := by
  simp only [Hf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]
theorem Hf_smul_right (T : Tor D) (c : ℂ) (x y : VC D N N') :
    Hf D T x (c • y) = starRingEnd ℂ c * Hf D T x y := by
  rw [Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_herm T (c • y) x, Hf_smul_left, map_mul,
    ← Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_herm]
theorem Hf_zero_right (T : Tor D) (x : VC D N N') : Hf D T x 0 = 0 := by
  have := Hf_smul_right T 0 x 0
  rw [zero_smul, map_zero, zero_mul] at this
  exact this
def HfR (T : Tor D) (x : VC D N N') : VC D N N' →+ ℂ where
  toFun y := Hf D T x y
  map_zero' := Hf_zero_right T x
  map_add' y y' := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_add_right T x y y'
def imIntSub (T : Tor D) (x : VC D N N') : AddSubgroup (VC D N N') where
  carrier := {v | ∃ k : ℤ, (Hf D T x v).im = k}
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k + l, by
      show (Hf D T x (a + b)).im = _
      rw [Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_add_right, Complex.add_im, hk, hl]; push_cast; ring⟩
  zero_mem' := ⟨0, by simp [Hf_zero_right]⟩
  neg_mem' := by
    rintro a ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h0 := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_add_right T x a (-a)
    rw [add_neg_cancel, Hf_zero_right] at h0
    have h1 := congrArg Complex.im h0
    rw [Complex.add_im, Complex.zero_im] at h1
    push_cast
    linarith
end Lat
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
section Tor0
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
theorem embV_add (A B : Matrix (Fin N') (Fin N) D.host.E) :
    embV D (tor0 D cc δ) (A + B) = embV D (tor0 D cc δ) A + embV D (tor0 D cc δ) B := by
  funext τ i j
  simp [embV, tor0]
variable (D cc δ) in

def embVh : Matrix (Fin N') (Fin N) D.host.E →+ VC D N N' where
  toFun := embV D (tor0 D cc δ)
  map_zero' := by funext τ i j; simp [embV, tor0]
  map_add' := embV_add
variable (D cc δ) in

def ee {r : ℕ} (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (i : Fin r) : VC D N N' :=
  δ • embV D (tor0 D cc δ) (b i)
variable (D cc δ) in

def Xv {r m : ℕ} (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (y : Fin r → Fin m) : VC D N N' :=
  ∑ j, ((y j : ℕ) : ℂ) • ee D cc δ b j
end Tor0
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
section Sums
end Sums
section Main
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Main
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
section StepA
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable (D cc δ) in

def smulHom (A : Matrix (Fin N') (Fin N) D.host.E) : ℂ →+ VC D N N' where
  toFun w := w • embV D (tor0 D cc δ) A
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b _
end StepA
section StepC
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable (D cc δ) in

def locSub {r : ℕ} (p : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) : AddSubgroup (VC D N N') where
  carrier := {v | ∃ (B : Matrix (Fin N') (Fin N) D.host.E) (s : ℕ) (κ : Fin r → 𝓞 D.host.K),
    v = δ • embV D (tor0 D cc δ) B ∧ Nat.Coprime s p ∧ (s : D.host.E) • B = ∑ i, oE D (κ i) • b i}
  zero_mem' := ⟨0, 1, 0, by
    show (0 : VC D N N') = δ • (embVh D cc δ) 0
    rw [map_zero, smul_zero], Nat.coprime_one_left p, by simp [oE]⟩
  add_mem' := by
    rintro v1 v2 ⟨B1, s1, κ1, rfl, hs1, h1⟩ ⟨B2, s2, κ2, rfl, hs2, h2⟩
    refine ⟨B1 + B2, s1 * s2, fun i => (s2 : 𝓞 D.host.K) * κ1 i + (s1 : 𝓞 D.host.K) * κ2 i,
      by rw [embV_add, smul_add], Nat.Coprime.mul_left hs1 hs2, ?_⟩
    have e1 : ((s1 * s2 : ℕ) : D.host.E) • B1 = (s2 : D.host.E) • ((s1 : D.host.E) • B1) := by
      rw [smul_smul, Nat.cast_mul, mul_comm]
    have e2 : ((s1 * s2 : ℕ) : D.host.E) • B2 = (s1 : D.host.E) • ((s2 : D.host.E) • B2) := by
      rw [smul_smul, Nat.cast_mul]
    rw [smul_add, e1, e2, h1, h2, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
  neg_mem' := by
    rintro v ⟨B, s, κ, rfl, hs, h⟩
    refine ⟨-B, s, -κ, ?_, hs, ?_⟩
    · show -(δ • (embVh D cc δ) B) = δ • (embVh D cc δ) (-B)
      rw [map_neg, smul_neg]
    · rw [smul_neg, h, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [oE, neg_smul]
end StepC
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Formalism.L2.PairingIndexBounds.Xf.XiOneP


