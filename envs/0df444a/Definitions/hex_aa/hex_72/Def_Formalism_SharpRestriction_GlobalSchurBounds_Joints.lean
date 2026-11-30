-- Prove2me | Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_Joints
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:28:12.98205+00:00
-- url     : https://prove2.me/theorems/aa72cbb7-3fa8-41e0-a1f6-5c09c36adbd0
-- title:
--   Joints
-- statement:
--   Definitions and structural lemmas for Joints, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/Joints.lean

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_fe.hex_02.Thm_P2M_UpperTheory_Comparison__toE_bij_c11c42203b6c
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
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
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
noncomputable section
namespace Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
open IsDedekindDomain TensorProduct Formalism.MainNotions.UnusedSlot33 in

def StabLink (D : D7) (u : D.what₂.Word) : Prop :=
  ∀ c : (D.mem u).C.cls 0,
  ∃ σ : D.host.E →ₐ[D.host.F] D.host.E, (∀ x, σ x = D.host.conj x) ∧
  ∃ J : Matrix (Fin D.R.k) (Fin D.R.k) D.host.E, IsHerm (σ : D.host.E →+* D.host.E) J ∧ IsDef σ J ∧
  ∃ g : ℕ, g.Prime ∧ 2 * D.R.f * D.R.k < g - 1 ∧
  ∃ v : HeightOneSpectrum (𝓞 D.host.F), ((g : 𝓞 D.host.F) ∈ v.asIdeal) ∧
  letI := tensTop (F := D.host.F) (E := D.host.E) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)
  letI := tensTop (F := D.host.F) (E := D.host.E) (v.adicCompletion D.host.F)
  ∃ U : Subgroup (GL (Fin D.R.k) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)),
    U ≤ UPts σ J (FiniteAdeleRing (𝓞 D.host.F) D.host.F) ∧
    IsCompact (U : Set (GL (Fin D.R.k) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F))) ∧
    IsOpen {x : UPts σ J (FiniteAdeleRing (𝓞 D.host.F) D.host.F) | (x : GL _ _) ∈ U} ∧
  ∃ Uw : Subgroup (GL (Fin D.R.k) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F)),
    IsProG g Uw ∧ (∀ w ∈ U, bc (prV v) w ∈ Uw) ∧
  ∃ y ∈ UPts σ J (FiniteAdeleRing (𝓞 D.host.F) D.host.F),
  ∃ ι : (D.mem u).C.stab 0 c →*
      ↥(ratPts σ J (FiniteAdeleRing (𝓞 D.host.F) D.host.F) ⊓ U.map (MulAut.conj y).toMonoidHom),
    Function.Injective ι
section DlogL
open DirichletCharacter
open scoped ComplexConjugate
end DlogL
def jnt_KEquiv (D : D7) : D.host.K ≃ₐ[ℚ] Kd (D.host.cycEmb D.host.sqd) :=
  (IntermediateField.equivMap D.host.K D.host.cycEmb).trans
    (IntermediateField.equivOfEq (by
      unfold Formalism.HC.HostRaw.K Kd
      rw [IntermediateField.adjoin_map]
      simp))
def OmLink (D : D7) (T : Formalism.MainNotions.TaylorLogMetric.Tor D) : Prop :=
  ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M), Formalism.MainNotions.TaylorLogMetric.DataIn D T M ∧
    ∀ τ, D.gx.logOmMean τ = Formalism.MainNotions.TaylorLogMetric.meanLogOm D T.abelian₂ M τ
def ThFree (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (i : ℕ), i < D.R.m →
    ∀ (s : D.what₂.LL →+* ℂ) (L₁ : (D.mem u).C.cls i) (L₁' : (D.mem u).C.cls (i + 1)),
      (D.fm u).thFree i s L₁ L₁' = Formalism.MainNotions.flipTwoThree.thetaLocalFactorAtIndex D u i s
def ThLink (D : D7) (T : Formalism.MainNotions.TaylorLogMetric.Tor D) (e : Formalism.MainNotions.TaylorLogMetric.FamE D) : Prop :=
  ∀ (u : D.what₂.Word) (i : ℕ), i < D.R.m →
    ∃ (L : Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E))
      (L' : Submodule (𝓞 D.host.E) (Fin (D.R.N (i + 1)) → D.host.E)),
      Formalism.MainNotions.TaylorLogMetric.admitted D (D.R.N i) (D.R.N (i + 1)) L L' ∧
      ∃ (M : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ M), Formalism.MainNotions.TaylorLogMetric.DataIn D T M ∧
        Formalism.MainNotions.TaylorLogMetric.CoefIn D (e (D.R.N i) (D.R.N (i + 1)) L L') M ∧
        (∑ s : D.what₂.LL →+* ℂ, Real.log (Formalism.MainNotions.flipTwoThree.thetaLocalFactorAtIndex D u i s ^ 2)) /
            (Fintype.card (D.what₂.LL →+* ℂ) : ℝ) =
          Formalism.MainNotions.TaylorLogMetric.meanLogNormSq D T L L' M (e (D.R.N i) (D.R.N (i + 1)) L L')
def ThLinkLe (D : D7) (T : Formalism.MainNotions.TaylorLogMetric.Tor D) (e : Formalism.MainNotions.TaylorLogMetric.FamE D) : Prop :=
  ∀ (u : D.what₂.Word) (i : ℕ), i < D.R.m →
    ∃ (L : Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E))
      (L' : Submodule (𝓞 D.host.E) (Fin (D.R.N (i + 1)) → D.host.E)),
      Formalism.MainNotions.TaylorLogMetric.admitted D (D.R.N i) (D.R.N (i + 1)) L L' ∧
      ∃ (M : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ M), Formalism.MainNotions.TaylorLogMetric.DataIn D T M ∧
        Formalism.MainNotions.TaylorLogMetric.CoefIn D (e (D.R.N i) (D.R.N (i + 1)) L L') M ∧
        (∑ s : D.what₂.LL →+* ℂ, Real.log (Formalism.MainNotions.flipTwoThree.thetaLocalFactorAtIndex D u i s ^ 2)) /
            (Fintype.card (D.what₂.LL →+* ℂ) : ℝ) ≤
          Formalism.MainNotions.TaylorLogMetric.meanLogNormSq D T L L' M (e (D.R.N i) (D.R.N (i + 1)) L L')
def Cl22 (D : D7) (C : ℝ) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (χ : Formalism.MainNotions.TaylorLogMetric.IdE D → ℂ)
    (e : Formalism.MainNotions.TaylorLogMetric.FamE D) : Prop :=
  Formalism.MainNotions.TaylorLogMetric.vec22 D (Formalism.MainNotions.TaylorLogMetric.tor0 D cc δ) e ∧ Formalism.MainNotions.TaylorLogMetric.th22 D (Formalism.MainNotions.TaylorLogMetric.tor0 D cc δ) C e ∧
    Formalism.MainNotions.TaylorLogMetric.eq22 D (Formalism.MainNotions.TaylorLogMetric.tor0 D cc δ) χ e ∧ Formalism.MainNotions.TaylorLogMetric.int22 D (Formalism.MainNotions.TaylorLogMetric.tor0 D cc δ) e ∧
    Formalism.MainNotions.TaylorLogMetric.mom22 D cc δ e ∧ Formalism.MainNotions.TaylorLogMetric.LargerSupportMomentCondition D cc δ e ∧ Formalism.MainNotions.TaylorLogMetric.str22 D (Formalism.MainNotions.TaylorLogMetric.tor0 D cc δ) e
def ExistsTwelfthRootCharacterThetaFamily (D : D7) (C : ℝ) : Prop :=
  ∃ δ : ℂ, Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ ∧ ∃ χ, Formalism.MainNotions.TaylorLogMetric.IsChi D χ ∧
    ∃ e, Cl22 D C D.host.ccK δ χ e ∧ ThLinkLe D (Formalism.MainNotions.TaylorLogMetric.tor0 D D.host.ccK δ) e
section Level
open IsDedekindDomain
open scoped TensorProduct
end Level
namespace ConductorDivisibility
def sU (z : ℤ) : ℤˣ := if z = -1 then -1 else 1
def hN (e a : ℕ) : HGrp e :=
  if h : Nat.Coprime a 2 then hcl e (ZMod.unitOfCoprime a (Nat.Coprime.pow_right (e + 2) h)) else 1
def Phi (D : D7) (a : ℕ) : D.R.GG :=
  if h : a.Coprime D.host.condN then D.host.art (ZMod.unitOfCoprime a h) else 1
def MM (D : D7) : ℕ := D.host.QS * D.host.q * D.host.d
theorem Phi_of_coprime (D : D7) {a : ℕ} (h : a.Coprime D.host.condN) :
    Phi D a = D.host.art (ZMod.unitOfCoprime a h) := by
  rw [Phi, dif_pos h]
theorem Phi_one (D : D7) : Phi D 1 = 1 := by
  rw [Phi, dif_pos (Nat.coprime_one_left _)]
  have h1 : ZMod.unitOfCoprime 1 (Nat.coprime_one_left D.host.condN) = 1 := Units.ext (by simp)
  rw [h1, map_one]
theorem Phi_mul (D : D7) {a b : ℕ} (ha : a.Coprime (MM D)) (hb : b.Coprime (MM D)) :
    Phi D (a * b) = Phi D a * Phi D b := by
  have ha' : a.Coprime D.host.condN := ha
  have hb' : b.Coprime D.host.condN := hb
  rw [Phi_of_coprime D ha', Phi_of_coprime D hb', Phi_of_coprime D (Nat.Coprime.mul_left ha' hb'), ← map_mul]
  congr 1
  exact Units.ext (by simp)
theorem MM_ne_zero (D : D7) : MM D ≠ 0 := by
  have h2 : 2 ∣ D.host.QS := (dvd_pow_self 2 (by omega)).trans D.host.tower_dvd
  have hqd : D.host.q * D.host.d ≠ 0 := by
    intro h0
    have hc := D.host.QS_coprime
    rw [h0, Nat.coprime_zero_right] at hc
    rw [hc] at h2
    omega
  have hQ := D.host.QS_pos
  unfold MM
  rw [mul_assoc]
  exact Nat.mul_ne_zero (by omega) hqd
def xiOf (D : D7) (ψ : ZetaZeroFreeRegion.Chr D) : DirichletCharacter ℂ D.host.condN :=
  MulChar.ofUnitHom ((ψ.comp (MonoidHom.inr G0 (D.R.MA))).comp
    ((MonoidHom.snd G0 D.R.MA).comp D.host.art))
section Analysis
open MeasureTheory Set Filter Topology
def tM {N : ℕ} (χ : DirichletCharacter ℂ N) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, (abelian₂ n : ℂ) * χ (n : ZMod N) * ((max (t / n - 1) 0 : ℝ) : ℂ)
end Analysis
def LL (D : D7) : ℕ := D.host.QS * D.host.q * D.host.d
theorem LL_ne_zero (D : D7) : LL D ≠ 0 := by
  exact MM_ne_zero D
instance (D : D7) : NeZero (LL D) := ⟨LL_ne_zero D⟩
theorem MM_dvd_LL (D : D7) : MM D ∣ LL D := by
  unfold MM LL
  exact dvd_rfl
theorem Phi_congr (D : D7) {a b : ℕ} (ha : a.Coprime (MM D)) (hb : b.Coprime (MM D))
    (h : (a : ZMod (LL D)) = b) : Phi D a = Phi D b := by
  rw [Phi_of_coprime D ha, Phi_of_coprime D hb]
  congr 1
  exact Units.ext h
theorem Phi_val (D : D7) (x : ZMod (LL D)) (a : ℕ) (hx : x.val.Coprime (MM D))
    (ha : a.Coprime (MM D)) (h : x = (a : ZMod (LL D))) : Phi D x.val = Phi D a := by
  exact Phi_congr D hx ha (by rw [ZMod.natCast_zmod_val]; exact h)
theorem unit_cop (D : D7) (u : (ZMod (LL D))ˣ) : (u : ZMod (LL D)).val.Coprime (MM D) :=
  Nat.Coprime.coprime_dvd_right (MM_dvd_LL D) (ZMod.val_coe_unit_coprime u)
def Theta (D : D7) : (ZMod (LL D))ˣ →* D.R.GG where
  toFun u := Phi D (u : ZMod (LL D)).val
  map_one' := by
    rw [← Phi_one D]
    exact Phi_val D _ 1 (unit_cop D 1) (Nat.coprime_one_left _) (by simp)
  map_mul' u v := by
    rw [← Phi_mul D (unit_cop D u) (unit_cop D v)]
    exact Phi_val D _ _ (unit_cop D (u * v)) (Nat.Coprime.mul_left (unit_cop D u) (unit_cop D v))
      (by push_cast; simp)
end ConductorDivisibility
namespace ConductorLiftingHypotheses
section
open ConductorDivisibility
theorem factQ (D : D7) : Fact D.host.q.Prime := ⟨D.host.hyp.1⟩
theorem factD (D : D7) : Fact D.host.d.Prime := ⟨D.host.hyp.2.1⟩
attribute [local instance] factQ factD
abbrev Md (D : D7) : Formalism.LFunctionChainParameters.characterSumData.ArithData D.R.A := UpperTheory.Comparison₂.arith D.host.toHostRaw
def Teq (e : Formalism.HC.Frame) : e.GG ≃ Formalism.D5.E0 × e.A :=
  Equiv.ofBijective (fun g => (UpperTheory.Comparison₂.toE e g).toAdd)
    (Multiplicative.toAdd.bijective.comp (UpperTheory.Comparison₂.toE_bij e).1)
theorem Teq_mul (e : Formalism.HC.Frame) (g g' : e.GG) : Teq e (g * g') = Teq e g + Teq e g' := by
  simp only [Teq, Equiv.ofBijective_apply, map_mul, toAdd_mul]
theorem Teq_one (e : Formalism.HC.Frame) : Teq e 1 = 0 := by
  simp only [Teq, Equiv.ofBijective_apply, map_one, toAdd_one]
theorem Teq_symm_add (e : Formalism.HC.Frame) (x y : Formalism.D5.E0 × e.A) :
    (Teq e).symm (x + y) = (Teq e).symm x * (Teq e).symm y := by
  apply (Teq e).injective
  rw [Teq_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
def psiA (D : D7) (ψ : ZetaZeroFreeRegion.Chr D) : AddChar (Formalism.D5.E0 × D.R.A) ℂ where
  toFun x := ((ψ ((Teq D.R.toFrame).symm x) : ℂˣ) : ℂ)
  map_zero_eq_one' := by
    have h : (Teq D.R.toFrame).symm 0 = 1 := by rw [Equiv.symm_apply_eq, Teq_one]
    simp [h]
  map_add_eq_mul' x y := by
    rw [Teq_symm_add, map_mul, Units.val_mul]
theorem hostN_ne (D : D7) : D.host.condN ≠ 0 := by
  exact ConductorDivisibility.MM_ne_zero D
def chi0 (D : D7) (ψ : ZetaZeroFreeRegion.Chr D) : DirichletCharacter ℂ D.host.condN :=
  Formalism.LFunctionChainParameters.LHost.dirChar (UpperTheory.Comparison₂.recH D.host.toHostRaw) (psiA D ψ)
theorem induced_character_conductor_pos (D : D7) (ψ : ZetaZeroFreeRegion.Chr D) : 0 < (chi0 D ψ).conductor := by
  haveI : NeZero D.host.condN := ⟨hostN_ne D⟩
  first
    | exact Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero _ (hostN_ne D))
    | exact Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero _)
def chiM (D : D7) (ψ : ZetaZeroFreeRegion.Chr D) : Σ N : ℕ+, DirichletCharacter ℂ N :=
  ⟨⟨(chi0 D ψ).conductor, induced_character_conductor_pos D ψ⟩, (chi0 D ψ).primitiveCharacter⟩
end
end ConductorLiftingHypotheses
namespace JSW
section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain
open scoped TensorProduct ENNReal
section SW
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E)
def SchurWeightFiniteness : Prop :=
  3 ≤ M → ∀ (β : F), β ≠ 0 → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E)
    (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℝ≥0∞) (Φi : (Fin 1 → Fin M → Ainf F ⊗[F] E) → ℝ≥0∞)
    (Φf : (Fin 1 → Fin M → Af F ⊗[F] E) → ℂ)
    (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin 1 → Fin M → Fv F v ⊗[F] E) → ℂ),
    Measurable Φi → (∀ X, Φi X ≠ ⊤) → IsPureFin b Φf Φv → (∀ v Y, 0 ≤ (Φv v Y).re ∧ (Φv v Y).im = 0) →
    (∀ X, Φ X = Φi (projInf X) * ENNReal.ofReal (Φf (projFin X)).re) →
    AllSome (IsCharAF F) fun ψ =>
    StandardLattice.OnH F E σ M J fun μ 𝓕 =>
    StandardLattice.OnSD F E σ M J ψ 1 (Ainf F) (Fv F) (fun s t => psiInf F ψ (s * t)) (fun v s t => psiV F ψ v (s * t))
      fun μi νi μv νv =>
      (∃ fi : Ainf F → Measure (Fin 1 → Fin M → Ainf F ⊗[F] E),
        IsFibreFamily μi (fun X => qR (Ainf F) σ J (X 0)) id Set.univ νi {c | ∀ w, c w ≠ 0} fi) ∧
      (∃ fv : ∀ v, Fv F v → Measure (Fin 1 → Fin M → Fv F v ⊗[F] E),
        ∀ v, IsFibreFamily (μv v) (fun X => qR (Fv F v) σ J (X 0)) id Set.univ (νv v) {c | c ≠ 0}
          (fv v)) ∧
      ∀ (fi : Ainf F → Measure (Fin 1 → Fin M → Ainf F ⊗[F] E))
        (fv : ∀ v, Fv F v → Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)),
        IsFibreFamily μi (fun X => qR (Ainf F) σ J (X 0)) id Set.univ νi {c | ∀ w, c w ≠ 0} fi →
        (∀ v, IsFibreFamily (μv v) (fun X => qR (Fv F v) σ J (X 0)) id Set.univ (νv v) {c | c ≠ 0}
          (fv v)) →
        Multipliable (fun v => ∫⁻ X, ENNReal.ofReal (Φv v X).re ∂(fv v (algebraMap F (Fv F v) β))) ∧
        meanL μ 𝓕 (fun h => ∑' x : {x : Fin 1 → Fin M → E | x 0 ≠ 0 ∧
            hE σ J (x 0) (x 0) = algebraMap F E β},
          Φ (h⁻¹ • ratTup (F := F) (AF F) (x : Fin 1 → Fin M → E))) =
        (∫⁻ X, Φi X ∂(fi (algebraMap F (Ainf F) β))) *
          ∏' v, ∫⁻ X, ENNReal.ofReal (Φv v X).re ∂(fv v (algebraMap F (Fv F v) β))
end SW
end
end JSW
def JointsOpen : List String := []
end Formalism.MainNotions.GlobalTheoryTheory
end


