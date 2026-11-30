-- Prove2me | Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:59:00.631055+00:00
-- url     : https://prove2.me/theorems/b3fb7745-d58e-4b9a-af8d-a31570015b1c
-- title:
--   Ring Condition Of Delta Invariants
-- statement:
--   Definitions and structural lemmas for Ring Condition Of Delta Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingConditionOfDeltaInvariants.lean

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
namespace Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
section PS
variable {R : Type} [CommRing R]
theorem algHom_ext_X (f g : PowerSeries R →ₐ[R] PowerSeries R)
    (h : f PowerSeries.X = g PowerSeries.X)
    (h0 : PowerSeries.constantCoeff (f PowerSeries.X) = 0) : f = g := by
  have hpoly : ∀ p : Polynomial R, f (p : PowerSeries R) = g (p : PowerSeries R) := by
    have hc : f.comp (Polynomial.coeToPowerSeries.algHom R) =
        g.comp (Polynomial.coeToPowerSeries.algHom R) := by
      apply Polynomial.algHom_ext
      simpa using h
    intro p
    simpa using AlgHom.congr_fun hc p
  refine AlgHom.ext fun a => PowerSeries.ext fun k => ?_
  obtain ⟨t, b, ha⟩ : ∃ (t : Polynomial R) (b : PowerSeries R),
      a = (t : PowerSeries R) + PowerSeries.X ^ (k + 1) * b := by
    obtain ⟨b, hb⟩ : PowerSeries.X ^ (k + 1) ∣ a - (PowerSeries.trunc (k + 1) a : PowerSeries R) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hm, sub_self]
    exact ⟨_, b, by rw [← hb]; ring⟩
  obtain ⟨c, hcX⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hcX' : g PowerSeries.X = PowerSeries.X * c := by rw [← h]; exact hcX
  subst ha
  simp [hcX, hcX', hpoly t, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul']
theorem constCoeff_algHom (f : PowerSeries R →ₐ[R] PowerSeries R)
    (h0 : PowerSeries.constantCoeff (f PowerSeries.X) = 0) (a : PowerSeries R) :
    PowerSeries.constantCoeff (f a) = PowerSeries.constantCoeff a := by
  obtain ⟨c, hcX⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hC : ∀ r : R, f (PowerSeries.C r) = PowerSeries.C r := by
    intro r
    rw [← mul_one (PowerSeries.C r), ← PowerSeries.smul_eq_C_mul, map_smul, map_one]
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const a]
  simp [hC, hcX]
end PS
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
variable (W) in

abbrev Ring9 : Prop :=
  Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀ (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O))
variable (W) in

def Inv1 (a : PowerSeries O) : Prop := ∀ δ ∈ W.DelF, W.γ₀ δ a = a
theorem diag_mem_AΔ {a : PowerSeries O} (h : Inv1 W a) : (fun _ => a : LetA O n) ∈ W.AΔ := by
  show ∀ δ ∈ W.DelF, W.γA δ (fun _ => a) = fun _ => a
  intro δ hδ
  funext i
  first
    | exact h δ hδ
    | simp [Formalism.BasicNotions.LocWach.γA, Formalism.BasicNotions.letγ, h δ hδ]
theorem p_sub_one_ne (PD : PeriodData G Qp K₀ K B BdR) : PD.p - 1 ≠ 0 := by
  have := PD.hp.two_le
  omega
theorem π₀₁_eq (hR : Ring9 W) : ∃ w : PowerSeries O, IsUnit w ∧
    W.π₀₁ = w * PowerSeries.X ^ (PD.p - 1) := by
  obtain ⟨-, -, ⟨w, hw⟩, -⟩ := hR
  refine ⟨(w : LetA O n) 0, w.isUnit.map (Pi.evalRingHom (fun _ : ZMod n => PowerSeries O) 0), ?_⟩
  first
    | exact congrFun hw 0
    | simpa [Formalism.BasicNotions.LocWach.π₀, Formalism.BasicNotions.letπ] using congrFun hw 0
theorem π₀₁_const (hR : Ring9 W) : PowerSeries.constantCoeff W.π₀₁ = 0 := by
  obtain ⟨w, -, hw⟩ := π₀₁_eq hR
  rw [hw, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (p_sub_one_ne PD), mul_zero]
theorem π₀₁_inv (hR : Ring9 W) : Inv1 W W.π₀₁ := by
  obtain ⟨h1, -⟩ := hR
  have h1' : ∀ δ ∈ W.DelF, W.γA δ W.π₀ = W.π₀ := h1
  intro δ hδ
  exact congrFun (h1' δ hδ) 0
def ιOf (hR : Ring9 W) : PowerSeries O →ₐ[O] PowerSeries O :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' (π₀₁_const hR))
theorem ιOf_apply (hR : Ring9 W) (a : PowerSeries O) : ιOf hR a = PowerSeries.subst W.π₀₁ a := by
  first
    | rfl
    | simp [ιOf, PowerSeries.coe_substAlgHom]
theorem ιOf_X (hR : Ring9 W) : ιOf hR PowerSeries.X = W.π₀₁ := by
  rw [ιOf_apply]
  exact PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (π₀₁_const hR))
theorem ιOf_const (hR : Ring9 W) (a : PowerSeries O) :
    PowerSeries.constantCoeff (ιOf hR a) = PowerSeries.constantCoeff a := by
  exact constCoeff_algHom (ιOf hR) (by rw [ιOf_X]; exact π₀₁_const hR) a
theorem ιOf_inv (hR : Ring9 W) (a : PowerSeries O) : Inv1 W (ιOf hR a) := by
  intro δ hδ
  have hX : ((W.γ₀ δ).comp (ιOf hR)) PowerSeries.X = (ιOf hR) PowerSeries.X := by
    rw [AlgHom.comp_apply, ιOf_X]
    exact π₀₁_inv hR δ hδ
  have h0 : PowerSeries.constantCoeff (((W.γ₀ δ).comp (ιOf hR)) PowerSeries.X) = 0 := by
    rw [hX, ιOf_X]
    exact π₀₁_const hR
  exact AlgHom.congr_fun (algHom_ext_X _ _ hX h0) a
theorem ιOf_full (hR : Ring9 W) (a : PowerSeries O) (ha : Inv1 W a) : ∃ f, ιOf hR f = a := by
  have hR' : Ring9 W := hR
  obtain ⟨-, h2, -⟩ := hR'
  obtain ⟨f, hf, -⟩ := h2 (fun _ => a) (diag_mem_AΔ ha)
  refine ⟨f 0, ?_⟩
  rw [ιOf_apply]
  exact (hf 0).symm
theorem ιOf_inj (hR : Ring9 W) : Function.Injective (ιOf hR) := by
  intro f g hfg
  have hR' : Ring9 W := hR
  obtain ⟨-, h2, -⟩ := hR'
  obtain ⟨F, -, hF⟩ := h2 (fun _ => ιOf hR f) (diag_mem_AΔ (ιOf_inv hR f))
  have e1 := hF (fun _ => f) (fun i => by
    show ιOf hR f = PowerSeries.subst W.π₀₁ f
    exact ιOf_apply hR f)
  have e2 := hF (fun _ => g) (fun i => by
    show ιOf hR f = PowerSeries.subst W.π₀₁ g
    rw [hfg]
    exact ιOf_apply hR g)
  exact congrFun (e1.trans e2.symm) 0
def pre (hR : Ring9 W) (a : PowerSeries O) (ha : Inv1 W a) : PowerSeries O :=
  Classical.choose (ιOf_full hR a ha)
theorem ι_pre (hR : Ring9 W) (a : PowerSeries O) (ha : Inv1 W a) : ιOf hR (pre hR a ha) = a := by
  exact Classical.choose_spec (ιOf_full hR a ha)
structure ComΔ (W : LocWach PD LL O v n) (ψ : PowerSeries O →ₐ[O] PowerSeries O) : Prop where
  const : PowerSeries.constantCoeff (ψ PowerSeries.X) = 0
  comm : ∀ δ ∈ W.DelF, ∀ a, W.γ₀ δ (ψ a) = ψ (W.γ₀ δ a)
theorem ComΔ.inv {ψ : PowerSeries O →ₐ[O] PowerSeries O} (hψ : ComΔ W ψ) {a : PowerSeries O}
    (ha : Inv1 W a) : Inv1 W (ψ a) := by
  intro δ hδ
  rw [hψ.comm δ hδ a, ha δ hδ]
theorem comΔ_φ : ComΔ W W.φ₀ where
  const := by rw [W.φ₀_X, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  comm δ _ a := (W.γ₀_comm δ a).symm
theorem comΔ_γ (g : W.Gam) : ComΔ W (W.γ₀ g) where
  const := (W.γ₀_X g).1
  comm δ _ a := by
    rw [← AlgHom.mul_apply, ← AlgHom.mul_apply, ← map_mul, ← map_mul, mul_comm]
theorem pre_const (hR : Ring9 W) {ψ : PowerSeries O →ₐ[O] PowerSeries O} (hψ : ComΔ W ψ) :
    PowerSeries.constantCoeff (pre hR (ψ W.π₀₁) (hψ.inv (π₀₁_inv hR))) = 0 := by
  rw [← ιOf_const hR, ι_pre, constCoeff_algHom ψ hψ.const, π₀₁_const hR]
def liftOf (hR : Ring9 W) {ψ : PowerSeries O →ₐ[O] PowerSeries O} (hψ : ComΔ W ψ) :
    PowerSeries O →ₐ[O] PowerSeries O :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' (pre_const hR hψ))
theorem liftOf_X (hR : Ring9 W) {ψ : PowerSeries O →ₐ[O] PowerSeries O} (hψ : ComΔ W ψ) :
    liftOf hR hψ PowerSeries.X = pre hR (ψ W.π₀₁) (hψ.inv (π₀₁_inv hR)) := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' (pre_const hR hψ)
  first
    | exact PowerSeries.subst_X hs
    | (simp only [liftOf, PowerSeries.coe_substAlgHom]; exact PowerSeries.subst_X hs)
theorem ι_liftOf (hR : Ring9 W) {ψ : PowerSeries O →ₐ[O] PowerSeries O} (hψ : ComΔ W ψ)
    (a : PowerSeries O) : ιOf hR (liftOf hR hψ a) = ψ (ιOf hR a) := by
  have hX : ((ιOf hR).comp (liftOf hR hψ)) PowerSeries.X = (ψ.comp (ιOf hR)) PowerSeries.X := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, liftOf_X, ι_pre, ιOf_X]
  have h0 : PowerSeries.constantCoeff (((ιOf hR).comp (liftOf hR hψ)) PowerSeries.X) = 0 := by
    rw [hX, AlgHom.comp_apply, ιOf_X, constCoeff_algHom ψ hψ.const, π₀₁_const hR]
  exact AlgHom.congr_fun (algHom_ext_X _ _ hX h0) a
def baseIdOf (hR : Ring9 W) : BaseId W where
  Bs :=
    { ℓ := PD.p
      φ := liftOf hR comΔ_φ
      γ := liftOf hR (comΔ_γ W.gamK)
      comm := fun a => by
        apply ιOf_inj hR
        rw [ι_liftOf, ι_liftOf, ι_liftOf, ι_liftOf, W.γ₀_comm] }
  ι := ιOf hR
  ι_X := ιOf_X hR
  ι_φ := ι_liftOf hR comΔ_φ
  ι_γ := ι_liftOf hR (comΔ_γ W.gamK)
  ι_Δ := fun δ hδ a => ιOf_inv hR a δ hδ
  ℓ_eq := rfl
variable (W) in

def qP₁ : PowerSeries O := W.π₀₁ + ((PD.p : ℕ) : PowerSeries O)
section Dom
variable [IsDomain O]
end Dom
def ValRing (O : Type) [CommRing O] [Algebra O LL] (v : AddValuation LL (WithTop ℚ)) : Prop :=
  Function.Injective (algebraMap O LL) ∧ (∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) ∧
    ∀ o : O, 0 ≤ v (algebraMap O LL o)
section Complete
variable {R : Type} [CommRing R] (J : Ideal R)
end Complete
section Rec
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
end Rec
end Formalism.MainNotions.WachCoordinates.Br


