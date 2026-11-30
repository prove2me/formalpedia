-- Prove2me | Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:12:44.337478+00:00
-- url     : https://prove2.me/theorems/0c3e3db5-1e52-5732-a1d9-e5788bb26447
-- title:
--   Member Datum Of Flag Tie
-- statement:
--   Definitions and structural lemmas for Member Datum Of Flag Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
namespace GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def co (B : HSp D) (v : B.V) : Fin B.rank → D.host.E := fun k => B.frame.repr v k
def eMat (B : HSp D) {ρ : ℕ} (e : Fin ρ → B.V) : Matrix (Fin B.rank) (Fin ρ) D.host.E := fun k i => B.frame.repr (e i) k
theorem sig_eq (a : D.host.E) : (D.sp.cm.sig : D.host.E →+* D.host.E) a = star a := rfl
theorem hT_co (B : HSp D) (x y : B.V) :
    B.hT x y = ∑ i, ∑ j, star (co B x i) * B.gram i j * co B y j := by
  conv_lhs => rw [← B.frame.sum_repr x, ← B.frame.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [co, HSpace.gram, RingHom.id_apply, starRingEnd_apply]
  ring
theorem cT_mulVec (B : HSp D) {ρ : ℕ} (e : Fin ρ → B.V) (v : B.V) (i : Fin ρ) :
    (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (eMat B e) * B.gram).mulVec (co B v) i = B.hT (e i) v := by
  rw [hT_co, Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Formalism.UG.cT, Matrix.transpose_apply, Matrix.map_apply,
    Finset.sum_mul, sig_eq]
  rfl
theorem cT_mul (B : HSp D) {ρ ρ' : ℕ} (e : Fin ρ → B.V) (e' : Fin ρ' → B.V) (i j) :
    (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (eMat B e) * B.gram * eMat B e') i j = B.hT (e i) (e' j) := by
  rw [← cT_mulVec]; rfl
theorem frameMat_eq (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) : frameMat B A ι = eMat B (fun i => ι (A.frame i)) := by
  funext k i; simp [frameMat, eMat, LinearMap.toMatrix_apply]
theorem hform_co (B : HSp D) (x y : B.V) :
    Formalism.UG.hform (D.sp.cm.sig : D.host.E →+* D.host.E) B.gram (co B x) (co B y) = B.hT x y := by
  rw [hT_co]; rfl
def NS (B : HSp D) {ρ : ℕ} (e : Fin ρ → B.V) : Set (GA D B) :=
  {n | (∀ i, ∃ c : Fin ρ → AE D, (∀ l, i ≤ l → c l = 0) ∧
        actV B n (e i) = vecA B (e i) + ∑ l, c l • vecA B (e l)) ∧
    ∀ x : B.V, (∀ i, B.hD x (e i) = 0) →
      ∃ c : Fin ρ → AE D, actV B n x = vecA B x + ∑ l, c l • vecA B (e l)}
def spanA (B : HSp D) {ρ : ℕ} (e : Fin ρ → B.V) : Submodule (AE D) (Fin B.rank → AE D) :=
  Submodule.span (AE D) (Set.range fun l => vecA B (e l))
def valOf (ψ : AddChar (AF D.host.F) ℂ) (B : HSp D) {ρ : ℕ} (e f : Fin ρ → B.V) (z : B.V) (c : Fin ρ → D.host.E)
    (n : GA D B) : ℂ :=
  ψ (Algebra.trace (AF D.host.F) (AE D)
    (∑ i : Fin ρ, incA D (c i) * hA B (actV B n (Fin.snoc (α := fun _ => B.V) e z i.succ)) (vecA B (f i))))
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem hD_swap_zero {x y : B.V} (h : B.hD x y = 0) : B.hD y x = 0 := by
  have := hT_swap (S := B) h
  rwa [star_zero] at this
def toBes (d : BesselDatum A B ι) : BesDat A B ι where
  ρ := d.ρ
  codim := by rw [d.rank_eq]; omega
  e := eMat B d.e
  e_iso := by
    refine ⟨?_, ?_⟩
    · refine (Fintype.linearIndependent_iff (v := fun i k => eMat B d.e k i)).2 ?_
      intro g hg i
      have h0 : ∑ l, g l • d.e l = 0 := by
        apply B.frame.repr.injective
        refine Finsupp.ext fun k => ?_
        have := congrFun hg k
        simpa [eMat, Finset.sum_apply] using this
      have h1 : B.hT (d.f i) (∑ l, g l • d.e l) = 0 := by rw [h0, map_zero]
      have ef : ∀ l, B.hT (d.f i) (d.e l) = if l = i then 1 else 0 := fun l => d.ef l i
      simpa [map_sum, ef] using h1
    · funext i j; rw [cT_mul]; exact d.ee j i
  e_perp := by funext i j; rw [frameMat_eq, cT_mul]; exact d.eA j _
  z := co B d.z
  z_perpA := by funext i; rw [frameMat_eq, cT_mulVec]; exact d.zA _
  z_perpE := by funext i; rw [cT_mulVec]; exact hD_swap_zero (d.ez i)
  z_ne := by rw [hform_co]; exact d.zz
  c := fun _ => d.θ
  c_ne := fun _ => d.θ_ne
  y := 1
def Same (b : BesDat A B ι) (d : BesselDatum A B ι) : Prop :=
  b.ρ = d.ρ ∧ b.z = co B d.z ∧ NFlag B b.e = d.N ∧ ∀ ψ, ∀ n ∈ d.N, besChar ψ b n = d.psiN ψ n
def ClauseFlag (ψ : AddChar (AF D.host.F) ℂ) (b : BesDat A B ι) (μ : Measure (GA D A)) (𝓕 : Set (GA D A))
    (s : GA D A → GA D B) (φ : GA D A → ℂ) (F : GA D B → ℂ) (C a : ℂ) : Prop :=
  ∀ (μN : Measure (NFlag B b.e)) (𝓕N : Set (NFlag B b.e)), μN.IsHaarMeasure →
    IsFundamentalDomain (NFlagQ B b.e) 𝓕N μN → μN 𝓕N = 1 →
    a = C * ∫ h in 𝓕, ∫ n in 𝓕N, star (φ h) * F ((n : GA D B) * s h * (b.y : GA D B)) *
      star (besChar ψ b (n : GA D B)) ∂μN ∂μ
def ClauseDual (ψ : AddChar (AF D.host.F) ℂ) (d : BesselDatum A B ι) (μ : Measure (GA D A)) (𝓕 : Set (GA D A))
    (s : GA D A → GA D B) (φ : GA D A → ℂ) (F : GA D B → ℂ) (C a : ℂ) : Prop :=
  ∀ ν 𝓝, d.IsUnitPair ν 𝓝 → a = C * d.period ψ μ 𝓕 ν 𝓝 s (fun g => star (φ g)) F
def ClauseOn (H : Subgroup (GA D B)) (χ : GA D B → ℂ) (μ : Measure (GA D A)) (𝓕 : Set (GA D A))
    (s : GA D A → GA D B) (φ : GA D A → ℂ) (F : GA D B → ℂ) (C a : ℂ) : Prop :=
  ∀ (ν : Measure H) (𝓝 : Set H), ν.IsHaarMeasure → IsFundamentalDomain ((GQ B).subgroupOf H) 𝓝 ν → ν 𝓝 = 1 →
    a = C * ∫ h in 𝓕, star (φ h) * ∫ n in 𝓝, F ((n : GA D B) * s h) * star (χ n) ∂ν ∂μ
section Ties
open GlobalTheory.BesselGap
variable {X : ThetaX D} {T : ThetaTied D X} {Wl : WeilTied D X T}
  {piT : D.what₂.Word → 𝓞 D.host.E} {piG : Fin 2 → 𝓞 D.host.E}
def negDatum (d : BesselDatum A B ι) : BesselDatum A B (-ι) :=
  { d with
    isom := fun x y => by simpa using d.isom x y
    eA := fun i x => by simpa [HSpace.hD] using d.eA i x
    fA := fun i x => by simpa [HSpace.hD] using d.fA i x
    zA := fun x => by simpa [HSpace.hD] using d.zA x }
def oneSym (X : ThetaX D) (u₁ : D.what₂.Word) : ThetaX D := { X with posSym := fun _ => X.posSym u₁ }
def oneSymT (T : ThetaTied D X) (u₁) : ThetaTied D (oneSym X u₁) := { T with }
def oneSymW (Wl : WeilTied D X T) (u₁) : WeilTied D (oneSym X u₁) (oneSymT T u₁) :=
  { Wl with om_tw := ⟨Wl.om_tw.1, Wl.om_tw.2, Wl.om_tw.3, Wl.om_tw.4⟩ }
end Ties
end GlobalTheory.BesselCompare
end


