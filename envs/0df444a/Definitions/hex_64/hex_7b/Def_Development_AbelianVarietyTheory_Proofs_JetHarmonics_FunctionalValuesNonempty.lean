-- Prove2me | Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FunctionalValuesNonempty
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FunctionalValuesNonempty
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T04:19:31.463627+00:00
-- url     : https://prove2.me/theorems/647b6d31-5cfd-52b9-be91-d542ffaa6f5a
-- title:
--   Functional Values Nonempty
-- statement:
--   Definitions and structural lemmas for Functional Values Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FunctionalValuesNonempty.lean

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
import Definitions.hex_89.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPosHermOfPositive
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b4.hex_e9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_form_eq
import Theorems.hex_97.hex_3a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_pairing_of_sum
import Theorems.hex_98.hex_1d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_Exponent_smul_right
import Theorems.hex_06.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_pairing_of_sum
import Theorems.hex_03.hex_46.Thm_GlobalTheory_PointStepCompare_emb_bar
import Theorems.hex_03.hex_11.Thm_GlobalTheory_PointStepCompare_exists_exponent
import Theorems.hex_e2.hex_a6.Thm_GlobalTheory_PointStepCompare_exists_functional
import Theorems.hex_39.hex_1f.Thm_GlobalTheory_PointStepCompare_isBalancedSpace
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_PointStepCompare_projective_of_free
import Theorems.hex_72.hex_18.Thm_GlobalTheory_PointStepCompare_rankOne_balanced
import Theorems.hex_8b.hex_d0.Thm_GlobalTheory_PointStepCompare_re_outer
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LeastExponentCompare
open NumberField Formalism.MainNotions.ModuliIntegralCharts
open GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem (bar balancedForms quad IsPosSemidef IsPosDef Exponent pairing pairingValues IsPhiC)
open GlobalTheory.IndefiniteRowSideFullHecke.BalancedHermitianSpace (IsBalancedSpace evalSum)
open GlobalTheory.IndefiniteRowSideFullHecke.PairingFromOuterAgreement (outer IsPosHerm)
variable {E : Type} [Field E] [NumberField E]
theorem finite_projective_iff (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y] :
    (Module.Finite (𝓞 E) Y ∧ Module.Projective (𝓞 E) Y) ↔ (Module.Finite ℤ Y ∧ Module.Free ℤ Y) := by
  constructor
  · rintro ⟨hf, hp⟩
    have hfin : Module.Finite ℤ Y := Module.Finite.trans (𝓞 E) Y
    have hfl : Module.Flat ℤ Y := Module.Flat.trans ℤ (𝓞 E) Y
    exact ⟨hfin, inferInstance⟩
  · rintro ⟨hf, hfr⟩
    exact ⟨Module.Finite.of_restrictScalars_finite ℤ (𝓞 E) Y, GlobalTheory.PointStepCompare.projective_of_free E⟩
variable [IsCMField E] {cj : E → E}
def IsConj (cj : E → E) : Prop := ∀ c : 𝓞 E, cj c = IsCMField.complexConj E (c : E)
variable {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
theorem isBalancedSpace (h : IsConj cj) : IsBalancedSpace E (SymB cj Y) := by
  intro β
  change ((∀ a b, β a b = β b a) ∧ ∀ (c c' : 𝓞 E), (c' : E) = cj (c : E) → ∀ a b, β (c • a) b = β a (c' • b)) ↔ _
  constructor
  · rintro ⟨hs, hb⟩
    refine ⟨hs, fun a x y => hb a _ ?_ x y⟩
    rw [h a, IsCMField.coe_ringOfIntegersComplexConj]
  · rintro ⟨hs, hb⟩
    refine ⟨hs, fun c c' hc x y => ?_⟩

    have hc' : c' = IsCMField.ringOfIntegersComplexConj E c := by
      apply RingOfIntegers.ext
      rw [hc, h c, IsCMField.coe_ringOfIntegersComplexConj]
    rw [hc']
    exact hb c x y
variable (Y) in

def formsEquiv (h : IsConj cj) : SymB cj Y ≃ₗ[ℝ] balancedForms E Y where
  toFun β := ⟨AddMonoidHom.mk' (fun x => ((β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) x).toAddMonoidHom)
      (fun x x' => by ext y; simp),
    ((isBalancedSpace h _).1 β.2).1, ((isBalancedSpace h _).1 β.2).2⟩
  invFun β := ⟨LinearMap.mk₂ ℤ (fun x y => β.1 x y) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp),
    (isBalancedSpace h _).2 ⟨β.2.1, β.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
def Admissible (l : SymB cj Y →ₗ[ℝ] ℝ) : Prop :=
  (∀ β : SymB cj Y, (∀ a c, ∃ z : ℤ, (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a c = z) → ∃ z : ℤ, l β = z) ∧
    ∀ β : SymB cj Y, (∀ a, 0 ≤ (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a a) → β ≠ 0 → 0 < l β
def functionalValues (b : SymB cj Y) : Set ℝ := {x | ∃ l : SymB cj Y →ₗ[ℝ] ℝ, Admissible l ∧ x = l b}
def exponentOfOuter {n : ℕ} (x x' : Fin n → Y) (hl : IsPosHerm E (outer E x x')) : Exponent E Y where
  form := AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (fun y' => outer E x x' y y')
      (fun y' y'' => by simp [outer, mul_add, Finset.sum_add_distrib]))
    (fun y y'' => by ext y'; simp [outer, add_mul, Finset.sum_add_distrib])
  smul_left a y y' := by simp [outer, Finset.mul_sum, mul_assoc]
  hermitian := hl.1
  pos τ y hy := hl.2 y hy τ
variable [Module.Finite (𝓞 E) Y] [Module.Projective (𝓞 E) Y]
theorem exists_outer (e : Exponent E Y) : ∃ (n : ℕ) (x x' : Fin n → Y),
    (∀ y y', e.form y y' = outer E x x' y y') ∧ IsPosHerm E (outer E x x') := by
  obtain ⟨D⟩ := GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.nonempty_dualSystem E Y

  let g : Fin (D.n * D.n) ≃ Fin D.n × Fin D.n := finProdFinEquiv.symm
  let x : Fin (D.n * D.n) → Y := fun k => e.form (D.y (g k).1) (D.y (g k).2) • D.e (g k).1
  let x' : Fin (D.n * D.n) → Y := fun k => D.e (g k).2
  have hfo : ∀ y y', e.form y y' = outer E x x' y y' := by
    intro y y'
    rw [D.form_eq e y y']
    exact (Equiv.sum_comp g (fun p => y (e.form (D.y p.1) (D.y p.2) • D.e p.1) * bar E (y' (D.e p.2)))).symm
  refine ⟨D.n * D.n, x, x', hfo, ?_, ?_⟩
  · intro η η'
    rw [← hfo, ← hfo]
    exact e.hermitian η η'
  · intro η hη τ
    rw [← hfo]
    exact e.pos τ η hη
theorem exists_exponent (h : IsConj cj) {l : SymB cj Y →ₗ[ℝ] ℝ} (hl : Admissible l) :
    ∃ e : Exponent E Y, ∀ β, l β = pairing e (formsEquiv Y h β) := by
  obtain ⟨_, _⟩ := (finite_projective_iff (E := E) Y).1 ⟨inferInstance, inferInstance⟩
  obtain ⟨n, x, x', hpos, hval⟩ :=
    GlobalTheory.PointStepCompare.exists_exponent E (isBalancedSpace (Y := Y) h) l hl.1 hl.2
  refine ⟨exponentOfOuter x x' hpos, fun β => ?_⟩
  rw [hval β, GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairing_of_sum _ _ x x' (fun y y' => rfl)]
  rfl
theorem exists_functional (h : IsConj cj) {w : 𝓞 E} (hw : w + bar E w = 1) (e : Exponent E Y) :
    ∃ l : SymB cj Y →ₗ[ℝ] ℝ, Admissible l ∧ ∀ β, l β = pairing e (formsEquiv Y h β) := by
  obtain ⟨_, _⟩ := (finite_projective_iff (E := E) Y).1 ⟨inferInstance, inferInstance⟩
  obtain ⟨n, x, x', hfo, hpos⟩ := exists_outer e
  obtain ⟨l, hi, hp, hl⟩ := GlobalTheory.PointStepCompare.exists_functional E (isBalancedSpace (Y := Y) h) hw hpos
  refine ⟨l, ⟨hi, hp⟩, fun β => ?_⟩
  rw [hl β, GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairing_of_sum e _ x x' hfo]
  rfl
theorem exponent_ext (h : IsConj cj) {e e' : Exponent E Y}
    (hp : ∀ β, pairing e (formsEquiv Y h β) = pairing e' (formsEquiv Y h β)) : e = e' := by

  have hdiag : ∀ (f : Exponent E Y) (η : Module.Dual (𝓞 E) Y) (τ : E →+* ℂ),
      pairing f (formsEquiv Y h ⟨GlobalTheory.PointStepCompare.rankOne E η τ,
        (isBalancedSpace h _).2 (GlobalTheory.PointStepCompare.rankOne_balanced E η τ)⟩) = (τ (f.form η η : E)).re / 2 := by
    intro f η τ
    obtain ⟨n, x, x', hfo, -⟩ := exists_outer f
    rw [GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairing_of_sum f _ x x' hfo, hfo, GlobalTheory.PointStepCompare.re_outer E x x' η τ]
    rfl

  have him : ∀ (f : Exponent E Y) (η : Module.Dual (𝓞 E) Y) (τ : E →+* ℂ), (τ (f.form η η : E)).im = 0 := by
    intro f η τ
    have h2 : τ (f.form η η : E) = starRingEnd ℂ (τ (f.form η η : E)) := by
      conv_lhs => rw [f.hermitian η η]
      exact GlobalTheory.PointStepCompare.emb_bar E τ _
    have h3 := congrArg Complex.im h2
    rw [Complex.conj_im] at h3
    linarith
  have hself : ∀ η, e.form η η = e'.form η η := by
    intro η
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    apply RingOfIntegers.ext
    apply τ.injective
    apply Complex.ext
    · have h1 := hp ⟨GlobalTheory.PointStepCompare.rankOne E η τ,
        (isBalancedSpace h _).2 (GlobalTheory.PointStepCompare.rankOne_balanced E η τ)⟩
      rw [hdiag, hdiag] at h1
      linarith
    · rw [him e, him e']

  obtain ⟨a, ha⟩ : ∃ a : 𝓞 E, bar E a ≠ a := by
    by_contra hcon
    push Not at hcon
    apply IsCMField.complexConj_ne_one (K := E)
    apply AlgEquiv.ext
    intro z
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) z
    have hu : ∀ u : 𝓞 E, IsCMField.complexConj E (algebraMap (𝓞 E) E u) = algebraMap (𝓞 E) E u := by
      intro u
      have := congrArg (fun t : 𝓞 E => (t : E)) (hcon u)
      simpa using this
    rw [map_div₀, hu, hu, AlgEquiv.one_apply]

  have hform : ∀ y y', e.form y y' = e'.form y y' := by
    intro y y'
    have expand : ∀ (f : Exponent E Y) (c : 𝓞 E), f.form (y + c • y') (y + c • y') =
        f.form y y + c * bar E c * f.form y' y' + bar E c * f.form y y' + c * bar E (f.form y y') := by
      intro f c
      simp only [map_add, AddMonoidHom.add_apply, f.smul_left, f.smul_right]
      rw [f.hermitian y y']
      ring
    have E1 := (expand e 1).symm.trans ((hself _).trans (expand e' 1))
    have E2 := (expand e a).symm.trans ((hself _).trans (expand e' a))
    rw [hself y, hself y'] at E1 E2
    simp only [map_one, one_mul, mul_one] at E1
    have hprod : (a - bar E a) * (e.form y y' - e'.form y y') = 0 := by
      linear_combination a * E1 - E2
    rcases mul_eq_zero.1 hprod with h0 | h0
    · exact absurd (sub_eq_zero.1 h0).symm ha
    · exact sub_eq_zero.1 h0
  cases e
  cases e'
  congr 1
  exact AddMonoidHom.ext fun y => AddMonoidHom.ext fun y' => hform y y'
def exponentEquiv (h : IsConj cj) {w : 𝓞 E} (hw : w + bar E w = 1) :
    Exponent E Y ≃ {l : SymB cj Y →ₗ[ℝ] ℝ // Admissible l} :=
  Equiv.ofBijective
    (fun e => ⟨(exists_functional h hw e).choose, (exists_functional h hw e).choose_spec.1⟩)
    ⟨fun e e' he => exponent_ext h fun β => by
      rw [← (exists_functional h hw e).choose_spec.2, ← (exists_functional h hw e').choose_spec.2]
      exact LinearMap.congr_fun (congrArg Subtype.val he) β,
    fun l => by
      obtain ⟨e, he⟩ := exists_exponent h l.2
      exact ⟨e, Subtype.ext (LinearMap.ext fun β =>
        ((exists_functional h hw e).choose_spec.2 β).trans (he β).symm)⟩⟩
section Host
open Formalism.BasicNotions
end Host
end GlobalTheory.LeastExponentCompare
end


