-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.finInv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:11:06.956665+00:00
-- url     : https://prove2.me/submissions/8c1a4ac4-4441-4efb-91c9-354c057fb300

import Mathlib
import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_03.hex_45.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin
import Theorems.hex_ea.hex_b9.Thm_PositivityTheory_ThKF0_Grow_Fi_eventually_fix
import Theorems.hex_cd.hex_54.Thm_PositivityTheory_ThKF0_Grow_Fi_exists_pi
import Theorems.hex_cf.hex_19.Thm_PositivityTheory_ThKF0_Grow_Fi_dot_fst
import Theorems.hex_80.hex_ee.Thm_PositivityTheory_ThKF0_Grow_Fi_dot_snd
import Theorems.hex_5c.hex_7d.Thm_PositivityTheory_ThKF0_Grow_Fi_integralPoint_natCast_smul
import Theorems.hex_99.hex_74.Thm_GlobalTheory_CompanionTheory_AdelicHeis_isLocallyConstant_fin
import Theorems.hex_1a.hex_3c.Thm_GlobalTheory_CompanionTheory_AdelicHeis_norm_eq_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace FiniteInvarianceProof
open PositivityTheory.ThKF0.Grow.Fi
open scoped Matrix NNReal ENNReal Classical Pointwise
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

private theorem fix_pure {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (f : SInf F κ) {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ w : Pt F κ, IntP w → schr ψ ((m : AF F) • w) (pureA F f g) = pureA F f g := by
  let ψf : AddChar (Af F) ℂ := ψ.compAddMonoidHom (AddMonoidHom.inr (Ainf F) (Af F))
  have hl : IsLocallyConstant ψf := GlobalTheory.CompanionTheory.AdelicHeis.isLocallyConstant_fin ψf
    (hψ.1.comp (continuous_const.prodMk continuous_id)) fun x => GlobalTheory.CompanionTheory.AdelicHeis.norm_eq_one ψ hψ.1 hψ.2.1 _
  obtain ⟨U, hU, U', hU', h⟩ := mem_nhds_prod_iff.1 (eventually_fix ψf hl ψf.map_zero_eq_one (⅟(2 : AF F)).2 hg)
  obtain ⟨N, hN, h1⟩ := exists_pi U hU
  obtain ⟨N', hN', h2⟩ := exists_pi U' hU'
  refine ⟨N * N', Nat.mul_pos hN hN', fun w hw => funext fun x => ?_⟩
  have hw' := integralPoint_natCast_smul hw (N * N')
  have e1 : (fun i => ((((N * N' : ℕ) : AF F) • w).1 i).2) = (N * N') • fun i => (w.1 i).2 := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul]; rfl
  have e2 : (fun i => ((((N * N' : ℕ) : AF F) • w).2 i).2) = (N * N') • fun i => (w.2 i).2 := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul]; rfl
  have key := h (Set.mk_mem_prod (h1 _ (dvd_mul_right N N') (fun i => (w.1 i).2) fun i => (hw.1 i).2)
    (h2 _ (dvd_mul_left N' N) (fun i => (w.2 i).2) fun i => (hw.2 i).2)) fun i => (x i).2
  rw [← e1, ← e2] at key
  generalize ((N * N' : ℕ) : AF F) • w = u at hw' key
  have p : ψ (x ⬝ᵥ u.2 + ⅟(2 : AF F) * (u.1 ⬝ᵥ u.2)) = ψf (((fun i => (x i).2) ⬝ᵥ fun i => (u.2 i).2) +
      (⅟(2 : AF F)).2 * ((fun i => (u.1 i).2) ⬝ᵥ fun i => (u.2 i).2)) := by
    rw [← dot_snd, ← dot_snd]
    refine congrArg ψ (Prod.ext ?_ rfl)
    change (x ⬝ᵥ u.2).1 + (⅟(2 : AF F)).1 * (u.1 ⬝ᵥ u.2).1 = 0
    rw [dot_fst _ _ fun i => (hw'.2 i).1, dot_fst _ _ fun i => (hw'.2 i).1, mul_zero, add_zero]
  have q : (fun i => InfiniteAdeleRing.ringEquiv_mixedSpace F ((x + u.1) i).1) =
      fun i => InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1 := by
    funext i
    change InfiniteAdeleRing.ringEquiv_mixedSpace F ((x i).1 + (u.1 i).1) = _
    rw [(hw'.1 i).1, add_zero]
  simp only [schr, pureA]
  rw [p, q, mul_left_comm]
  exact congrArg _ key

private theorem fix {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ w : Pt F κ, IntP w → schr ψ ((m : AF F) • w) Φ = Φ := by
  induction hΦ using Submodule.span_induction with
  | mem Φ h =>
    obtain ⟨f, g, hg, rfl⟩ := h
    exact fix_pure hψ f hg
  | zero => exact ⟨1, le_rfl, fun w _ => funext fun x => by simp [schr]⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm, h⟩ := ha
    obtain ⟨m', hm', h'⟩ := hb
    refine ⟨m * m', Nat.mul_pos hm hm', fun w hw => funext fun x => ?_⟩
    have e1 := congrFun (h _ (integralPoint_natCast_smul hw m')) x
    have e2 := congrFun (h' _ (integralPoint_natCast_smul hw m)) x
    rw [smul_smul] at e1 e2
    rw [mul_comm] at e2
    rw [Nat.cast_mul, Pi.add_apply, ← e1, ← e2]
    simp only [schr, Pi.add_apply, mul_add]
  | smul c a _ ha =>
    obtain ⟨m, hm, h⟩ := ha
    refine ⟨m, hm, fun w hw => funext fun x => ?_⟩
    rw [Pi.smul_apply, ← congrFun (h w hw) x]
    simp only [schr, Pi.smul_apply, smul_eq_mul]
    ring


end FiniteInvarianceProof

theorem solution : FinInv := by
  intro F _ _ κ _ ψ hψ Φ hΦ
  obtain ⟨m, hm, h⟩ := FiniteInvarianceProof.fix hψ hΦ
  refine ⟨m, hm, fun T s d c hT hs w hw => ?_⟩
  rw [← hT.impl _ Φ hΦ, map_smul, Nat.cast_mul, mul_smul, h _ (hs.fin w hw)]

