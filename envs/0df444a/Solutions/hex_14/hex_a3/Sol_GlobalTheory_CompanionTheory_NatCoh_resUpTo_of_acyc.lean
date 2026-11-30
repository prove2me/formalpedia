-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.resUpTo_of_acyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:02:37.234865+00:00
-- url     : https://prove2.me/submissions/d1039a7c-ccf9-4593-a852-7a8ffd499562

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_CompanionTheory_NatCoh_ini_E
import Theorems.hex_0a.hex_93.Thm_GlobalTheory_CompanionTheory_NatCoh_len_E
import Theorems.hex_bd.hex_61.Thm_GlobalTheory_CompanionTheory_NatCoh_gp_zero
import Theorems.hex_0d.hex_ab.Thm_GlobalTheory_CompanionTheory_NatCoh_gp_add
import Theorems.hex_bd.hex_74.Thm_GlobalTheory_CompanionTheory_NatCoh_d_eq
import Theorems.hex_90.hex_d5.Thm_GlobalTheory_CompanionTheory_NatCoh_exact_hi
import Theorems.hex_a5.hex_59.Thm_GlobalTheory_CompanionTheory_NatCoh_cochain_degree_zero_subsingleton
import Theorems.hex_83.hex_3f.Thm_GlobalTheory_CompanionTheory_NatCoh_dp0
import Theorems.hex_70.hex_69.Thm_GlobalTheory_CompanionTheory_NatCoh_exact_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution : ∀ {R : Type} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M] (N : SingleObj (Multiplicative ℕ) ⥤ ModuleCat.{w} R) (a : M →ₗ[R] N.obj (SingleObj.star _)) (s : R), (∀ x, (N.map (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd 1)).hom (a x) = a x) → InjUpTo s a → ExactUpTo s a ((N.map (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd 1)).hom - LinearMap.id) → SurjUpTo s ((N.map (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd 1)).hom - LinearMap.id) → (cx N).ResUpTo s (aug N fun _ => a) := by
  intro R _ M _ _ N a s hfix hinj hex hsurj
  have hg : ∀ k x, gp N k (a x) = a x := by
    intro k x
    induction k with
    | zero => exact gp_zero N _
    | succ k ih => rw [gp_add, ih]; exact hfix x
  refine ⟨fun x => ?_, fun x hx => ?_, fun y hy => ?_, fun n y hy => ?_⟩
  · funext t
    have h := d_eq N (n := 0) (fun _ => a x) t
    refine h.trans ?_
    rw [dp0, hg]
    simp
    rfl
  · exact hinj x (congrFun hx m0)
  · let y' : Ch 0 → Vv N := y
    have h1 : (d N 0 y (E 1 m0) : Vv N) = 0 := congrFun hy (E 1 m0)
    have h2 := d_eq N (n := 0) y' (E 1 m0)
    rw [dp0, len_E, ini_E] at h2
    have h3 : gp N 1 (y' m0) - y' m0 = 0 := by
      have h4 := h2.symm.trans h1
      have h5 : y' m0 - gp N 1 (y' m0) = 0 := by simpa [sub_eq_add_neg] using h4
      rw [← neg_sub, h5, neg_zero]
    obtain ⟨x, hx⟩ := hex (y' m0) (by rw [LinearMap.sub_apply]; exact h3)
    refine ⟨x, funext fun t => ?_⟩
    rw [cochain_degree_zero_subsingleton t m0]
    exact hx
  · cases n with
    | zero =>
      obtain ⟨x, hx⟩ := exact_one N s hsurj y hy
      exact ⟨x, funext hx⟩
    | succ p =>
      obtain ⟨z, hz⟩ := exact_hi N y hy
      refine ⟨s • (z : Cn N (p + 1)), ?_⟩
      change d N (p + 1) (s • (z : Cn N (p + 1))) = _
      rw [map_smul]
      exact congrArg (s • ·) (funext hz)
end GlobalTheory.CompanionTheory.NatCoh
