-- Prove2me | Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:47:18.739438+00:00
-- url     : https://prove2.me/theorems/77542581-9ee5-49fa-b379-cfc58de17eda
-- title:
--   Schwartz Family Pairing Integral Commute
-- statement:
--   Definitions and structural lemmas for Schwartz Family Pairing Integral Commute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPairingIntegralCommute.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace GlobalTheory
noncomputable section
abbrev SchwartzJetSpace (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (N : ℕ) : Type :=
  (n : Fin (N + 1)) → BoundedContinuousFunction V (ContinuousMultilinearMap ℝ (fun _ : Fin (n : ℕ) => V) ℂ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
example (N : ℕ) : CompleteSpace (SchwartzJetSpace V N) := inferInstance
example (N : ℕ) : NormedSpace ℂ (SchwartzJetSpace V N) := inferInstance
lemma schwartzJet_norm_bound (K N : ℕ) (f : SchwartzMap V ℂ) (n : Fin (N + 1)) (x : V) :
    ‖((1 + ‖x‖) ^ K : ℝ) • iteratedFDeriv ℝ (n : ℕ) f x‖ ≤
      2 ^ K * (Finset.Iic (K, N)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) f := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact SchwartzMap.one_add_le_sup_seminorm_apply (m := (K, N)) le_rfl (Nat.lt_succ_iff.1 n.2) f x
def schwartzJetFun (K N : ℕ) (f : SchwartzMap V ℂ) : SchwartzJetSpace V N := fun n =>
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ((1 + ‖x‖) ^ K : ℝ) • iteratedFDeriv ℝ (n : ℕ) f x)
    (((continuous_const.add continuous_norm).pow K).smul
      ((f.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)))
    _ (schwartzJet_norm_bound K N f n)
lemma schwartzJetFun_apply (K N : ℕ) (f : SchwartzMap V ℂ) (n : Fin (N + 1)) (x : V) :
    schwartzJetFun K N f n x = ((1 + ‖x‖) ^ K : ℝ) • iteratedFDeriv ℝ (n : ℕ) f x := rfl
def schwartzJet (K N : ℕ) : SchwartzMap V ℂ →ₗ[ℂ] SchwartzJetSpace V N where
  toFun := schwartzJetFun K N
  map_add' f g := by
    funext n; ext x : 1
    simp only [schwartzJetFun_apply, Pi.add_apply, BoundedContinuousFunction.coe_add]
    have e : (⇑(f + g) : V → ℂ) = ⇑f + ⇑g := rfl
    rw [e, iteratedFDeriv_add_apply ((f.smooth ⊤).of_le (by exact_mod_cast le_top)).contDiffAt
      ((g.smooth ⊤).of_le (by exact_mod_cast le_top)).contDiffAt, smul_add]
  map_smul' c f := by
    funext n; ext x : 1
    simp only [schwartzJetFun_apply, Pi.smul_apply, BoundedContinuousFunction.coe_smul, RingHom.id_apply]
    have e : (⇑(c • f) : V → ℂ) = c • ⇑f := rfl
    rw [e, iteratedFDeriv_const_smul_apply ((f.smooth ⊤).of_le (by exact_mod_cast le_top)).contDiffAt, smul_comm]
end
end GlobalTheory


