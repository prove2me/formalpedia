-- Prove2me | solution 1 for GlobalTheory.Ex.PhiOp.phi_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T15:30:49.541922+00:00
-- url     : https://prove2.me/submissions/b41e9d70-97c1-4b8e-b274-dbd93e90eb8a

import Mathlib
import Definitions.hex_93.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_SepticCharacterInjective
import Definitions.hex_5f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FeOfPhiTriv
import Theorems.hex_62.hex_ad.Thm_GlobalTheory_Ex_PhiOp_factor_comp
import Theorems.hex_5f.hex_54.Thm_GlobalTheory_Ex_NumD_QT_pow_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open scoped BigOperators
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.PhiOp
variable {O : Type} [CommRing O] (N : NumD O)
namespace GlobalTheory.Ex.PhiOp
theorem _root_.solution {k : ℕ} (p p' : N.QT k) (w w' : Oˣ) (s : N.X → N.A → O) :
    N.phi p w (N.phi p' w' s) = N.phi (p * p') (w * w' * N.tk p p') s := by
  funext α x
  obtain ⟨β, rfl⟩ : ∃ β, α = β + p'.1.1.toAdd + p.1.1.toAdd :=
    ⟨α - p.1.1.toAdd - p'.1.1.toAdd, by abel⟩
  have y : (p * p').1.1.toAdd = p.1.1.toAdd + p'.1.1.toAdd := rfl
  have g : (p * p').1.2 = p.1.2 * p'.1.2 := rfl
  have e : β + p'.1.1.toAdd + p.1.1.toAdd - (p.1.1.toAdd + p'.1.1.toAdd) = β := by abel
  simp only [NumD.phi, y, g, e, add_sub_cancel_right, NumD.Gt.mul_b]
  rw [← mul_assoc, ← Units.val_mul, mul_assoc x]
  congr 2
  have m := p.1.2.mult β p'.1.1.toAdd
  have f := factor_comp N.cub k (N.c β) p.1.2.b p'.1.2.b x
  rw [← N.QT_pow_b p'] at m
  rw [NumD.Gt.mul_s, NumD.tk, N.c_add, ← N.QT_pow_b p', NumB.uV, NumB.uV, NumB.uV]
  have m' := congrArg Additive.ofMul m
  have f' := congrArg Additive.ofMul f
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div] at m' f' ⊢
  linear_combination (norm := abel) m' + f'
end GlobalTheory.Ex.PhiOp
