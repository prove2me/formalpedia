-- Prove2me | Definitions.hex_27.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SumMulCoPtSbEqSumInv
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_SumMulCoPtSbEqSumInv
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:45:13.571129+00:00
-- url     : https://prove2.me/theorems/27972427-12ee-5f3f-be37-80d046a69d91
-- title:
--   Sum Mul Co Pt Sb Eq Sum Inv
-- statement:
--   Definitions and structural lemmas for Sum Mul Co Pt Sb Eq Sum Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SumMulCoPtSbEqSumInv.lean

import Mathlib
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LambdaValuationPowers
variable {K : Type*} [Field K] [CharZero K]
def coPtSb (N p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) (c d a b : ℤ) (s : ℕ) : K :=
  (c : K) ^ 2 * (d : K) ^ 2 * GlobalTheory.KummerEisensteinGalois.coPtMu N p m k ψ a b s
    - (c : K) ^ ((3 : ℤ) - k) * ψ⁻¹ (c : ZMod (p ^ m)) * (d : K) ^ 2 * GlobalTheory.KummerEisensteinGalois.coPtMu N p m k ψ (c * a) b s
    - (c : K) ^ 2 * (d : K) * ψ⁻¹ (d : ZMod (p ^ m)) * GlobalTheory.KummerEisensteinGalois.coPtMu N p m k ψ a (d * b) s
    + (c : K) ^ ((3 : ℤ) - k) * ψ⁻¹ (c : ZMod (p ^ m)) * (d : K) * ψ⁻¹ (d : ZMod (p ^ m)) *
        GlobalTheory.KummerEisensteinGalois.coPtMu N p m k ψ (c * a) (d * b) s
theorem coPtSb_one (N p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) (c d x : ℤ) (s : ℕ) :
    coPtSb N p m k ψ c d x 1 s = GlobalTheory.KummerEisensteinGalois.coPtS N p m k ψ c d x s := by
  simp [coPtSb, GlobalTheory.KummerEisensteinGalois.coPtS]
def chiAvg (N p m k : ℕ) [NeZero N] (ψ : DirichletCharacter K (p ^ m)) (χ : ℕ → K) (c d x : ℤ) (s : ℕ) : K :=
  ∑ δ : (ZMod N)ˣ, (χ (δ : ZMod N).val)⁻¹ * coPtSb N p m k ψ c d (x * ((δ : ZMod N).val : ℤ)) ((δ : ZMod N).val : ℤ) s
omit [CharZero K] in

theorem ffMu_congr (N p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) {a a' : ℤ} (h : a ≡ a' [ZMOD N]) :
    GlobalTheory.KummerEisensteinGalois.ffMu N p m k ψ a = GlobalTheory.KummerEisensteinGalois.ffMu N p m k ψ a' := by
  funext s
  have h' : ∀ z : ℤ, z ≡ a [ZMOD N] ↔ z ≡ a' [ZMOD N] := fun z => ⟨fun hz => hz.trans h, fun hz => hz.trans h.symm⟩
  simp only [GlobalTheory.KummerEisensteinGalois.ffMu, h']
omit [CharZero K] in

theorem eeMu_congr (N p m : ℕ) (ψ : DirichletCharacter K (p ^ m)) {b b' : ℤ} (h : b ≡ b' [ZMOD N]) :
    GlobalTheory.KummerEisensteinGalois.eeMu N p m ψ b = GlobalTheory.KummerEisensteinGalois.eeMu N p m ψ b' := by
  funext s
  have h' : ∀ z : ℤ, z ≡ b [ZMOD N] ↔ z ≡ b' [ZMOD N] := fun z => ⟨fun hz => hz.trans h, fun hz => hz.trans h.symm⟩
  simp only [GlobalTheory.KummerEisensteinGalois.eeMu, h']
omit [CharZero K] in

theorem coPtMu_congr (N p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) {a a' b b' : ℤ} (ha : a ≡ a' [ZMOD N])
    (hb : b ≡ b' [ZMOD N]) : GlobalTheory.KummerEisensteinGalois.coPtMu N p m k ψ a b = GlobalTheory.KummerEisensteinGalois.coPtMu N p m k ψ a' b' := by
  simp only [GlobalTheory.KummerEisensteinGalois.coPtMu, ffMu_congr N p m k ψ ha, eeMu_congr N p m ψ hb]
omit [CharZero K] in

theorem coPtSb_congr (N p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) (c d : ℤ) {a a' b b' : ℤ} (ha : a ≡ a' [ZMOD N])
    (hb : b ≡ b' [ZMOD N]) : coPtSb N p m k ψ c d a b = coPtSb N p m k ψ c d a' b' := by
  funext s
  simp only [coPtSb, coPtMu_congr N p m k ψ ha hb, coPtMu_congr N p m k ψ (ha.mul_left c) hb,
    coPtMu_congr N p m k ψ ha (hb.mul_left d), coPtMu_congr N p m k ψ (ha.mul_left c) (hb.mul_left d)]
example (p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) (c d x : ℤ) (s : ℕ) :
    chiAvg 1 p m k ψ (fun _ => 1) c d x s = GlobalTheory.KummerEisensteinGalois.coPtS 1 p m k ψ c d x s := by
  rw [chiAvg, Fintype.sum_unique, ← coPtSb_one, inv_one, one_mul,
    coPtSb_congr 1 p m k ψ c d (a' := x) (b' := 1) Int.modEq_one Int.modEq_one]
example (N p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) (a b : ℤ) (s : ℕ) : coPtSb N p m k ψ 1 1 a b s = 0 := by
  simp [coPtSb]
example : GlobalTheory.KummerEisensteinGalois.coPtMu (K := ℚ) 5 3 0 3 1 1 1 2 = 1 := by
  have h1 : ∀ y : ZMod (3 ^ 0), (1 : DirichletCharacter ℚ (3 ^ 0)) y = 1 := fun y =>
    MulChar.one_apply (@isUnit_of_subsingleton _ _ (inferInstanceAs (Subsingleton (ZMod 1))) y)
  simp [GlobalTheory.KummerEisensteinGalois.coPtMu, GlobalTheory.KummerEisensteinGalois.cmul, GlobalTheory.KummerEisensteinGalois.ffMu, GlobalTheory.KummerEisensteinGalois.eeMu, Finset.sum_range_succ, h1, Int.ModEq]
end GlobalTheory.LambdaValuationPowers


