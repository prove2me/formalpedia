-- Prove2me | Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:18:46.421651+00:00
-- url     : https://prove2.me/theorems/9ce0f6a9-5269-4469-b654-c28de8de07f8
-- title:
--   Dbar Eq Zero Of Holomorphic
-- statement:
--   Definitions and structural lemmas for Dbar Eq Zero Of Holomorphic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem wedge_add {m : ℕ} (i : Fin m) (v w : Ext m) : wedge i (v + w) = wedge i v + wedge i w := by
  funext S; simp only [wedge, Pi.add_apply]; split_ifs <;> ring
theorem wedge_smul {m : ℕ} (i : Fin m) (c : ℂ) (w : Ext m) : wedge i (c • w) = c • wedge i w := by
  funext S; simp only [wedge, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
theorem contr_add {m : ℕ} (i : Fin m) (v w : Ext m) : contr i (v + w) = contr i v + contr i w := by
  funext S; simp only [contr, Pi.add_apply]; split_ifs <;> ring
theorem contr_smul {m : ℕ} (i : Fin m) (c : ℂ) (w : Ext m) : contr i (c • w) = c • contr i w := by
  funext S; simp only [contr, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
def wedgeR {m : ℕ} (i : Fin m) : Ext m →L[ℝ] Ext m :=
  LinearMap.toContinuousLinearMap
    { toFun := wedge i, map_add' := wedge_add i,
      map_smul' := fun r w => by
        have := wedge_smul i (r : ℂ) w
        simpa [Complex.coe_smul] using this }
def contrR {m : ℕ} (i : Fin m) : Ext m →L[ℝ] Ext m :=
  LinearMap.toContinuousLinearMap
    { toFun := contr i, map_add' := contr_add i,
      map_smul' := fun r w => by
        have := contr_smul i (r : ℂ) w
        simpa [Complex.coe_smul] using this }
section Deriv
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]
end Deriv
def ev {g : ℕ} (a : Fin g) : Fin g → ℂ := Pi.single a 1
def dbarF {g : ℕ} (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (z : Fin g → ℂ) : Ext (0 + 0 + g) :=
  ∑ a, wedge (dzb 0 a) (d01 f z (ev a))
def dbarAdjF {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (ψ : (Fin g → ℂ) → ℂ)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (z : Fin g → ℂ) : Ext (0 + 0 + g) :=
  -∑ a, ∑ c, G a c • contr (dzb 0 c) (d10 f z (ev a) + d10 ψ z (ev a) • f z)
def fibreOp {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (ψ : (Fin g → ℂ) → ℂ)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (z : Fin g → ℂ) : Ext (0 + 0 + g) :=
  dbarF f z + dbarAdjF G ψ f z
end GlobalTheory.TorsionForm.FlatAcyc


