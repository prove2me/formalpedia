-- Prove2me | solution 1 for GlobalTheory.LKDef.Regroup.toCls_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:24:48.401149+00:00
-- url     : https://prove2.me/submissions/772137e2-4c4d-4e14-bd4c-8ce722bc2344

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
import Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_1a.Thm_GlobalTheory_LKDef_DPair_rel_pol_c_term


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.Regroup
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
variable (G)
variable {G}
namespace GlobalTheory.LKDef.Regroup
theorem _root_.solution : Function.Injective (toCls G) := by
  rintro ⟨⟨q, c⟩, h⟩ ⟨⟨q', c'⟩, h'⟩ e
  obtain ⟨y, s, hs, hβ, hγ⟩ := (DPair.mk_eq_iff _ _).1 e
  have hq : q = q' := by
    rw [← Quot.out_eq q, ← Quot.out_eq q']
    exact Quot.sound ⟨y, s, hs, hβ⟩
  subst hq
  have hc : (Quotient.out c).1.2 = (Quotient.out c').1.2 :=
    (DPair.rel_pol_c_term p G _ _ ⟨y, s, hs, hβ, hγ⟩).2.1
  change ((Quot.out q).β : G.C) = algebraMap ℚ G.C s * ((y : G.C) * (Quot.out q).β * sh G y) at hβ
  have hz : (y : G.C) * (Quot.out q).β * sh G y =
      algebraMap ℚ G.C ((Units.mk0 s⁻¹ (inv_ne_zero hs.ne') : ℚˣ) : ℚ) * (Quot.out q).β := by
    rw [Units.val_mk0]
    calc (y : G.C) * (Quot.out q).β * sh G y
        = algebraMap ℚ G.C s⁻¹ * (algebraMap ℚ G.C s * ((y : G.C) * (Quot.out q).β * sh G y)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs.ne', map_one, one_mul]
      _ = _ := by rw [← hβ]
  let z : GlobalTheory.LKCx.grp G (Quot.out q).β := ⟨(y, Units.mk0 s⁻¹ (inv_ne_zero hs.ne')), hz, by
    show (0 : ℚ) < ((Units.mk0 s⁻¹ (inv_ne_zero hs.ne') : ℚˣ) : ℚ)
    rw [Units.val_mk0]; exact inv_pos.mpr hs⟩
  have hzc : z * Quotient.out c * z⁻¹ = Quotient.out c' := by
    apply Subtype.ext
    apply Prod.ext
    · exact hγ.symm
    · show Units.mk0 s⁻¹ (inv_ne_zero hs.ne') * (Quotient.out c).1.2 * (Units.mk0 s⁻¹ (inv_ne_zero hs.ne'))⁻¹ =
        (Quotient.out c').1.2
      rw [mul_comm, inv_mul_cancel_left, hc]
  have hcc : c = c' := by
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    exact Quotient.sound (isConj_iff.2 ⟨z, hzc⟩)
  subst hcc
  rfl
end GlobalTheory.LKDef.Regroup
