-- Prove2me | Definitions.hex_bc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecomp
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecomp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:28:26.224213+00:00
-- url     : https://prove2.me/theorems/bc1aed52-a797-5483-8898-7fb671bb987e
-- title:
--   Harish Chandra Induction Character Restriction Decomp
-- statement:
--   Definitions and structural lemmas for Harish Chandra Induction Character Restriction Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionCharacterRestrictionDecomp.lean

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a3.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharIffCoord
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharTraceOfMul
import Definitions.hex_eb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsListProdStatement
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepCompHomAndMul
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_e1.hex_0f.Thm_GlobalTheory_GLm_ParBasic_toG_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
namespace GlobalTheory.GLq.HCChar
theorem toG_val {g m : ℕ} [Fact g.Prime] {M : Mt g m} (h : IsUnit M) : ((toG M : Gn g m) : Mt g m) = M := by
  unfold toG; rw [dif_pos h]; rfl
def blocks {g : ℕ} [Fact g.Prime] (a b n : ℕ) (P : Subgroup (Gn g n))
    (hP : ∀ x, x ∈ P ↔ InPar a (x : Mt g n))
    (hunit : ∀ x : Gn g n, InPar a (x : Mt g n) → IsUnit (tl a (x : Mt g n)) ∧ IsUnit (br a b (x : Mt g n)))
    (hmul : ∀ x y : Mt g n, InPar a x → InPar a y →
      tl a (x * y) = tl a x * tl a y ∧ br a b (x * y) = br a b x * br a b y) :
    P →* Gn g a × Gn g b :=
  MonoidHom.mk' (fun p => (toG (tl a ((p : Gn g n) : Mt g n)), toG (br a b ((p : Gn g n) : Mt g n)))) (by
    intro p q
    have hp := (hP p).1 p.2
    have hq := (hP q).1 q.2
    have hpq := (hP (p * q)).1 (p * q).2
    have hm := hmul _ _ hp hq
    have e1 : (((p * q : P) : Gn g n) : Mt g n) = ((p : Gn g n) : Mt g n) * ((q : Gn g n) : Mt g n) := rfl
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · show ((toG (tl a (((p * q : P) : Gn g n) : Mt g n)) : Gn g a) : Mt g a) =
        ((toG (tl a ((p : Gn g n) : Mt g n)) * toG (tl a ((q : Gn g n) : Mt g n)) : Gn g a) : Mt g a)
      have hu : IsUnit (tl a (((p : Gn g n) : Mt g n) * ((q : Gn g n) : Mt g n))) := by
        rw [hm.1]; exact (hunit _ hp).1.mul (hunit _ hq).1
      rw [Units.val_mul, e1, toG_val hu, toG_val (hunit _ hp).1, toG_val (hunit _ hq).1, hm.1]
    · show ((toG (br a b (((p * q : P) : Gn g n) : Mt g n)) : Gn g b) : Mt g b) =
        ((toG (br a b ((p : Gn g n) : Mt g n)) * toG (br a b ((q : Gn g n) : Mt g n)) : Gn g b) : Mt g b)
      have hu : IsUnit (br a b (((p : Gn g n) : Mt g n) * ((q : Gn g n) : Mt g n))) := by
        rw [hm.2]; exact (hunit _ hp).2.mul (hunit _ hq).2
      rw [Units.val_mul, e1, toG_val hu, toG_val (hunit _ hp).2, toG_val (hunit _ hq).2, hm.2])
end GlobalTheory.GLq.HCChar


