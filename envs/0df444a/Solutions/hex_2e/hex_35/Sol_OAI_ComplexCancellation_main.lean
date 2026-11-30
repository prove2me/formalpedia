-- Prove2me | solution 1 for OAI.ComplexCancellation.main
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T21:55:01.969212+00:00
-- url     : https://prove2.me/submissions/d439c0e3-2d68-413a-a056-72d1aa3618b3

-- Generated from openai/math@1581d4c lean/OAI/Algebra/AffineCancellation/Main.lean:L31-L33
-- (upload_full_project.md Phase 4): solution for the platform mission target OAI.ComplexCancellation.main.
-- The source declaration is kept inside its namespace next to the proof-only helpers it needs;
-- `theorem solution` restates the platform stub (Theorems.Thm_OAI_ComplexCancellation_main) verbatim and is proved by it.
import Mathlib
import Definitions.hex_f5.hex_4a.Def_ComplexCancellation
import Definitions.hex_43.hex_17.Def_OAI_Algebra_AffineCancellation_CylinderShift
import Definitions.hex_ec.hex_06.Def_OAI_Algebra_AffineCancellation_CylinderMaps
import Definitions.hex_5d.hex_12.Def_OAI_Algebra_AffineCancellation_Cylinder
import Definitions.hex_85.hex_9c.Def_OAI_Algebra_AffineCancellation_Dimension
import Definitions.hex_c5.hex_65.Def_OAI_Algebra_AffineCancellation_FactorDerivation
import Definitions.hex_74.hex_20.Def_OAI_Algebra_AffineCancellation_Orbit
import Definitions.hex_89.hex_b1.Def_OAI_Algebra_AffineCancellation_Order
import Definitions.hex_1e.hex_f6.Def_OAI_Algebra_AffineCancellation_LaurentDerivation
import Definitions.hex_5d.hex_ab.Def_OAI_Algebra_AffineCancellation_Clearing
import Definitions.hex_d5.hex_a8.Def_OAI_Algebra_AffineCancellation_GradedLND
import Definitions.hex_cc.hex_dd.Def_OAI_Algebra_AffineCancellation_QuotientGrading
import Definitions.hex_d8.hex_18.Def_OAI_Algebra_AffineCancellation_QuotientDerivation
import Definitions.hex_fa.hex_9a.Def_OAI_Algebra_AffineCancellation_Determinant
import Definitions.hex_78.hex_38.Def_OAI_Algebra_AffineCancellation_DeterminantRigidity
import Definitions.hex_f9.hex_bf.Def_OAI_Algebra_AffineCancellation_Quadric
import Definitions.hex_27.hex_75.Def_OAI_Algebra_AffineCancellation_Degeneration
import Definitions.hex_a8.hex_35.Def_OAI_Algebra_AffineCancellation_Rees
import Definitions.hex_d1.hex_70.Def_OAI_Algebra_AffineCancellation_ReesReduction
import Definitions.hex_99.hex_24.Def_OAI_Algebra_AffineCancellation_ReesDerivation
import Definitions.hex_44.hex_05.Def_OAI_Algebra_AffineCancellation_DegenerationGrading
import Definitions.hex_d2.hex_00.Def_OAI_Algebra_AffineCancellation_ReesGrading
import Definitions.hex_a7.hex_64.Def_OAI_Algebra_AffineCancellation_PositiveInvariant
import Definitions.hex_60.hex_4a.Def_OAI_Algebra_AffineCancellation_RelativeClearing
import Definitions.hex_45.hex_80.Def_OAI_Algebra_AffineCancellation_FractionDerivation
import Definitions.hex_d9.hex_f7.Def_OAI_Algebra_AffineCancellation_DifferentialSlice
import Definitions.hex_43.hex_1b.Def_OAI_Algebra_AffineCancellation_RationalSlice
import Definitions.hex_39.hex_1c.Def_OAI_Algebra_AffineCancellation_PolynomialSlice
import Definitions.hex_af.hex_92.Def_OAI_Algebra_AffineCancellation_Modification
import Definitions.hex_52.hex_6b.Def_OAI_Algebra_AffineCancellation_Bundle
import Definitions.hex_b1.hex_bc.Def_OAI_Algebra_AffineCancellation_ModificationGrading
import Definitions.hex_c8.hex_08.Def_OAI_Algebra_AffineCancellation_PolynomialDerivation
import Definitions.hex_42.hex_10.Def_OAI_Algebra_AffineCancellation_Extraction
import Definitions.hex_85.hex_87.Def_OAI_Algebra_AffineCancellation_PositiveObstruction
import Definitions.hex_02.hex_f4.Def_OAI_Algebra_AffineCancellation_TorsorFrame
import Definitions.hex_4c.hex_a8.Def_OAI_Algebra_AffineCancellation_TorsorInverse
import Definitions.hex_4c.hex_7d.Def_OAI_Algebra_AffineCancellation_ReplicaLift
import Definitions.hex_8b.hex_08.Def_OAI_Algebra_AffineCancellation_LaurentEuler
import Definitions.hex_56.hex_5a.Def_OAI_Algebra_AffineCancellation_Intertwining
import Theorems.hex_2f.hex_54.Thm_OAI_ComplexCancellation_nonpolynomiality

-- ---- from OAI.Algebra.AffineCancellation.Dimension ----
namespace OAI

noncomputable section

namespace ComplexCancellation

theorem finiteType : Algebra.FiniteType ℂ A := inferInstance

theorem dimension : ringKrullDim A = 4 := by
  have hd : ringKrullDim A + 1 = 5 := by
    rw [← Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_of_ringEquiv Cylinder.equivalence.toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add]
    simp
  generalize ringKrullDim A = d at *
  induction d using WithBot.recBotCoe with
  | bot => simp at hd
  | coe d =>
    have hd' : d + 1 = 5 := WithBot.coe_inj.mp (by
      simpa only [WithBot.coe_add, WithBot.coe_one, WithBot.coe_ofNat] using hd)
    induction d using ENat.recTopCoe with
    | top => simp at hd'
    | coe n =>
      have hd'' : n + 1 = 5 := by exact_mod_cast hd'
      have hn : n = 4 := by omega
      subst n
      rfl

theorem stabilization : Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) :=
  ⟨Cylinder.equivalence⟩

end ComplexCancellation

end

end OAI

-- ---- from OAI.Algebra.AffineCancellation.Main ----
namespace OAI

noncomputable section

namespace ComplexCancellation
/-- A four-dimensional complex domain with polynomial cylinder, but not itself polynomial. -/
theorem main : MainStatement :=
  ⟨finiteType,domain,dimension,stabilization,nonpolynomiality⟩
end ComplexCancellation

end

end OAI

-- ---- mission target ----
open OAI OAI.ComplexCancellation

theorem solution : MainStatement := by
  first
    | exact OAI.ComplexCancellation.main
    | (apply OAI.ComplexCancellation.main <;> assumption)
    | (intros; apply OAI.ComplexCancellation.main <;> assumption)
