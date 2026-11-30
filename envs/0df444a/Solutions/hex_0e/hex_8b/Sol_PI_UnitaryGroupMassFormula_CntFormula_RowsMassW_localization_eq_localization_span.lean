-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.localization_eq_localization_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:26:28.548414+00:00
-- url     : https://prove2.me/submissions/4363b9c6-cd48-4cab-901a-838a0ab2c674

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_9b.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemInvCoe
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
import Theorems.hex_8a.hex_90.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_mem_localization_iff__f42aa59f06ba
import Theorems.hex_67.hex_76.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_localization_le_of_le_localization__530070033c4c
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (P : Ideal (𝓞 D.host.E)) [P.IsPrime] (c : Fin D.R.rS → D.host.E)
    (h1 : ∀ a, ∀ x ∈ aaI D a, ∃ s : 𝓞 D.host.E, s ∉ P ∧ ∃ o : 𝓞 D.host.E, (s : D.host.E) * x = c a * o)
    (h2 : ∀ a, ∃ s : 𝓞 D.host.E, s ∉ P ∧ (s : D.host.E) * c a ∈ aaI D a) :
    Formalism.HermitianLatticesTheory.localization₂ P (XS D F0) =
      Formalism.HermitianLatticesTheory.localization₂ P (Submodule.span (𝓞 D.host.E) (Set.range fun a => c a • F0.e a)) := by
  have hgen_le : XS D F0 ≤ Formalism.HermitianLatticesTheory.localization₂ P (Submodule.span (𝓞 D.host.E) (Set.range fun a => c a • F0.e a)) := by
    unfold XS
    rw [Submodule.span_le]
    rintro y ⟨a, x, hx, rfl⟩
    obtain ⟨s, hs, o, ho⟩ := h1 a x hx
    refine (mem_localization_iff' P _ _).mpr ⟨s, hs, ?_⟩
    have e1 : s • (x • F0.e a) = o • (c a • F0.e a) := by
      rw [← smul_assoc, ← smul_assoc]
      congr 1
      rw [Algebra.smul_def, Algebra.smul_def, mul_comm (algebraMap _ _ o)]
      exact ho
    rw [e1]
    exact Submodule.smul_mem _ o (Submodule.subset_span ⟨a, rfl⟩)
  have hgen_ge : Submodule.span (𝓞 D.host.E) (Set.range fun a => c a • F0.e a) ≤ Formalism.HermitianLatticesTheory.localization₂ P (XS D F0) := by
    rw [Submodule.span_le]
    rintro y ⟨a, rfl⟩
    obtain ⟨s, hs, hsc⟩ := h2 a
    refine (mem_localization_iff' P _ _).mpr ⟨s, hs, ?_⟩
    rw [← smul_assoc]
    unfold XS
    apply Submodule.subset_span
    exact ⟨a, s • c a, by rw [Algebra.smul_def]; exact hsc, rfl⟩
  exact le_antisymm (localization_le_of_le_localization' P hgen_le) (localization_le_of_le_localization' P hgen_ge)
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
