-- Prove2me | solution 2 for GlobalTheory.UnitaryFromModules.uEquiv_of_isFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:27:17.432505+00:00
-- url     : https://prove2.me/submissions/223d2a8a-1b9a-448e-b4ac-483862b20602

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectorsStatement
import Definitions.hex_b5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothIntertwinerExtensionStatement
import Definitions.hex_28.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IrreducibleKStableFiniteSubspaceStatement
import Definitions.hex_25.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNonzeroKFiniteStatement
import Definitions.hex_6b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerNonzeroOnGeneratingSetStatement
import Definitions.hex_af.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoundedIntertwinerSchurStatement
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalence
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_6d.hex_dd.Thm_GlobalTheory_T_bounded_intertwiner_schur
import Theorems.hex_14.hex_46.Thm_GlobalTheory_T_exists_nonzero_k_finite
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_T_intertwiner_nonzero_on_generating_set
import Theorems.hex_14.hex_2f.Thm_GlobalTheory_T_intertwiner_of_k_finite_vectors
import Theorems.hex_8d.hex_d2.Thm_GlobalTheory_T_irreducible_K_stable_finite_subspace
import Theorems.hex_6a.hex_0a.Thm_GlobalTheory_T_smooth_intertwiner_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.UnitaryFromModules
namespace GlobalTheory.UnitaryFromModules
theorem _root_.solution : GlobalTheory.Published.HarishChandraAnalyticity → ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsIrrAdm ε ρ → IsURepOn (UJset ε) ρ → IsIrrAdm ε π → IsURepOn (UJset ε) π → ∀ Z, IsFactor ε ρ Z (kFinVec ε ρ) π → UEquiv ε π ρ := by
  intro hHC n ε H _ _ _ ρ V _ _ _ π hρ hρU hπ hπU Z hF
  obtain ⟨-, hY, -, T, hmap, -, hK, hL⟩ := hF
  haveI : Nontrivial V := hπ.1
  obtain ⟨w, hwK, hw0⟩ := GlobalTheory.T.exists_nonzero_k_finite n ε V π hπU
  have hw : w ∈ (kFinVec ε ρ).map T := hmap ▸ hwK
  obtain ⟨y₀, hy₀, rfl⟩ := hw
  have hTK : ∀ y, IsKFin ε ρ y → IsKFin ε π (T y) := fun y hy =>
    (hmap ▸ Submodule.mem_map_of_mem (f := T) (show y ∈ kFinVec ε ρ from hy) : T y ∈ kFinVec ε π)
  obtain ⟨a₀, ha₀, hrz⟩ := (GlobalTheory.T.intertwiner_of_k_finite_vectors n ε H ρ V π hρ.2.1 hπ.2.1 T hmap
    (fun k hk y hy => hK k hk y hy)).2 (T y₀) hwK
  have hsm := (GlobalTheory.T.irreducible_K_stable_finite_subspace n ε V π hπU hπ.2.2).2
  have hco := GlobalTheory.T.smooth_intertwiner_extension hHC n ε H ρ V π hρ.2.1 hπ.2.1 hY hsm T hTK (fun k hk y hy => hK k hk y hy)
    (fun X hX y hy => hL X hX y hy) a₀ (T y₀) ha₀ hwK hrz
  obtain ⟨B, hB0, hB⟩ := GlobalTheory.T.intertwiner_nonzero_on_generating_set n ε H ρ V π hρU hρ.2.2 hπU T {y | IsKFin ε ρ y} y₀ a₀ hy₀ hw0 hco
  exact GlobalTheory.T.bounded_intertwiner_schur n ε H ρ V π hρU hρ.2.2 hπU hπ.2.2 B hB0 hB
end GlobalTheory.UnitaryFromModules
