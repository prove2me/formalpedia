-- Prove2me | solution 2 for GlobalTheory.T.kFinite_smoothVec_of_irreducible_unitaryRep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:18:20.361632+00:00
-- url     : https://prove2.me/submissions/e1b7495e-0955-41d0-b7f5-514e8a000d61

import Mathlib
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteSmoothVecOfIrreducibleUnitaryRep
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_26.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteSmoothVecOfIrreducibleUnitaryRepStatement
import Theorems.hex_73.hex_65.Thm_Formalism_FourierDecayAlt_P_A6x8_Adic_root
import Theorems.hex_59.hex_fc.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_root
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_98.Thm_GlobalTheory_HdSmooth_kFinite_smoothVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HolDS
open Formalism.REAL (GlRel IsUnitary IsWeight KHighest root Jm inG)
open Formalism.QuantumDeterminants (lowK IsHCParam)
open Formalism.MainNotions.S (IsURepOn IsIrredOn UJset IsKFin IsKTypeOf IsKStableOn IsDS lowKSub vNormSq)
open CompanionTheory.D.DSIC (KRel KUnit KStab IsSmMod)
open CompanionTheory.D.LK (IsKMod IsMin)
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UJset ε) σ → IsIrredOn (UJset ε) σ → ∀ v, IsKFin ε σ v → Formalism.L2.Theta.SmoothVec {X | inG ε X} σ v := by
  first
  | exact GlobalTheory.HdSmooth.kFinite_smoothVec
  | (intros; exact GlobalTheory.HdSmooth.kFinite_smoothVec)
  | (apply GlobalTheory.HdSmooth.kFinite_smoothVec <;> first | assumption | infer_instance)
