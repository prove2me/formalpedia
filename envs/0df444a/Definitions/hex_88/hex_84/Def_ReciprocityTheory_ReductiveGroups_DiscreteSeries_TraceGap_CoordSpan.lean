-- Prove2me | Definitions.hex_88.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CoordSpan
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CoordSpan
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:40:10.589628+00:00
-- url     : https://prove2.me/theorems/8884f776-e1fc-5aa1-a49b-66cbf61b51bf
-- title:
--   Coord Span
-- statement:
--   Definitions and structural lemmas for Coord Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/CoordSpan.lean

import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Definitions.hex_39.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
def gaW (ε : Fin n → Bool) (lam : Fin n → ℝ) : Fin n → ℝ := lam - rhoC ε + rhoHol ε
section General
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
def kFinSub (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) : Submodule ℂ M :=
  ⨆ (S : Submodule ℂ M) (_ : FiniteDimensional ℂ S ∧ IsKStableSub ε E S), S
end General
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
def coordSpan (Z : Submodule ℂ (TensorProduct ℂ M (Fock n))) : Submodule ℂ M :=
  Submodule.span ℂ {v | ∃ (s : Finset (Fin (n * n))) (y : TensorProduct ℂ M (Fock n)), y ∈ Z ∧ v = tco s y}
def lineSub (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (lam : Fin n → ℝ) (W : Submodule ℂ M) :
    Submodule ℂ (TensorProduct ℂ M (Fock n)) :=
  khwSub ε (diagE ε (eT E) cpT cmT) (gaW ε lam) ⊓ tensFock W ⊓ physicalSubspace ε
def kerZ (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (z : TensorProduct ℂ M (Fock n)) :
    Submodule ℂ (TensorProduct ℂ M (Fock n)) :=
  kLowSpan ε (diagE ε (eT E) cpT cmT) z
def datK (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (lam : Fin n → ℝ) : Submodule ℂ M :=
  khwSub ε E (lowK ε lam) ⊓ LinearMap.ker (casimir E - ((casVal lam : ℝ) : ℂ) • (1 : Module.End ℂ M)) ⊓ kFinSub ε E
end ReciprocityTheory.ChartRestriction.DS.TRGap


