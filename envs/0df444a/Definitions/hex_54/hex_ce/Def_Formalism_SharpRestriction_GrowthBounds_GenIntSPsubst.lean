-- Prove2me | Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
-- name    : Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:34:04.33654+00:00
-- url     : https://prove2.me/theorems/54ce4b86-de83-466d-a493-8f21d7c1f5d0
-- title:
--   Gen Int SPsubst
-- statement:
--   Definitions and structural lemmas for Gen Int SPsubst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace SelfConjCharts
variable {C : Type} [Field C]
section GenPieces
variable {V : VF C}
def GenLow (V : VF C) (N : ℕ) (A : MvPowerSeries (Fin 2) C) : Prop :=
  ∀ μ : Fin 2 →₀ ℕ, μ 0 ≤ N → V.MM (MvPowerSeries.coeff μ A)
end GenPieces
section GenChart
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
def genS (κ : Type) : MvPowerSeries (κ ⊕ Unit) C := MvPowerSeries.X (Sum.inr ())
def genL (κ : Type) (f : PowerSeries C) : MvPowerSeries (κ ⊕ Unit) C := PowerSeries.subst (genS (C := C) κ) f
def genPhi (N : ℕ) (δ : κ → PowerSeries C) : κ ⊕ Unit → MvPowerSeries (Fin 2) C :=
  Sum.elim (fun i => inV 0 (pw N δ i)) fun _ => MvPowerSeries.X 1
end GenChart
end SelfConjCharts
end Formalism.L2.FormalSeriesBounds


