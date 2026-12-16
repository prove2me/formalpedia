-- Prove2me | Definitions.hex_e1.hex_0a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoA
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:46:51.763377+00:00
-- url     : https://prove2.me/theorems/e10a1dfe-42cc-5482-a29a-259665a1b568
-- title:
--   Vu Onto A
-- statement:
--   Definitions and structural lemmas for Vu Onto A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuOntoA.lean

import Definitions.hex_41.hex_a2.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_FrequentlyNeZero
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSecReadingDecreasingIntegerExponents
import Definitions.hex_56.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEvenSecEvRNeZero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt DifferentiableLines
noncomputable section
namespace PositivityTheory.UnitarySelfGeneration.VuOnto
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
open Limits GlobalTheory.CxPts Filter Topology
def Tw (V : Unf Xo c σ r) (e : Ix D → ℤ) (k : V.Comp) (la : ReciprocityTheory.ChartRestriction.G.FD.Wt (V.X k).Ψ r) : Prop :=
  ∀ y : FrPt Xo c (CAt σ), ∃ (a a₀ : (E →+* ℂ) × ℕ → ℕ) (n n₀ : ℕ) (g : Rul Xo c), Dom a n ∧ NV Xo c σ a n ∧ Dom a₀ n₀ ∧
    g ∈ sec Xo c a₀ n₀ ∧ (fun i => (ex D a n i : ℤ)) = e + (fun i => (ex D a₀ n₀ i : ℤ)) ∧
    laU V a n k = la + laU V a₀ n₀ k ∧ evR Xo c g y ≠ 0
end PositivityTheory.UnitarySelfGeneration.VuOnto


