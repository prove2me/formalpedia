-- Prove2me | Definitions.hex_99.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_RlHecke
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_RlHecke
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:45:23.453338+00:00
-- url     : https://prove2.me/theorems/99dff519-485b-5790-afcb-012477a392b1
-- title:
--   Rl Hecke
-- statement:
--   Definitions and structural lemmas for Rl Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/RlHecke.lean

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_de.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntegralEqSum
import Definitions.hex_dd.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsThetaInvolution
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.Desc
open PositivityTheory.Rg.BcB (thetaA thetaR)
open scoped InnerProductSpace ComplexConjugate
namespace UpperTheory.V.Z.GSp4Splitting
section Grp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
def dc (K : Subgroup G) (a : G) : Set G := {g | ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * a * k₂}
end Grp
section Conc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def tr (π : CuspSub E n) (g : GL (Fin n) (Af E)) (φ : π.V) : π.V :=
  ⟨finRep E n g φ.1, π.stable (.fin g) φ.1 φ.2⟩
end Conc
end UpperTheory.V.Z.GSp4Splitting


