-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.DSplit.norm_le_one_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:31:37.809675+00:00
-- url     : https://prove2.me/submissions/b30e5a3a-d808-4201-ba0d-11d2f2e775dd

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_c4.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsIntegralPosDefPerturbationStatement
import Definitions.hex_cf.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormStableStatement
import Definitions.hex_84.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NegDefBlockOfPosDefStatement
import Definitions.hex_52.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsOrthogonalLocalBasisStatement
import Definitions.hex_d0.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDeterminantBoundStatement
import Definitions.hex_50.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramSignatureOrthogonalSplitStatement
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_de.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PeriodGramHermitianSignatureStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_8e.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PurePeriodLocalBasisExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.DSplit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Fl.DSplit
theorem _root_.solution {C : Type} [NormedField C] [IsUltrametricDist C] {x : C}
    (hx : @IsIntegral ℤ C _ _ (Ring.toIntAlgebra C) x) : ‖x‖ ≤ 1 := by
  have h : x ∈ (NormedField.valuation (K := C)).integer :=
    (Valuation.integer.integers (NormedField.valuation (K := C))).mem_of_integral hx.tower_top
  rw [Valuation.mem_integer_iff, NormedField.valuation_apply] at h
  exact_mod_cast h
end GlobalTheory.CompanionTheory.Ar.Fl.DSplit
