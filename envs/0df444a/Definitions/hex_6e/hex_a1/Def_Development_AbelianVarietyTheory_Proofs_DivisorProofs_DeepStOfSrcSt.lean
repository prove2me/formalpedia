-- Prove2me | Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepStOfSrcSt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepStOfSrcSt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:49:49.755002+00:00
-- url     : https://prove2.me/theorems/6ea1e355-daf6-5a98-b8d4-e0f376913dae
-- title:
--   Deep St Of Src St
-- statement:
--   Definitions and structural lemmas for Deep St Of Src St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeepStOfSrcSt.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanGeTransferDictionaryStatement
import Definitions.hex_ed.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumFieldContainmentStatement
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToroidalSystemOfSiegelStatement
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffCurveOver
import Definitions.hex_b6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnStabilizerTrivial
import Theorems.hex_b1.hex_7a.Thm_Formalism_MainNotions_GL3Theta_IsModel_toU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
namespace GlobalTheory.CovHt.DeepOfSrc
open GlobalTheory.ShFam
def SrcAt (C : ℝ) : Prop := ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ),
  N - j < j → j < N → 2 < D.R.f * (N - 1) → κ.primes.card ≤ 15 →
    MeanAll (Xo := s.Xo) (c := κ.c) (r := N) (fun σ => GlobalTheory.ThetaDictCompare.toU (s.U σ)) (xiR D) (ell D) C
end GlobalTheory.CovHt.DeepOfSrc


