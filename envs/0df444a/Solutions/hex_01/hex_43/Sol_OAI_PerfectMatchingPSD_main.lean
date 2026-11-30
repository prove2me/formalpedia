-- Prove2me | solution 1 for OAI.PerfectMatchingPSD.main
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T07:28:15.184488+00:00
-- url     : https://prove2.me/submissions/e66b4f47-c9e0-4f44-ae90-681d91069bf2

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/MatchingPSD/Main.lean:L53-L61
-- (upload_full_project.md Phase 4): solution for the platform mission target OAI.PerfectMatchingPSD.main.
-- The source declaration is kept inside its namespace next to the proof-only helpers it needs;
-- `theorem solution` restates the platform stub (Theorems.Thm_OAI_PerfectMatchingPSD_main) verbatim and is proved by it.
import Mathlib
import Definitions.hex_48.hex_0c.Def_MatchingPSD
import Definitions.hex_52.hex_79.Def_OAI_Combinatorics_MatchingPSD_EdgeProducts
import Definitions.hex_f7.hex_d2.Def_OAI_Combinatorics_MatchingPSD_Pairings
import Definitions.hex_b7.hex_44.Def_OAI_Combinatorics_MatchingPSD_RepresentationDimension
import Definitions.hex_71.hex_99.Def_OAI_Combinatorics_MatchingPSD_ColoringCounts
import Definitions.hex_e0.hex_2f.Def_OAI_Combinatorics_MatchingPSD_TransitionMatrices
import Definitions.hex_75.hex_3e.Def_OAI_Combinatorics_MatchingPSD_TensorBounds
import Definitions.hex_32.hex_98.Def_OAI_Combinatorics_MatchingPSD_TypeProbabilities
import Definitions.hex_49.hex_0f.Def_OAI_Combinatorics_MatchingPSD_TableMoments
import Definitions.hex_b8.hex_9e.Def_OAI_Combinatorics_MatchingPSD_IncidenceKernels
import Definitions.hex_d5.hex_45.Def_OAI_Combinatorics_MatchingPSD_MatchingIncidence
import Definitions.hex_e0.hex_1a.Def_OAI_Combinatorics_MatchingPSD_SpectralContraction
import Definitions.hex_b5.hex_31.Def_OAI_Combinatorics_MatchingPSD_EquivariantCompression
import Definitions.hex_c8.hex_c2.Def_OAI_Combinatorics_MatchingPSD_PolynomialSpaces
import Definitions.hex_a2.hex_cb.Def_OAI_Combinatorics_MatchingPSD_FiberAverages
import Definitions.hex_29.hex_cb.Def_OAI_Combinatorics_MatchingPSD_ScalarSmoothing
import Definitions.hex_8c.hex_c8.Def_OAI_Combinatorics_MatchingPSD_EdgeMonomials
import Definitions.hex_7f.hex_9c.Def_OAI_Combinatorics_MatchingPSD_PartialColorings
import Definitions.hex_a5.hex_b0.Def_OAI_Combinatorics_MatchingPSD_TableCoordinates
import Definitions.hex_cd.hex_61.Def_OAI_Combinatorics_MatchingPSD_TablePolynomials
import Definitions.hex_98.hex_ea.Def_OAI_Combinatorics_MatchingPSD_PermutationSmoothing
import Definitions.hex_db.hex_17.Def_OAI_Combinatorics_MatchingPSD_MatchingFibers
import Definitions.hex_8d.hex_68.Def_OAI_Combinatorics_MatchingPSD_GlobalGeometry
import Definitions.hex_53.hex_ed.Def_OAI_Combinatorics_MatchingPSD_AdmissibleTables
import Definitions.hex_22.hex_6b.Def_OAI_Combinatorics_MatchingPSD_CutGeometry
import Definitions.hex_50.hex_4a.Def_OAI_Combinatorics_MatchingPSD_CellAverages
import Definitions.hex_92.hex_ca.Def_OAI_Combinatorics_MatchingPSD_SequentialTests
import Definitions.hex_4c.hex_13.Def_OAI_Combinatorics_MatchingPSD_MatrixAverages
import Definitions.hex_77.hex_a8.Def_OAI_Combinatorics_MatchingPSD_PolynomialInterpolation
import Definitions.hex_38.hex_b4.Def_OAI_Combinatorics_MatchingPSD_MatrixInterpolation
import Definitions.hex_ee.hex_cf.Def_OAI_Combinatorics_MatchingPSD_GoodCells
import Definitions.hex_91.hex_93.Def_OAI_Combinatorics_MatchingPSD_CellDecoder
import Definitions.hex_6f.hex_35.Def_OAI_Combinatorics_MatchingPSD_MatchingConversion
import Definitions.hex_73.hex_50.Def_OAI_Combinatorics_MatchingPSD_Padding
import Definitions.hex_16.hex_3b.Def_OAI_Combinatorics_MatchingPSD_Parameters
import Theorems.hex_ff.hex_01.Thm_OAI_PerfectMatchingPSD_main_nat

-- ---- from OAI.Combinatorics.MatchingPSD.Main ----
namespace OAI

namespace PerfectMatchingPSD
open MatchingSmoothing MatchingInterpolation Matrix Filter Asymptotics
open scoped BigOperators MatrixOrder

theorem main : MainClaim := by
  intro C _hC
  obtain ⟨n₀,hn₀,hmain⟩ := main_nat ⌈C⌉₊
  refine ⟨n₀,hn₀,?_⟩
  intro n hn heven
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow := Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil C)
  rw [Real.rpow_natCast] at hpow
  exact hpow.trans_lt (hmain n hn heven)

end PerfectMatchingPSD

end OAI

-- ---- mission target ----
open OAI OAI.PerfectMatchingPSD
open MatchingSmoothing MatchingInterpolation Matrix Filter Asymptotics
open scoped BigOperators MatrixOrder

namespace OAI
namespace PerfectMatchingPSD
theorem _root_.solution : MainClaim := by
  first
    | exact OAI.PerfectMatchingPSD.main
    | (apply OAI.PerfectMatchingPSD.main <;> assumption)
    | (intros; apply OAI.PerfectMatchingPSD.main <;> assumption)
end PerfectMatchingPSD
end OAI
