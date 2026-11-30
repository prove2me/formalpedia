-- Prove2me | Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:20:18.790682+00:00
-- url     : https://prove2.me/theorems/b1f5f172-fa27-50bc-8c32-9bf66affec92
-- title:
--   Theorem Count Statement Of Geometry
-- statement:
--   Definitions and structural lemmas for Theorem Count Statement Of Geometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/TheoremCountStatementOfGeometry.lean

import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
def cn_eps (X : CData) (cε : ℝ) : ℝ := Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f
def GeoS (X : CData) (cε Cv Cd Cq : ℝ) : Prop :=
  ∃ (S : CSize X) (volK : ℝ), S.Strata ∧ S.Density ∧ S.KappaVol Cv ∧
    S.NearLayers (cn_eps X cε) (3 * Real.sqrt ((X.I.n : ℝ) * cn_eps X cε)) ∧ S.SepStep ∧
    (1 ≤ X.qq → S.DeepStepsQ volK Cd Cq)
def GeoC (X : CData) (Cres cε Cv Cd Cq : ℝ) : Prop := cn_ResBound X Cres ∧ GeoS X cε Cv Cd Cq
def StepsG (n₀ : ℕ) (A C cb cε Cv Cd Cq : ℝ) : Prop :=
  ∀ X : CData, X.HypC n₀ A C cb → X.OpExists ∧ X.KernelDiag ∧ X.FinVol ∧ X.LowProj ∧ GeoS X cε Cv Cd Cq
def StepsG'' (n₀ : ℕ) (A C cb cε Cv Cd Cq : ℝ) : Prop :=
  ∀ X : CData, X.HypC n₀ A C cb → X.RegRep ∧ X.KernelDiag ∧ X.FinVol ∧ GeoS X cε Cv Cd Cq
def UniformGeometricFacts : Prop :=
  ∃ cε Cv Cd Cq : ℝ, 0 < cε ∧ cε ≤ 1 / 90000 ∧ 1 ≤ Cv ∧ 1 ≤ Cd ∧ 0 ≤ Cq ∧ 16 * Cq ≤ Cd ∧ ∀ cb Cres A Cb : ℝ, 0 < cb → 1 ≤ A →
    ∃ (n₀ : ℕ) (C₀ : ℝ), ∀ n₀' ≥ n₀, ∀ C ≥ C₀, ∀ D : Formalism.BasicNotions.D7,
      (ArchimedeanSignatureMatching D ∧ adm5 D ∧ adm6 D ∧ adm7 D Cres ∧ adm8 D) → DiscreteSeriesDecayBound D → Conclusion2 D n₀' A Cb →
        StepsG n₀' A C cb cε Cv Cd Cq
end Formalism.MainNotions.LeviCoordinates
end


