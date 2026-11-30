-- Prove2me | Definitions.hex_86.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DominationDegreeFormOfReading
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DominationDegreeFormOfReading
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T00:05:06.705722+00:00
-- url     : https://prove2.me/theorems/86700a32-221b-5942-b8f8-65764f893a10
-- title:
--   Domination Degree Form Of Reading
-- statement:
--   Definitions and structural lemmas for Domination Degree Form Of Reading, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/DominationDegreeFormOfReading.lean

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_c4.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PDomination
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_00.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailMore
import Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_6b.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
import Definitions.hex_b5.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreRest
import Definitions.hex_52.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreBis
import Definitions.hex_f0.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OnePt
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
section Lemmas
variable {Ω : Type} [Field Ω]
variable {S : Type} [CommRing S] [Algebra S Ω] {N N' : ℕ}
end Lemmas
def Domination.GenericIdentity.Statement : Prop :=
  ∀ (S : Type) [CommRing S] [IsNoetherianRing S] [IsDomain S] (F : Type) [Field F] [Algebra S F] (Ω : Type)
    [Field Ω] [Algebra S Ω] [Algebra F Ω] [IsScalarTower S F Ω] [IsFractionRing S F]
    (N N' : ℕ) (x : Fin (N + 1) → Ω) (x' : Fin (N' + 1) → Ω), x' ≠ 0 → Kleiman.IsDomination S x x' →
    IndefiniteRowSideFullHecke.Kleiman2.SameModel F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) →
    ∃ m : S, algebraMap S Ω m ≠ 0 ∧
      (∀ (i : Fin (N + 1)) (hi : x i ≠ 0), ∀ b ∈ Kleiman.domRing S x x' i,
        algebraMap S Ω m * b ∈ Kleiman.chartRing S x (Kleiman.singleChart hi)) ∧
      ∀ (L : Kleiman.LineBundle S x) (n : ℕ), ∀ z ∈ Kleiman.pullSecs x' (L.pow n),
        algebraMap S Ω m * z ∈ (L.pow n).secs
def Domination.Reading.Statement : Prop :=
  Domination.GenericIdentity.Statement ∧ Kleiman.Domination.Normal.Statement.{0, 0} ∧
    Kleiman.Domination.Conductor.Statement.{0, 0}
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


