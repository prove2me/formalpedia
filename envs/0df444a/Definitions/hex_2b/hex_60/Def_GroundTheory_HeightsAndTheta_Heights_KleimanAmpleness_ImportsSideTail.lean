-- Prove2me | Definitions.hex_2b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideTail
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideTail
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:40:53.677508+00:00
-- url     : https://prove2.me/theorems/2b605a2d-342c-55f3-825e-c102b1bd8ca9
-- title:
--   Imports Side Tail
-- statement:
--   Definitions and structural lemmas for Imports Side Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsSideTail.lean

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_61.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefGenericDVRSt
import Theorems.hex_aa.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_hyps_1535cfabfd3d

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
def SegreFibresNef.Statement : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω]
    [Algebra (FractionRing O) Ω] [IsScalarTower O (FractionRing O) Ω] (K : Type) [Fintype K]
    [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω),
    (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → ∀ β : K → ℤ,
      (IndefiniteRowSideFullHecke.Kleiman2.IsNefIdeal (IsLocalRing.ResidueField O)
          (NumbersDVR.specialIdeal (mIdealOver O (segreJoin y))) (IndefiniteRowSideFullHecke.Kleiman2.pullDeg β) ↔
        IndefiniteRowSideFullHecke.Kleiman2.IsNefIdeal (IsLocalRing.ResidueField O)
          (NumbersDVR.specialIdeal (mIdealOver O y)) β) ∧
      (IndefiniteRowSideFullHecke.Kleiman2.IsNefIdeal (FractionRing O) (NumbersDVR.genFib (mIdealOver O (segreJoin y)))
          (IndefiniteRowSideFullHecke.Kleiman2.pullDeg β) ↔
        IndefiniteRowSideFullHecke.Kleiman2.IsNefIdeal (FractionRing O) (NumbersDVR.genFib (mIdealOver O y)) β)
theorem SegreFibresNef.hyps :
    ∀ k, ∃ i, IndefiniteRowSideFullHecke.Kleiman2.oneBlock (Kleiman.lineX exF) ⟨k, i⟩ ≠ 0 :=
  fun _ => ⟨0, Kleiman.lineX_ne_zero exF 0⟩
example (h : SegreFibresNef.Statement) :=
  h exO exΩ Unit (fun _ => Fin (1 + 1)) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (Kleiman.lineX exF)) SegreFibresNef.hyps 1
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


