-- Prove2me | solution 1 for Formalism.MainNotions.N.jumps_of_multV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:39:41.866135+00:00
-- url     : https://prove2.me/submissions/8e4731bc-953f-42fe-8ec5-7055230f0d9e

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Theorems.hex_99.hex_50.Thm_Formalism_MainNotions_N_isJumpV_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [CommRing O] [Algebra O LL]
variable {PD}
variable {ι : Type} {k : ℕ} (Ms : ι → G →* Matrix (Fin k) (Fin k) LL)
  (hc : ∀ x v, Continuous fun g => (Ms x g).mulVec v)
include hc
namespace Formalism.MainNotions.N
theorem _root_.solution (hF : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAt PD LL O) (x y : ι) (hx : IsCrys PD (matRep (Ms x)))
    (hy : IsCrys PD (matRep (Ms y))) (τ : K →ₐ[Qp] LL)
    (h : ∀ a, multV PD (matRep (Ms x)) τ a = multV PD (matRep (Ms y)) τ a) :
    JumpsInV PD (matRep (Ms x)) τ {a | IsJumpV PD (matRep (Ms y)) τ a} := by
  obtain ⟨-, -, -, hF4⟩ := hF
  have dx : IsDR PD (matRep (Ms x)) := hF4 (GRep.mat (Qp := Qp) (O := O) Ms hc x) hx
  have dy : IsDR PD (matRep (Ms y)) := hF4 (GRep.mat (Qp := Qp) (O := O) Ms hc y) hy
  unfold JumpsInV
  intro a ha
  have hp := (isJumpV_iff PD _ dx τ a).1 ha
  rw [h a] at hp
  exact (isJumpV_iff PD _ dy τ a).2 hp
end Formalism.MainNotions.N
