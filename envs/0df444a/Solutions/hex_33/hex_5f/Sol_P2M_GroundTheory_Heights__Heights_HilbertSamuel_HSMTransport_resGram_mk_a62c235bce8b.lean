-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_resGram_mk_a62c235bce8b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:19:05.390125+00:00
-- url     : https://prove2.me/submissions/586cfa0f-f25c-41e9-a465-43d0e4eddd46

import Mathlib
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_d7.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] [DecidableEq (Ix κ)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
theorem _root_.solution (x0 : Ix κ → Ω) (m : ConeMetric ℂ (Ix κ)) (P0 J : Ideal (MRing (GlobalTheory κ)))
    (homog : IsMultiHomogIdeal (ι := GlobalTheory κ) J) (nondeg : ¬ J ≤ coordIdeal ℤ x0) (Xt : Type) [TopologicalSpace Xt]
    [CompactSpace Xt] [T2Space Xt] (A : FinHolAtlas D Xt) (U : Xt → Set Xt) (isOpen_U : ∀ x, IsOpen (U x))
    (mem_U : ∀ x, x ∈ U x) (lift : Xt → Xt → Ix κ → ℂ) (holo : ∀ x p, A.HoloOn (U x) (fun y => lift x y p))
    (mem : ∀ x, ∀ y ∈ U x, lift x y ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ x0))
    (compat : ∀ x x', ∀ y ∈ U x ∩ U x', SameOrbit (ι := GlobalTheory κ) (lift x y) (lift x' y))
    (surj : ∀ z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ x0), z ∉ mcPts (ι := GlobalTheory κ) J →
      ∃ x, SameOrbit (ι := GlobalTheory κ) (lift x x) z)
    (inj : ∀ x x', lift x x ∉ mcPts (ι := GlobalTheory κ) J → SameOrbit (ι := GlobalTheory κ) (lift x x) (lift x' x') → x = x')
    (null : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' {x | lift x x ∈ mcPts (ι := GlobalTheory κ) J}) = 0)
    [MeasurableSpace Xt] [BorelSpace Xt] (dV : Measure Xt) (one_le : 1 ≤ D)
    (arith : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x0) (D + 1)) (indep : LinearIndependent ℤ x0)
    (smooth : IsSmoothMetric m) (conjInv : IsConjInvariant m) (normalForm_baseLattice_le_dualSpan_sup_line : P0 ≤ coordIdeal ℤ x0)
    (semipos : IsSemipositiveRel P0 (coordIdeal ℤ x0) (HermLine.ofCone m)) (vol : IsSmoothVolume A dV)
    (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ) :
    resGram (HSMDatum.mk x0 m P0 J (AnRes.mk homog nondeg Xt A U isOpen_U mem_U lift holo mem compat surj inj null)
      dV one_le arith indep smooth conjInv normalForm_baseLattice_le_dualSpan_sup_line semipos vol) n b =
      fun k l => (1 / 2) * ((∫ y, pairVal m n (b k) (b l) (lift y y) ∂dV).re +
        (∫ y, pairVal m n (b k) (b l) (conjPt (lift y y)) ∂dV).re) := rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
