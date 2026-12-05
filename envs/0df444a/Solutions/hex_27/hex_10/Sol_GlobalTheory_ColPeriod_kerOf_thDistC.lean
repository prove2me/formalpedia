-- Prove2me | solution 1 for GlobalTheory.ColPeriod.kerOf_thDistC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:06.991035+00:00
-- url     : https://prove2.me/submissions/2f83102c-8c32-4397-8b5c-adba6fada4c1

import Mathlib
import Definitions.hex_76.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeFactsAt
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainWideTwistTransport
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Theorems.hex_5d.hex_b5.Thm_GlobalTheory_ColPeriod_jetOp_sum
import Theorems.hex_60.hex_4a.Thm_GlobalTheory_finite_divLat_quot_mulLat_homAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator (FnModAt FnMod facTop facPen Zmu)
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (StdOver IsFrames)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (jetSum RatIdx)
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (WtCompat InDeg HAt LatWithBasis)
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
variable {X : Fields} (A : Amb X)
theorem solution (Sa SB : Finset (HeightOneSpectrum (𝓞 X.E))) {cA cB : ℕ} (hA : 0 < cA) (hB : 0 < cB)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
    (mI : SB → X.E → X.K) (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ)
    {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)} (hN : Submodule.IsLattice X.E N)
    (hN' : Submodule.IsLattice X.E N') (fr : Frs X.E a SB) (fr' : Frs X.E b SB) (Ξ : HomE X.E a b → X.K) :
    kerOf (thDistC A Sa SB (cA * cB) sel mU mI lam lam' n) Sa cA cB N fr N' fr' Ξ =
      (muInvDet sel SB mU mI N fr * (muInvDet sel SB mU mI N' fr')⁻¹) • jetOp lam lam' (jetSum A Sa cA cB N N' Ξ) n := by
  have hfin := GlobalTheory.finite_divLat_quot_mulLat_homAt X.E a b Sa N N' cA cB hN hN' hA hB
  let _ := Fintype.ofFinite (↥(divLat cA (homAt Sa N N')) ⧸ (mulLat cB (homAt Sa N N')).comap (divLat cA (homAt Sa N N')).subtype)
  unfold kerOf jetSum latSum
  simp only [finsum_eq_sum_of_fintype]
  rw [jetOp_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_comm]
  congr 1
  unfold thDistC
  rw [if_pos]
  refine ⟨Dvd.intro_left _ rfl, ?_⟩
  have h := (Function.surjInv (Submodule.Quotient.mk_surjective
    ((mulLat cB (homAt Sa N N')).comap (divLat cA (homAt Sa N N')).subtype)) z).2
  change ((cA * cB : ℕ) : 𝓞 X.E) • _ ∈ homAt Sa N N'
  rw [Nat.cast_mul, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ h
