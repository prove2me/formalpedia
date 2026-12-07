-- Prove2me | Definitions.hex_a3.hex_e5.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_LAdicHeckeDeRham_LAdicHeckeFields_FieldOfLeaves
-- name    : Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_LAdicHeckeDeRham_LAdicHeckeFields_FieldOfLeaves
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:01:09.177484+00:00
-- url     : https://prove2.me/theorems/a3e5af30-83f3-597d-83b1-54a19814971c
-- title:
--   Field Of Leaves
-- statement:
--   Definitions and structural lemmas for Field Of Leaves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HeckeCharacterDeRham/DeRhamHeckeResults/LAdicHeckeDeRham/LAdicHeckeFields/FieldOfLeaves.lean

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_60.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateLimitCongruenceStatement
import Definitions.hex_a0.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateScaledIterateTendsStatement
import Definitions.hex_2d.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinearStatement
import Definitions.hex_ac.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUniqueStatement
import Definitions.hex_51.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateEventuallyZeroStatement
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateTorsionApproximationStatement
import Definitions.hex_35.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateLimitKernelZeroStatement
import Definitions.hex_b3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFBOfNear
import Definitions.hex_24.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNearPowerExistsStatement
import Definitions.hex_df.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesDeRhamPeriodStatement
import Definitions.hex_dc.hex_ce.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_LAdicHeckeDeRham_LAdicHeckeFields_Reduce
import Definitions.hex_d5.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateNormCyclotomicStatement
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateEndomorphismSeriesExistsStatement
import Definitions.hex_3e.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterValuesIntegralStatement
import Definitions.hex_14.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPropertiesResidueStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
namespace PositivityTheory.SecR.Hladr2
def TiltLeaf : Prop :=  ∀ {l : ℕ} [Fact l.Prime] (K : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ) (π : ↥(OL K)) (z : ℕ → Om l),
    LTData K χ π z → ∀ μ : ↥K.1 →ₐ[ℚ_[l]] Om l,
    ∃ (r : ↥(OL K) →+* Tl l) (v : ℕ → Tl l),
      (∀ n, v (n + 1) ^ qOf π = v n) ∧ v 0 ≠ 0 ∧ ‖thB l (tch l (v 0))‖ < 1 ∧
      (∀ c, ∃ c', tch l (r c) = oB K μ (c + π * c')) ∧
      (∀ (g : GQ l) (hg : g ∈ GK K) (φ : PowerSeries ↥(OL K)), PowerSeries.constantCoeff φ = 0 →
        ((PowerSeries.coeff 1 φ : ↥(OL K)) : ↥K.1) = ((χ ⟨g, hg⟩ : (↥K.1)ˣ) : ↥K.1) →
        PowerSeries.subst φ (ltSeries π) = PowerSeries.subst (ltSeries π) φ →
        ∀ n D, v n ^ D ∣ actT g (v n) - ∑ i ∈ Finset.range D, r (PowerSeries.coeff i φ) * v n ^ i) ∧
      (μ = K.1.val → ∀ n, ‖thB l (tch l (v n)) - ((z n : Om l) : ℂ_[l])‖ ≤ ‖(((π : ↥K.1) : Om l) : ℂ_[l])‖)
def ProductLeaf : Prop :=  ∀ {l : ℕ} [Fact l.Prime] (K : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ),
    (∀ (g : GQ l) (hg : g ∈ GK K), (∀ u ∈ GroundTheory.PAdicHodge.unramifiedClosure l, g u = u) →
      Algebra.norm ℚ_[l] ((χ ⟨g, hg⟩ : (↥K.1)ˣ) : ↥K.1) =
        (((GroundTheory.PAdicHodge.cycloChar ⊥ (Formalism.Per6.toBot g) : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l])) →
    ∀ t : (↥K.1 →ₐ[ℚ_[l]] Om l) → Formalism.Per6.BdRp l, (∀ μ, PrePer K χ μ (t μ)) →
      ∀ μ, (μ = K.1.val → t μ ∉ FB l 2) ∧ (μ ≠ K.1.val → t μ ∉ FB l 1)
variable {l : ℕ} [Fact l.Prime]
end PositivityTheory.SecR.Hladr2
namespace PositivityTheory.SecR.Hladr2
variable {l : ℕ} [Fact l.Prime]
end PositivityTheory.SecR.Hladr2
namespace PositivityTheory.SecR.Hladr2
variable {l : ℕ} [Fact l.Prime]
end PositivityTheory.SecR.Hladr2


