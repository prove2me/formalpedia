-- Prove2me | Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:38:30.394826+00:00
-- url     : https://prove2.me/theorems/01c576db-d8fb-4d54-a4cb-dd36d41009d0
-- title:
--   Theorem Three Of Explicit And Compact
-- statement:
--   Definitions and structural lemmas for Theorem Three Of Explicit And Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal
def projection_sandwich_lattice (D : D7) : Prop :=
  letI := D.host.cmStar
  ∀ (W : HSpace D.host.E) (P Q : ℕ), W.SigOK → (∀ τ, W.sig τ = (P, Q)) → 3 ≤ W.rank →
    ∀ s : Bool, (if s then 1 ≤ P else 1 ≤ Q) → ∃ x : W.V, W.hT x x = (if s then 1 else -1)
def projection_lemma_base_level (D : D7) : Prop :=
  letI := D.host.cmStar
  ∀ (W : HSpace D.host.E) (P Q : ℕ), W.SigOK → (∀ τ, W.sig τ = (P, Q)) → 3 ≤ W.rank →
    ∀ s : Bool, (if s then 1 ≤ P else 1 ≤ Q) →
    ∀ x : W.V, W.hT x x = (if s then 1 else -1) →
      ∃ (W' : HSpace D.host.E) (ι : W'.V →ₗ[D.host.E] W.V),
        HSpace.IsIsomEmb W' W ι ∧ LinearMap.range ι = LinearMap.ker (W.hT x) ∧ W'.SigOK ∧
        (∀ τ, W'.sig τ = (if s then (P - 1, Q) else (P, Q - 1))) ∧
        D.vol W / D.vol W' = Formalism.HermitianLatticesTheory.massRatioRightSide D.host.E W.rank
section DS
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder
def DiscreteSeriesDegreeBoundsOfGap (D : D7) : Prop :=
  ∀ (N : ℕ) (ε : Fin N → Bool) (lam : Fin N → ℝ) (ep0 h0 : ℝ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)) (w : H),
    let p : ℝ := (Finset.univ.filter (fun a => ε a = true)).card
    let q : ℝ := (Finset.univ.filter (fun a => ε a = false)).card
    1 ≤ p → 1 ≤ q →
    Formalism.QuantumDeterminants.IsHCParam lam → Formalism.QuantumDeterminants.GapAtLeast ε lam h0 →
    Real.exp (-(N : ℝ)) ≤ ep0 → ep0 < 1 / 2 →
    8192 * min p q * (p * q) ^ 3 * Real.log N / ep0 ^ 2 ≤ h0 →
    IsDS ε lam σ → w ≠ 0 →
    (1 - ep0) * Formalism.QuantumDeterminants.fdegHC lam ≤ fdegOf ((D.s.cdScale N ε : ENNReal) • Formalism.REAL.muG ε) σ w ∧
    fdegOf ((D.s.cdScale N ε : ENNReal) • Formalism.REAL.muG ε) σ w ≤
      4 * (Module.finrank ℂ (lowKSub ε lam σ) : ℝ) * (3 * p * q * lamAbs lam) ^ (p * q)
def DiscreteSeriesUpperBoundOfLargeGap (D : D7) : Prop :=
  ∀ (N : ℕ) (ε : Fin N → Bool) (lam : Fin N → ℝ) (h0 : ℝ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)) (w : H),
    let p : ℝ := (Finset.univ.filter (fun a => ε a = true)).card
    let q : ℝ := (Finset.univ.filter (fun a => ε a = false)).card
    1 ≤ p → 1 ≤ q →
    Formalism.QuantumDeterminants.IsHCParam lam → Formalism.QuantumDeterminants.GapAtLeast ε lam h0 →
    120 * (N : ℝ) * (min p q) ^ ((3 : ℝ) / 2) ≤ h0 →
    IsDS ε lam σ → w ≠ 0 →
    fdegOf ((D.s.cdScale N ε : ENNReal) • Formalism.REAL.muG ε) σ w ≤
      4 * (Module.finrank ℂ (lowKSub ε lam σ) : ℝ) * (3 * p * q * lamAbs lam) ^ (p * q)
def FormalDegreeComparisonCompactCase (D : D7) : Prop :=
  ∀ (N : ℕ) (ε : Fin N → Bool) (lam : Fin N → ℝ) (ep0 : ℝ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)) (w : H),
    ((Finset.univ.filter (fun a => ε a = true)).card = 0 ∨ (Finset.univ.filter (fun a => ε a = false)).card = 0) →
    Formalism.QuantumDeterminants.IsHCParam lam → Real.exp (-(N : ℝ)) ≤ ep0 → ep0 < 1 / 2 →
    IsDS ε lam σ → w ≠ 0 →
    (1 - ep0) * Formalism.QuantumDeterminants.fdegHC lam ≤ fdegOf ((D.s.cdScale N ε : ENNReal) • Formalism.REAL.muG ε) σ w ∧
    fdegOf ((D.s.cdScale N ε : ENNReal) • Formalism.REAL.muG ε) σ w ≤ 4 * (Module.finrank ℂ (lowKSub ε lam σ) : ℝ)
end DS
def spectralGapLowerBound (D : D7) (ep0 : ℝ) : ℝ :=
  8192 * (min (pY D) (qY D) : ℕ) * ((pY D : ℝ) * (qY D : ℝ)) ^ 3 * Real.log (D.R.r : ℝ) / ep0 ^ 2
def SigmaDegreeTwoSidedBoundOfGap (D : D7) : Prop :=
  ∀ ep0 : ℝ, Real.exp (-(D.R.r : ℝ)) ≤ ep0 → ep0 < 1 / 2 → ∀ ρ : D.what₂.Tau,
    GapAtLeast (rowSgn D) (rowLam D ρ) (spectralGapLowerBound D ep0) →
    (1 - ep0) * dimV (rowLam D ρ) ≤ D.dsig ρ ∧
    D.dsig ρ ≤ 4 * dTau (rowSgn D) (rowLam D ρ) *
      (3 * (pY D : ℝ) * (qY D : ℝ) * lamAbs (rowLam D ρ)) ^ (pY D * qY D)
def SigmaDegreeBoundOfDiscreteSeriesBounds (D : D7) : Prop := DiscreteSeriesDegreeBoundsOfGap D → FamilyMassLastLine D → DsigEx D → SigmaDegreeTwoSidedBoundOfGap D
def DiscreteSeriesDegreeAndUpperBoundOfScale (D : D7) : Prop := Adm3 D → cdScaleTie D → DiscreteSeriesDegreeBoundsOfGap D ∧ DiscreteSeriesUpperBoundOfLargeGap D
def DstarM (D : D7) : ℝ := DstarP D (D.host.g 0) (D.host.g 1) (massI D D.R.r) D.dsig
def BaseVolumeEqualsMass (D : D7) : Prop := volY0 D = massI D D.R.r
def piN (n g : ℕ) : ℝ := ∏ i ∈ Finset.Icc 1 n, (1 - ((g : ℝ) ^ i)⁻¹)
def LocalIndexFormulasAndBounds (D : D7) : Prop :=
  (∀ i : Fin 2,
    idxColLoc (D.host.g i) D.R.k = (D.host.g i : ℝ) ^ (D.R.k * (D.R.k + 1) / 2) * piN D.R.k (D.host.g i) ∧
    idxRowLoc (D.host.g i) D.R.k D.R.m =
      (D.host.g i : ℝ) ^ ((D.R.r ^ 2 + 3 * D.R.k + 1 + 2 * D.R.rS) / 2) * piN D.R.r (D.host.g i) ∧
    1 - 2 * ((D.host.g i : ℝ) ^ (D.R.k + 1))⁻¹ ≤ piN D.R.r (D.host.g i) / piN D.R.k (D.host.g i) ∧
    piN D.R.r (D.host.g i) / piN D.R.k (D.host.g i) ≤ 1) ∧
  ∀ n g : ℕ, 3 ≤ g → 1 / 2 ≤ piN n g ∧ piN n g ≤ 1
def IndexProductFormulasAndRatio (D : D7) : Prop :=
  idxPi D (D.host.g 0) (D.host.g 1) =
    ∏ i : Fin 2, ((D.host.g i : ℝ) ^ (D.R.k * (D.R.k + 1) / 2) * piN D.R.k (D.host.g i)) ^ D.R.f ∧
  idxSig D (D.host.g 0) (D.host.g 1) =
    ∏ i : Fin 2, ((D.host.g i : ℝ) ^ ((D.R.r ^ 2 + 3 * D.R.k + 1 + 2 * D.R.rS) / 2) *
      piN D.R.r (D.host.g i)) ^ D.R.f ∧
  idxSig D (D.host.g 0) (D.host.g 1) / idxPi D (D.host.g 0) (D.host.g 1) =
    ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) ^ (D.R.f * (D.R.m * (2 * D.R.k + D.R.m - 1) / 2)) *
      ∏ i : Fin 2, ∏ j ∈ Finset.Ioc D.R.k D.R.r, (1 - ((D.host.g i : ℝ) ^ j)⁻¹) ^ D.R.f
def RowsA (D : D7) (sc : Scale) (CY : ℝ) (Δ : ℝ) : Prop :=
  Real.log (2 * D.host.v) ≤ sc.L ∧
  (∀ i : Fin 2, Real.log (D.host.g i : ℝ) ≤ CY * sc.L) ∧
  44 ≤ D.R.m ∧ D.R.m ≤ D.R.k ∧ (D.R.m : ℝ) ≤ sc.x ∧ Real.log (2 * (D.R.k : ℝ)) ≤ sc.L ∧
  (∀ u ρ, uN D u ρ 0 - uN D u ρ (D.R.k - 1) ≤ 2 * sc.a) ∧
  (∀ u ρ, IsTop D ρ →
    (D.R.k : ℝ) * (4 * Δ) ≤ uN D u ρ 0 - vN D ρ 0 ∧ uN D u ρ (D.R.k - 1) ≤ -((D.R.k : ℝ) * (4 * Δ)))
def DataA (D : D7) (sc : Scale) (C0 CY : ℝ) (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ) : Prop :=
  DataB D sc C0 Δ w ∧ RowsA D sc CY Δ
def LemmaFiveOneIdentity (D : D7) : Prop :=
  letI := D.host.cmStar
  ∀ u : D.what₂.Word,
    (D.R.f : ℝ) * D.R.k * logXuD D u =
      (D.R.f : ℝ) * (((D.R.m : ℝ) - 1) * D.R.k + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2) *
          Real.log (D.host.v / Real.pi)
      - (D.R.f : ℝ) * (((D.R.m : ℝ) - 1) / 2) * Real.log (2 * D.host.v)
      + ∑ M ∈ Finset.Ioc D.R.k D.R.r, Real.log (Formalism.HermitianLatticesTheory.lValEta D.host.E M)
      + (D.R.f : ℝ) * ((D.R.m : ℝ) * (2 * D.R.k + D.R.m - 1) / 2) *
          Real.log ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ))
      + (D.R.f : ℝ) * ∑ i : Fin 2, ∑ j ∈ Finset.Ioc D.R.k D.R.r,
          Real.log (1 - ((D.host.g i : ℝ) ^ j)⁻¹)
      + ∑ ρ, Real.log (D.dsig ρ * facProd D.R.r / vand (uColR D u ρ))
def LogWordScaleClosedFormOfIndexFormulas (D : D7) : Prop := MassRatio₂ D → VolumeEqMass₂ D → IndexProductFormulasAndRatio D → LemmaFiveOneIdentity D
def lowS (D : D7) (sc : Scale) (w : ℕ → D.what₂.Tau → ℝ) : ℝ :=
  (∑ j ∈ range D.R.m, (1 / (D.R.f : ℝ)) * ∑ ρ, Real.log (w j ρ * D.host.v / Real.pi)) +
    (D.R.m : ℝ) * (∑ i : Fin 2, Real.log (D.host.g i : ℝ)) - 11 * sc.L
def Conclusion5Sharp (D : D7) (sc : Scale) (C0 CY : ℝ) : Prop :=
  ∀ (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ), DataA D sc C0 CY Δ w → ∀ u : D.what₂.Word,
    lowS D sc w ≤ logXuD D u ∧ logXuD D u ≤ (15 + 3 * CY) * D.R.m * sc.L
def LogXuLowerBoundOfWeightFloor (D : D7) (sc : Scale) (C0 CY : ℝ) : Prop :=
  ∀ (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ), DataA D sc C0 CY Δ w → ∀ wpp : ℝ, 0 < wpp →
    (∀ ρ j, j < D.R.m → wpp ≤ w j ρ) → 3 / 4 * sc.L ≤ Real.log wpp → ∀ u : D.what₂.Word,
    (D.R.m : ℝ) * Real.log wpp + (D.R.m : ℝ) * (∑ i : Fin 2, Real.log (D.host.g i : ℝ)) - 11 * sc.L
      ≤ logXuD D u ∧
    (D.R.m : ℝ) * sc.L / 2 ≤
      (D.R.m : ℝ) * Real.log wpp + (D.R.m : ℝ) * (∑ i : Fin 2, Real.log (D.host.g i : ℝ)) - 11 * sc.L
def VandermondeCountExplicit (D : D7) (sc : Scale) (C0 CY : ℝ) : Prop :=
  ∀ (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ), DataA D sc C0 CY Δ w → ∀ Γ : ℝ, 1 ≤ Γ → ∀ u : D.what₂.Word,
    2 ≤ (D.mem u).A.T → D.R.f ≤ 2 ^ (D.R.k - 1) →
    Real.exp (logXuD D u) * Γ ^ (-(2 : ℝ) / (D.R.f * D.R.k)) ≤ ((D.mem u).A.T : ℝ) →
    ((D.mem u).A.T : ℝ) ≤
      Real.exp (logXuD D u) * Γ ^ (-(2 : ℝ) / (D.R.f * D.R.k)) * (1 + 1 / ((D.R.f : ℝ) * D.R.k)) →
    (DstarD D * Γ ^ (-(2 : ℝ)) / 2 ≤ duStarU D u * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f ∧
      duStarU D u * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f ≤ Real.exp 1 * (DstarD D * Γ ^ (-(2 : ℝ)))) ∧
    Real.log ((D.mem u).A.T : ℝ) ≤ logXuD D u + 1 ∧
    lowS D sc w - 2 * Real.log Γ / ((D.R.f : ℝ) * D.R.k) ≤ Real.log ((D.mem u).A.T : ℝ) ∧
    (2 * Real.log Γ / ((D.R.f : ℝ) * D.R.k) ≤ 1 →
      logXuD D u - 2 * Real.log Γ / ((D.R.f : ℝ) * D.R.k) ≤ Real.log ((D.mem u).A.T : ℝ) ∧
      logXuD D u - 1 ≤ logXuD D u - 2 * Real.log Γ / ((D.R.f : ℝ) * D.R.k) ∧
      (D.R.m : ℝ) * sc.L / 2 ≤ logXuD D u - 1)
def LemmaVStrong (D : D7) : Prop :=
  ∀ u : D.what₂.Word, 2 * Real.log (D.mem u).A.GamP / ((D.R.f : ℝ) * D.R.k) ≤ 1
def VandermondeVariationExplicitBound (D : D7) (sc : Scale) (C0 CY : ℝ) : Prop :=
  ∀ (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ), DataA D sc C0 CY Δ w →
    (∀ (u u' : D.what₂.Word) (ρ : D.what₂.Tau),
      |Real.log (vand (uColR D u ρ)) - Real.log (vand (uColR D u' ρ))| ≤
        D.R.k * (1 + Real.log D.R.k) + 2) ∧
    ∀ u u' : D.what₂.Word, |logXuD D u - logXuD D u'| ≤ 1 + Real.log D.R.k + 2 / (D.R.k : ℝ)
def VandermondeCountBound (D : D7) (sc : Scale) (C0 CY : ℝ) : Prop :=
  Conclusion5Sharp D sc C0 CY ∧ LogXuLowerBoundOfWeightFloor D sc C0 CY ∧ VandermondeCountExplicit D sc C0 CY ∧ VandermondeVariationExplicitBound D sc C0 CY
def VandermondeCountExplicitBound (D : D7) (sc : Scale) (C0 CY : ℝ) : Prop :=
  VolumeMass D → SigmaDegreeTwoSidedBoundOfGap D → LocalIndexFormulasAndBounds D → Conclusion4b D → PartFourSectionBData D sc 8192 C0 → VandermondeCountBound D sc C0 CY
section Fam
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
def FamilyMassExplicit : Prop := ∀ x (i : Fm.Ix x), projection_sandwich_lattice (Fm.D x i) ∧ projection_lemma_base_level (Fm.D x i)
def FamilyTheoremThreeExplicit : Prop := ∀ x (i : Fm.Ix x), DiscreteSeriesDegreeBoundsOfGap (Fm.D x i) ∧ DiscreteSeriesUpperBoundOfLargeGap (Fm.D x i)
def FamilySigmaDegreeTwoSidedBound : Prop := ∀ x (i : Fm.Ix x), SigmaDegreeTwoSidedBoundOfGap (Fm.D x i)
def FamilyVolumeMassAndIndexFormulas : Prop := ∀ x (i : Fm.Ix x), BaseVolumeEqualsMass (Fm.D x i) ∧ LocalIndexFormulasAndBounds (Fm.D x i) ∧ IndexProductFormulasAndRatio (Fm.D x i)
def FamilyLemmaFiveOne : Prop := ∀ x (i : Fm.Ix x), LemmaFiveOneIdentity (Fm.D x i)
def FamilyVandermondeCountExplicit : Prop :=
  ∀ C0 CY : ℝ, ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, VandermondeCountBound (Fm.D x i) (Fm.L x i).sc C0 CY
def FamilyLogGammaBound : Prop := ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, LemmaVStrong (Fm.D x i)
def FamilyMassExplicitOfVolumeAgreement : Prop := FamilyPartOne Fm → VolTieF Fm → FamilyMassExplicit Fm
def FamilyTheoremThreeExplicitStatement : Prop := FamilyTheoremThreeAdmitted Fm → FamilyTheoremThreeExplicit Fm
def FamilySigmaStatement : Prop := FamilyTheoremThreeExplicit Fm → FamilyTheoremThreeAdmitted Fm → DsigExF Fm → FamilySigmaDegreeTwoSidedBound Fm
def FamilyIndexFormulasOfMassVolumeBounds : Prop := FamilyMassVolumeBounds Fm → FamilyVolumeMassAndIndexFormulas Fm
def FamilyIdentityOfMassVolumeAndIndices : Prop := FamilyMassVolumeBounds Fm → FamilyVolumeMassAndIndexFormulas Fm → FamilyLemmaFiveOne Fm
def FamilyVandermondeCountBound : Prop := FamilyMassVolumeBounds Fm → FamilySigmaDegreeTwoSidedBound Fm → FamilyVolumeMassAndIndexFormulas Fm → FamilyPartFourSectionB Fm 8192 → FamilyVandermondeCountExplicit Fm
end Fam
def RowsAF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∀ C0 : ℝ, ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ (i : Fm.Ix x) (Δ : ℝ) (w : ℕ → (Fm.D x i).what₂.Tau → ℝ),
    DataB (Fm.D x i) (Fm.L x i).sc C0 Δ w → RowsA (Fm.D x i) (Fm.L x i).sc C0 Δ
section DS
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder
end DS
end Formalism.MainNotions.StandardLattice


