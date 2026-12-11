-- Prove2me | Definitions.hex_00.hex_04.Def_EulerChunk3641_017da
-- name    : EulerChunk3641_017da
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:16:17.106282+00:00
-- url     : https://prove2.me/theorems/000453d7-3a7d-58a6-8228-ee185ea1f05c
-- title:
--   EulerChunk3641_017da
-- statement:
--   EulerChunk3641_017da is a chunk of the Euler development, importing only the published server module Def_EulerChunk3641_017cb. It gives the next unit of the Euler packet development in canonical order idx110. $$\mathrm{section\ EulerChunkUnit}$$ The unit's statements are preserved verbatim from the canonical chunk. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017cb (job cd0adf7f PUBLISHED run450); body verbatim from canonical chunk_017da modulo imports, all 107 canonical imports stripped including trailing 017cb/017ba/017bb lines; scoped *_path := rfl / Field.congr hog grep zero; maxHeartbeats absent.

import Definitions.hex_b5.hex_93.Def_EulerChunk3641_017cb
section EulerChunkUnit

/-! Every actual compact high/corrector pair is a member of the closed lifted solenoidal space. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerMetricTransport
  EulerCylinderSmoothOrbit EulerLpCylinderPaths EulerPacketProfileRecursion
  EulerPacketConstructedPiola
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U)

def packetInverseCoefficient : MatrixCoefficient D.T
    (fun z => D.FInv.field (D.clamp z.1) z.2.1) where
  path := D.FInv.field
  orbit := D.FInv.translation_contDiff
  raw_eq t _ _ := by rw [EulerTransversePacketProvider.Data.clamp_coe]

def piolaPairRaw (κ : ℝ) (raw : VectorField) (p : ℕ) : VectorField := fun z =>
  D.FInv.field (D.clamp z.1) z.2.1 (κ^p • raw z+κ^(p+1) • D.curlCorrector P raw z)

def piolaPairField {raw : VectorField} (G : Field P D.T raw)
    (C : Field P D.T (D.curlCorrector P raw)) (κ : ℝ) (p : ℕ) :
    Field P D.T (piolaPairRaw (P := P) D κ raw p) :=
  (packetInverseCoefficient D).multiply ((G.smul (κ^p)).add (C.smul (κ^(p+1))))

theorem piolaPairField_mem {raw : VectorField} (G : Field P D.T raw)
    (C : Field P D.T (D.curlCorrector P raw)) (κ : ℝ) (p : ℕ) (t : Icc (0 : ℝ) D.T)
    (Ξ : Space → Space) (hΞ : ContDiff ℝ ∞ Ξ)
    (hF : ∀ x, fderiv ℝ Ξ x = D.F.field t x)
    (hdet : ∀ x, (EulerPacketPiola.operatorMatrix (D.F.field t x)).det = 1)
    (hs : G.path t ∈ Supported P Space D.support D.support_measurable)
    (hm : ∀ x, (∫ θ in (0 : ℝ)..P, raw (t,(x,θ))) = 0)
    (htan : ∀ x θ, inner ℝ (D.normalField (t,(x,θ))) (raw (t,(x,θ))) = 0) :
    (piolaPairField D G C κ p).path t ∈ divergenceFreeSpace P κ D.m₀ := by
  let A := pointField P G.path G.orbit t
  have hA : ∀ x, ContDiff ℝ ∞ (localFieldLift P A x) := pointField_smooth P G.path G.orbit t
  have hAc : HasCompactSupport A := by
    change HasCompactSupport (pointField P G.path G.orbit t)
    rw [pointField_eq_representative]
    exact representative_hasCompactSupport P D.support D.support_measurable D.support_compact
      (G.path t) (path_evaluation_smooth P G.path G.orbit t) hs
  have hAm : ∀ x, (∫ θ in (0 : ℝ)..P, A (x,(θ : AddCircle P))) = 0 :=
    rawMean_pointField D G t hm
  have hN : ContDiff ℝ ∞ (EulerPacketConstructedPiola.normal (D.deformationEquiv t) D.m₀) :=
    D.normal.smooth t
  have hAt : ∀ z, inner ℝ (EulerPacketConstructedPiola.normal (D.deformationEquiv t) D.m₀ z.1)
      (A z) = 0 := by
    intro z
    obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
    have ht := htan z.1 θ
    rw [EulerTransversePacketProvider.Data.normalField,
      EulerTransversePacketProvider.Data.clamp_coe,G.raw_eq,hθ] at ht
    exact ht
  let L := pairLp P κ D.m₀ Ξ A hΞ hAc (D.deformationEquiv t) hN D.initialNormal_ne_zero hA hAm p
  have hL : L ∈ divergenceFreeSpace P κ D.m₀ :=
    pairLp_mem P κ D.m₀ Ξ A hΞ hAc (D.deformationEquiv t) hN D.initialNormal_ne_zero hA hAm p
  have hLrep := pairLp_ae P κ D.m₀ Ξ A hΞ hAc (D.deformationEquiv t) hN
    D.initialNormal_ne_zero hA hAm hF hdet hAt p
  let H := piolaPairField D G C κ p
  have he : H.path t = L := by
    apply Lp.ext
    filter_upwards [pointField_ae P H.path H.orbit t,hLrep] with z hp' hl
    obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
    have hh := H.raw_eq t z.1 θ
    rw [hθ] at hh
    calc
      H.path t z = pointField P H.path H.orbit t z := hp'
      _ = piolaPairRaw (P := P) D κ raw p (t,(z.1,θ)) := hh.symm
      _ = (D.deformationEquiv t z.1).symm
          (κ^p • A z+κ^(p+1) • EulerPacketConstructedPiola.corrector P
            (D.deformationEquiv t) D.m₀ A z) := by
        change D.FInv.field (D.clamp t) z.1
          (κ^p • raw (t,(z.1,θ))+κ^(p+1) • D.curlCorrector P raw (t,(z.1,θ))) = _
        rw [EulerTransversePacketProvider.Data.clamp_coe,G.raw_eq,
          rawCorrector_eq_lifted D G t hm,hθ]
        rfl
      _ = L z := hl.symm
  rw [show (piolaPairField D G C κ p).path t = L from he]
  exact hL

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact angular mean and raw corrector identities for the constructed source profiles. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (I Iprimary : EulerTransversePacketProvider.InitialData P D)

include hT in
theorem source_high_mean_zero (p : ℕ) (t : ℝ) (x : Space) :
    (∫ θ in (0 : ℝ)..P, (sourceProfiles P M D I Iprimary p).high (t,(x,θ))) = 0 := by
  by_cases hp0 : p = 0
  · subst p
    simp only [sourceProfiles,profiles_zero]
    change (∫ _ in (0 : ℝ)..P, (0 : Space)) = 0
    exact intervalIntegral.integral_zero
  by_cases hp1 : p = 1
  · subst p
    simpa only [sourceProfiles,profiles_one,homogeneousPrimary,primaryProfile] using
      (homogeneousForcing (P := P) D).vector_mean_zero Iprimary t x
  have hp : 2 ≤ p := by omega
  let h : Nonempty (EulerTransversePacketProvider.Forcing P D
      (highForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))) :=
    ⟨source_highForcing P M D hT I Iprimary p hp⟩
  have he : sourceProfiles P M D I Iprimary p =
      EulerPacketProfileRecursion.step (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary) :=
    profiles_step _ _ p hp
  rw [he]
  change (∫ θ in (0 : ℝ)..P, (EulerTransversePacketProvider.highSolve P D I
      (highForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))).1 (t,(x,θ))) = 0
  rw [EulerTransversePacketProvider.highSolve_of_admissible D I _ h]
  exact (Classical.choice h).vector_mean_zero I t x

theorem source_corrector_eq (p : ℕ) (hp : 1 ≤ p) :
    (sourceProfiles P M D I Iprimary p).corrector =
      D.curlCorrector P (sourceProfiles P M D I Iprimary p).high := by
  by_cases hp1 : p = 1
  · subst p
    simp only [sourceProfiles,profiles_one,homogeneousPrimary,primaryProfile]
    rfl
  have hp2 : 2 ≤ p := by omega
  exact profiles_corrector _ _ p hp2

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine Piola constraint for every generated source high/corrector pair. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerPacketPointJets
  EulerPacketProfileRecursion EulerLpCylinderPaths
open scoped ContDiff

theorem Field.changeTime_apply {P T T' : ℝ} [Fact (0 < P)] {raw : VectorField}
    (G : Field P T raw) (h : T = T') (t : Icc (0 : ℝ) T) :
    (G.changeTime h).path ⟨t,by rw [← h]; exact t.property⟩ = G.path t := by
  subst T'
  rfl

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (I Iprimary : EulerTransversePacketProvider.InitialData P D)

def sourceTime (t : Icc (0 : ℝ) M.T) : Icc (0 : ℝ) D.T :=
  ⟨t,by rw [← hT]; exact t.property⟩

def sourcePairField (κ : ℝ) (p : ℕ) :
    Field P M.T (fun z => (sourceOperators P M D I).inverseFrame z
      (κ^p • (sourceProfiles P M D I Iprimary p).high z +
        κ^(p+1) • (sourceProfiles P M D I Iprimary p).corrector z)) :=
  (sourceCoefficientData P M D I hT).inverse.multiply
    (((sourceProfileWitness P M D hT I Iprimary p).high.smul (κ^p)).add
      ((sourceProfileWitness P M D hT I Iprimary p).corrector.smul (κ^(p+1))))

theorem sourcePairField_mem (κ : ℝ) (p : ℕ) (hp : 1 ≤ p) (t : Icc (0 : ℝ) M.T)
    (Ξ : Space → Space) (hΞ : ContDiff ℝ ∞ Ξ)
    (hF : ∀ x, fderiv ℝ Ξ x = D.F.field (sourceTime M D hT t) x)
    (hdet : ∀ x, (EulerPacketPiola.operatorMatrix (D.F.field (sourceTime M D hT t) x)).det = 1) :
    (sourcePairField P M D hT I Iprimary κ p).path t ∈ divergenceFreeSpace P κ D.m₀ := by
  let W := sourceProfileWitness P M D hT I Iprimary p
  let G := W.high.changeTime hT
  let C := (W.corrector.congr (fun _ _ _ => by rw [source_corrector_eq P M D I Iprimary p hp])).changeTime hT
  let V := piolaPairField D G C κ p
  have hs : G.path (sourceTime M D hT t) ∈ Supported P Space D.support D.support_measurable :=
    G.supported_of_raw_zero D.support D.support_measurable
      (raw_zero_changeTime hT D.support W.high_zero) _
  have hm : ∀ x, (∫ θ in (0 : ℝ)..P,
      (sourceProfiles P M D I Iprimary p).high (sourceTime M D hT t,(x,θ))) = 0 :=
    source_high_mean_zero P M D hT I Iprimary p _
  have ht : ∀ x θ, inner ℝ (D.normalField (sourceTime M D hT t,(x,θ)))
      ((sourceProfiles P M D I Iprimary p).high (sourceTime M D hT t,(x,θ))) = 0 :=
    source_high_tangent P M D hT I Iprimary p _
  have hV : V.path (sourceTime M D hT t) ∈ divergenceFreeSpace P κ D.m₀ :=
    piolaPairField_mem D G C κ p (sourceTime M D hT t) Ξ hΞ hF hdet hs hm ht
  let H := sourcePairField P M D hT I Iprimary κ p
  have he : (H.changeTime hT).path = V.path := by
    apply Field.path_eq_of_raw_eq
    intro r x θ
    change D.FInv.field (D.clamp r) x
        (κ^p • (sourceProfiles P M D I Iprimary p).high (r,(x,θ)) +
          κ^(p+1) • D.curlCorrector P (sourceProfiles P M D I Iprimary p).high (r,(x,θ))) =
      D.FInv.field (D.clamp r) x
        (κ^p • (sourceProfiles P M D I Iprimary p).high (r,(x,θ)) +
          κ^(p+1) • (sourceProfiles P M D I Iprimary p).corrector (r,(x,θ)))
    rw [source_corrector_eq P M D I Iprimary p hp]
  have hev : H.path t = V.path (sourceTime M D hT t) :=
    (H.changeTime_apply hT t).symm.trans (congrArg (fun q => q (sourceTime M D hT t)) he)
  rw [hev]
  exact hV

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Every joined high/corrector pair lies in the actual lifted solenoidal space. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerPacketPointJets
  EulerPacketProfileRecursion EulerLpCylinderPaths
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)

def joinedPairField (κ : ℝ) (p : ℕ) :
    Field P M.T (fun z => (joinedSourceOperators P M D τ hτ hτT B).inverseFrame z
      (κ^p • (joinedSourceProfiles P M D τ hτ hτT B primary p).high z +
        κ^(p+1) • (joinedSourceProfiles P M D τ hτ hτT B primary p).corrector z)) :=
  (joinedSourceCoefficientData P M D τ hτ hτT B hT).inverse.multiply
    (((joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary p).high.smul (κ^p)).add
      ((joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary p).corrector.smul (κ^(p+1))))

theorem joinedPairField_mem
    (hc : primary.corrector = D.curlCorrector P primary.high)
    (hm : ∀ (t : Icc (0 : ℝ) M.T) x, (∫ θ in (0 : ℝ)..P, primary.high (t,(x,θ))) = 0)
    (ht : ∀ (t : Icc (0 : ℝ) M.T) x θ,
      inner ℝ (D.normalField (t,(x,θ))) (primary.high (t,(x,θ))) = 0)
    (κ : ℝ) (p : ℕ) (hp : 1 ≤ p) (t : Icc (0 : ℝ) M.T)
    (Ξ : Space → Space) (hΞ : ContDiff ℝ ∞ Ξ)
    (hF : ∀ x, fderiv ℝ Ξ x = D.F.field (sourceTime M D hT t) x)
    (hdet : ∀ x, (EulerPacketPiola.operatorMatrix (D.F.field (sourceTime M D hT t) x)).det = 1) :
    (joinedPairField P M D hT τ hτ hτT B primary hprimary κ p).path t ∈
      divergenceFreeSpace P κ D.m₀ := by
  let W := joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary p
  let G := W.high.changeTime hT
  let C := (W.corrector.congr (fun _ _ _ => by
    rw [joinedSource_corrector_eq P M D τ hτ hτT B primary hc p hp])).changeTime hT
  let V := piolaPairField D G C κ p
  have hs : G.path (sourceTime M D hT t) ∈ Supported P Space D.support D.support_measurable :=
    G.supported_of_raw_zero D.support D.support_measurable
      (raw_zero_changeTime hT D.support W.high_zero) _
  have hm' : ∀ x, (∫ θ in (0 : ℝ)..P,
      (joinedSourceProfiles P M D τ hτ hτT B primary p).high (sourceTime M D hT t,(x,θ))) = 0 :=
    joinedSource_high_mean_zero P M D hT τ hτ hτT B primary hprimary hm p hp t
  have ht' : ∀ x θ, inner ℝ (D.normalField (sourceTime M D hT t,(x,θ)))
      ((joinedSourceProfiles P M D τ hτ hτT B primary p).high (sourceTime M D hT t,(x,θ))) = 0 :=
    joinedSource_high_tangent_all P M D hT τ hτ hτT B primary hprimary ht p hp t
  have hV : V.path (sourceTime M D hT t) ∈ divergenceFreeSpace P κ D.m₀ :=
    piolaPairField_mem D G C κ p (sourceTime M D hT t) Ξ hΞ hF hdet hs hm' ht'
  let H := joinedPairField P M D hT τ hτ hτT B primary hprimary κ p
  have he : (H.changeTime hT).path = V.path := by
    apply Field.path_eq_of_raw_eq
    intro r x θ
    change D.FInv.field (D.clamp r) x
        (κ^p • (joinedSourceProfiles P M D τ hτ hτT B primary p).high (r,(x,θ)) +
          κ^(p+1) • D.curlCorrector P (joinedSourceProfiles P M D τ hτ hτT B primary p).high (r,(x,θ))) =
      D.FInv.field (D.clamp r) x
        (κ^p • (joinedSourceProfiles P M D τ hτ hτT B primary p).high (r,(x,θ)) +
          κ^(p+1) • (joinedSourceProfiles P M D τ hτ hτT B primary p).corrector (r,(x,θ)))
    rw [joinedSource_corrector_eq P M D τ hτ hτT B primary hc p hp]
  have hev : H.path t = V.path (sourceTime M D hT t) :=
    (H.changeTime_apply hT t).symm.trans (congrArg (fun q => q (sourceTime M D hT t)) he)
  rw [hev]
  exact hV

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual finite joined packet, including its terminal corrector, satisfies the lifted constraint. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory Finset EulerSmoothLimit EulerLiftedGradientSpace EulerPacketPointJets
  EulerPacketProfileRecursion EulerFiniteGrades
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)

def joinedPacketPullbackField (N : ℕ) (κ : ℝ) :
    Field P M.T (fun z => (joinedSourceOperators P M D τ hτ hτT B).inverseFrame z
      (fieldSum (N+1) κ (assembledVelocity N (joinedSourceProfiles P M D τ hτ hτT B primary)) z)) := by
  let a := joinedSourceProfiles P M D τ hτ hτT B primary
  let term := fun i : ℕ =>
    (joinedPairField P M D hT τ hτ hτT B primary hprimary κ (i+1)).add
      ((joinedMeanPullbackField P M D hT τ hτ hτT B primary hprimary (i+1)).smul (κ^(i+1)))
  let total := Field.finsetSum (range N) _ term
  refine total.congr ?_
  intro t x θ
  have ha0 : a 0 = 0 := profiles_zero _ _
  have hu0 : (a 0).high+(a 0).mean = (0 : VectorField) := by rw [ha0]; simp
  have hc0 : (a 0).corrector = (0 : VectorField) := by rw [ha0]; rfl
  have he := fieldSum_assemble_from_one N κ (fun i => (a i).high+(a i).mean)
    (fun i => (a i).corrector) hu0 hc0 (t,(x,θ))
  change (joinedSourceOperators P M D τ hτ hτT B).inverseFrame (t,(x,θ))
    (fieldSum (N+1) κ (assemble N (fun i => (a i).high+(a i).mean)
      (fun i => (a i).corrector)) (t,(x,θ))) = _
  rw [he,map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  change (joinedSourceOperators P M D τ hτ hτT B).inverseFrame (t,(x,θ))
      (κ^(i+1) • ((a (i+1)).high (t,(x,θ))+(a (i+1)).mean (t,(x,θ))) +
        κ^(i+2) • (a (i+1)).corrector (t,(x,θ))) =
    (joinedSourceOperators P M D τ hτ hτT B).inverseFrame (t,(x,θ))
      (κ^(i+1) • (a (i+1)).high (t,(x,θ)) + κ^(i+2) • (a (i+1)).corrector (t,(x,θ))) +
      κ^(i+1) • (joinedSourceOperators P M D τ hτ hτT B).inverseFrame (t,(x,θ)) ((a (i+1)).mean (t,(x,θ)))
  simp only [map_add,map_smul,smul_add]
  abel

theorem joinedPacketPullbackField_path (N : ℕ) (κ : ℝ) :
    (joinedPacketPullbackField P M D hT τ hτ hτT B primary hprimary N κ).path =
      ∑ i ∈ range N, ((joinedPairField P M D hT τ hτ hτT B primary hprimary κ (i+1)).path +
        κ^(i+1) • (joinedMeanPullbackField P M D hT τ hτ hτT B primary hprimary (i+1)).path) := rfl

theorem joinedPacketPullbackField_mem
    (hmean : primary.mean = 0)
    (hc : primary.corrector = D.curlCorrector P primary.high)
    (hm : ∀ (t : Icc (0 : ℝ) M.T) x, (∫ θ in (0 : ℝ)..P, primary.high (t,(x,θ))) = 0)
    (ht : ∀ (t : Icc (0 : ℝ) M.T) x θ,
      inner ℝ (D.normalField (t,(x,θ))) (primary.high (t,(x,θ))) = 0)
    (A : SourceCoefficientAgreement M D) (N : ℕ) (κ : ℝ) (t : Icc (0 : ℝ) M.T)
    (Ξ : Space → Space) (hΞ : ContDiff ℝ ∞ Ξ)
    (hF : ∀ x, fderiv ℝ Ξ x = D.F.field (sourceTime M D hT t) x)
    (hdet : ∀ x, (EulerPacketPiola.operatorMatrix (D.F.field (sourceTime M D hT t) x)).det = 1) :
    (joinedPacketPullbackField P M D hT τ hτ hτT B primary hprimary N κ).path t ∈
      divergenceFreeSpace P κ D.m₀ := by
  rw [joinedPacketPullbackField_path]
  have he : (∑ i ∈ range N, ((joinedPairField P M D hT τ hτ hτT B primary hprimary κ (i+1)).path +
        κ^(i+1) • (joinedMeanPullbackField P M D hT τ hτ hτT B primary hprimary (i+1)).path)) t =
      ∑ i ∈ range N, ((joinedPairField P M D hT τ hτ hτT B primary hprimary κ (i+1)).path t +
        κ^(i+1) • (joinedMeanPullbackField P M D hT τ hτ hτT B primary hprimary (i+1)).path t) :=
    map_sum (ContinuousMap.evalCLM ℝ t) _ (range N)
  rw [he]
  apply (divergenceFreeSpace P κ D.m₀).sum_mem
  intro i _
  apply (divergenceFreeSpace P κ D.m₀).add_mem
  · exact joinedPairField_mem P M D hT τ hτ hτT B primary hprimary hc hm ht κ (i+1) (by omega) t Ξ hΞ hF hdet
  · exact (divergenceFreeSpace P κ D.m₀).smul_mem (κ^(i+1))
      (joinedMeanPullbackField_mem P M D hT τ hτ hτT B primary hprimary hmean A κ D.m₀ (i+1) t)

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal finite packet and its genuine time derivative are actual cylinder fields. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion EulerFiniteGrades

def rawTimeDerivative (T : ℝ) (raw : VectorField) : VectorField := fun z =>
  derivWithin (fun t => raw (t,z.2)) (Icc (0 : ℝ) T) z.1

variable {P T : ℝ} [Fact (0 < P)]

def Field.timeDerivativeField {raw raw_t : VectorField} (G : Field P T raw) (hT : 0 < T)
    (H : Field P T raw_t) (ht : TimeDerivative hT.le G H) :
    Field P T (rawTimeDerivative T raw) :=
  H.congr (fun t x θ => (G.raw_hasDerivWithinAt hT.le H ht t x θ).derivWithin
    ((uniqueDiffOn_Icc hT) _ t.property))

theorem Field.timeDerivativeField_time {raw raw_t : VectorField} (G : Field P T raw) (hT : 0 < T)
    (H : Field P T raw_t) (ht : TimeDerivative hT.le G H) :
    TimeDerivative hT.le G (G.timeDerivativeField hT H ht) := ht

namespace ProfileRegularity

variable {N : ℕ} {a : ℕ → Profile} {support : Set Space}
  (hT : 0 < T) (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))

def velocityGradeField (i : ℕ) : Field P T (assembledVelocity N a i) :=
  Field.assembleFamily N (fun j => (a j).high+(a j).mean) (fun j => (a j).corrector)
    (fun j hj => (G j hj).high.add (G j hj).mean) (fun j hj => (G j hj).corrector) i

def velocityTimeCoefficients : ℕ → VectorField :=
  assemble N (fun i => rawTimeDerivative T ((a i).high+(a i).mean))
    (fun i => rawTimeDerivative T (a i).corrector)

def velocityGradeDerivativeField (i : ℕ) : Field P T (velocityTimeCoefficients (T := T) (N := N) (a := a) i) :=
  Field.assembleFamily N (fun j => rawTimeDerivative T ((a j).high+(a j).mean))
    (fun j => rawTimeDerivative T (a j).corrector)
    (fun j hj => ((G j hj).high.add (G j hj).mean).timeDerivativeField hT
      ((G j hj).highDerivative.add (G j hj).meanDerivative)
      ((G j hj).high_time.add (G j hj).mean_time))
    (fun j hj => (G j hj).corrector.timeDerivativeField hT (G j hj).correctorDerivative
      (G j hj).corrector_time) i

theorem velocityGrade_time (i : ℕ) :
    TimeDerivative hT.le (velocityGradeField hT G i) (velocityGradeDerivativeField hT G i) :=
  TimeDerivative.assembleFamily N _ _ _ _ _ _ _ _
    (fun j hj => ((G j hj).high_time.add (G j hj).mean_time))
    (fun j hj => (G j hj).corrector_time) i

def velocityField (κ : ℝ) : Field P T (fieldSum (N+1) κ (assembledVelocity N a)) :=
  Field.evaluateFamily (N+1) κ _ (velocityGradeField hT G)

def velocityDerivativeField (κ : ℝ) :
    Field P T (fieldSum (N+1) κ (velocityTimeCoefficients (T := T) (N := N) (a := a))) :=
  Field.evaluateFamily (N+1) κ _ (velocityGradeDerivativeField hT G)

theorem velocityField_time (κ : ℝ) :
    TimeDerivative hT.le (velocityField hT G κ) (velocityDerivativeField hT G κ) :=
  TimeDerivative.evaluateFamily (N+1) κ _ _ _ _ (velocityGrade_time hT G)

end ProfileRegularity
end EulerPacketCylinderField
end
end EulerChunkUnit


