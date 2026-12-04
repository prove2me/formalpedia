-- Prove2me | Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:23.442759+00:00
-- url     : https://prove2.me/theorems/32676d4b-5089-5c2b-a4a8-b0991321c228
-- title:
--   Radial Identity Of Quadratic
-- statement:
--   Definitions and structural lemmas for Radial Identity Of Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialIdentityOfQuadratic.lean

import Definitions.hex_0b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentOfAB
import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_ec.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_inv
import Theorems.hex_a7.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_cbi
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
section Q
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def RDRadIdPropQ (D : B.RealPlaceData k r Wp Wq) (Θ : Fin 4 → B.DiffOp k r Wp Wq) : Prop :=
  ∀ (s : ℂ) (F : B.Mat k r → (Wq →L[ℂ] Wp)), NiceAll D F → ∀ q ∈ JF.QDom k r D.z D.z',
    s • B.JF D (wvG D.z D.z' s F) (B.gq D q) =
      B.JF D (B.opAdj (Θ 0) (wvG D.z D.z' s (B.opApply (Θ 1) F))) (B.gq D q) -
        B.JF D (B.opAdj (Θ 2) (wvG D.z D.z' s (B.opApply (Θ 3) F))) (B.gq D q)
end Q
def RDIdentABQ : Prop :=
  RDHyp fun k r Wp Wq _ _ _ _ _ _ D =>
    ∃ Θ : Fin 4 → B.DiffOp k r Wp Wq, RDOpsProp D Θ ∧ RDRadIdPropQ D Θ
section LinQ
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
end LinQ
section Alg
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
def StarCoords (L : R.LevelData A r) : Prop :=
  ∀ l, star (L.p l) = -L.pb l ∧ star (L.pb l) = -L.p l ∧ star (L.c l) = L.cb l ∧ star (L.cb l) = L.c l ∧
    star (L.ci l) = L.cbi l ∧ star (L.cbi l) = L.ci l
def coordOps (L : R.LevelData A r) (l : Fin r) : Set A := {L.p l, L.pb l, L.c l, L.ci l, L.cb l, L.cbi l}
def StartCoord (L : R.LevelData A r) (st : Fr.Start A) : Prop :=
  ∀ (Y : ℂ) (a b : Fin 2) (l : Fin r), ∀ x ∈ coordOps L l, Commute (st.QQ Y a b) x
def WaveAtSite (L : R.LevelData A r) (st : Fr.Start A) (l₀ : Fin r) (s : ℂ) (f fi : A) : Prop :=
  IsWave f fi ∧ Commute f (L.c l₀) ∧ Commute f (L.ci l₀) ∧ Commute f (L.cb l₀) ∧ Commute f (L.cbi l₀) ∧
    L.p l₀ * f = f * L.p l₀ + algebraMap ℂ A s * f * L.c l₀ ∧
    L.pb l₀ * f = f * L.pb l₀ - algebraMap ℂ A (starRingEnd ℂ s) * f * L.cb l₀ ∧
    (∀ l, l ≠ l₀ → ∀ x ∈ coordOps L l, Commute f x) ∧ (∀ x ∈ Fr.zfns L, Commute f x) ∧
    ∀ (Y : ℂ) (a b : Fin 2), Commute f (st.QQ Y a b)
def RhR (L : R.LevelData A r) (st : Fr.Start A) (Y : ℂ) : A :=
  L.Drb * (st.QQ Y 1 0 * L.Ar Y + st.QQ Y 1 1 * L.Br Y)
def RhvR (L : R.LevelData A r) (st : Fr.Start A) (Y : ℂ) : A :=
  L.Dr * (st.QQ Y 0 1 * L.Avr Y + st.QQ Y 1 1 * L.Bvr Y)
def GiR (L : R.LevelData A r) : A := L.Dri * L.Drbi * L.GGi
def thR (L : R.LevelData A r) (st : Fr.Start A) (Y : ℂ) : Fin 4 → A :=
  ![L.Ahatv (Y + 1), GiR L * st.xi Y * RhR L st Y, GiR L * st.xi (Y + 1) * RhvR L st (Y + 1), L.Ahat Y]
end Alg
def RDCollapse : Prop :=
  ∀ (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (r : ℕ) (hr : 0 < r) (L : R.LevelData A r) (st : Fr.Start A) (s Y : ℂ) (f fi : A),
    StarCoords L → WaveAtSite L st ⟨0, hr⟩ s f fi → star Y = Y →
    star (L.Avr (Y + 1)) * f * L.Br Y - star (L.Bvr (Y + 1)) * f * L.Ar Y = algebraMap ℂ A s * f
def RadialGaugeAdjointRelation : Prop :=
  ∀ (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (r : ℕ) (L : R.LevelData A r) (st : Fr.Start A) (Y : ℂ),
    Fr.IsStarLevel L → StarCoords L → Fr.IsLevelStart L st → star Y = Y → Y ∈ st.inv → Y + 1 ∈ st.inv →
    star (st.xi Y * L.GGi * st.QQ Y 1 0) = st.xi (Y + 1) * L.GGi * st.QQ (Y + 1) 0 1
def RDRearr : Prop :=
  ∀ (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (r : ℕ) (hr : 0 < r) (L : R.LevelData A r) (st : Fr.Start A) (s Y : ℂ) (f fi : A),
    StarCoords L → Fr.IsStarLevel L → Fr.IsLevelStart L st → StartCoord L st → WaveAtSite L st ⟨0, hr⟩ s f fi →
    star Y = Y → Y ∈ st.inv → Y + 1 ∈ st.inv →
    star (st.xi Y * L.GGi * st.QQ Y 1 0) = st.xi (Y + 1) * L.GGi * st.QQ (Y + 1) 0 1 →
    star (thR L st Y 0) * f * thR L st Y 1 - star (thR L st Y 2) * f * thR L st Y 3 =
      star (L.Avr (Y + 1)) * f * L.Br Y - star (L.Bvr (Y + 1)) * f * L.Ar Y
def RDRadIdAlg : Prop :=
  ∀ (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (r : ℕ) (hr : 0 < r) (L : R.LevelData A r) (st : Fr.Start A) (s Y : ℂ) (f fi : A),
    StarCoords L → Fr.IsStarLevel L → Fr.IsLevelStart L st → StartCoord L st → WaveAtSite L st ⟨0, hr⟩ s f fi →
    star Y = Y → Y ∈ st.inv → Y + 1 ∈ st.inv →
    star (thR L st Y 0) * f * thR L st Y 1 - star (thR L st Y 2) * f * thR L st Y 3 = algebraMap ℂ A s * f
def RDStartCoord : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ), IsData P z z' π π' X μ L st l0 → StartCoord L st
def RDWaveRad : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ) (hr : 0 < P.r) (s : ℂ), IsData P z z' π π' X μ L st l0 →
    ∀ Wv Wv' : Module.End ℂ (RadSp P.k P.r z z' π π'),
      multiplicationOperator Wv (fun c _ => fsv s (c ⟨0, hr⟩)) → multiplicationOperator Wv' (fun c _ => fsv (-s) (c ⟨0, hr⟩)) →
      WaveAtSite L st ⟨0, hr⟩ s (mkP Wv Wv') (mkP Wv' Wv)
def RDResRad : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ), IsData P z z' π π' X μ L st l0 →
    ∀ J ∈ Q.FFl P.k P.r z z' π π' 0 (JF.Om P.k P.r z z'), ∃ Φ : RadSp P.k P.r z z' π π',
      ∀ x ∈ DomR P.k P.r z z', (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 = resG P.k P.r (Fin.last P.r) J x.1 x.2
def RDWaveFF : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ) (hr : 0 < P.r) (s : ℂ), IsData P z z' π π' X μ L st l0 →
    ∀ J ∈ Q.FFl P.k P.r z z' π π' 0 (JF.Om P.k P.r z z'),
      wvG z z' s J ∈ Q.FFl P.k P.r z z' π π' 0 (JF.Om P.k P.r z z') ∧
      ∀ x ∈ DomR P.k P.r z z',
        resG P.k P.r (Fin.last P.r) (wvG z z' s J) x.1 x.2 = fsv s (x.1 ⟨0, hr⟩) • resG P.k P.r (Fin.last P.r) J x.1 x.2
def RDOpFF : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (Θ : B.DiffOp k r Wp Wq), B.SmoothCoef (B.GPos D) Θ → B.Commutes D (B.GPos D) Θ →
    ∀ J ∈ Q.FFl k r D.z D.z' D.π D.π' 0 (JF.Om k r D.z D.z'),
      B.opApply Θ J ∈ Q.FFl k r D.z D.z' D.π D.π' 0 (JF.Om k r D.z D.z') ∧
      B.opAdj Θ J ∈ Q.FFl k r D.z D.z' D.π D.π' 0 (JF.Om k r D.z D.z')
def RDGqRes : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq), ∀ q ∈ JF.QDom k r D.z D.z', ∃ x ∈ DomR k r D.z D.z', ∃ w : ℂ, w ≠ 0 ∧
    ∀ J ∈ Q.FFl k r D.z D.z' D.π D.π' 0 (JF.Om k r D.z D.z'),
      resG k r (Fin.last r) J x.1 x.2 = w • J (B.gq D q)
section Spec
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
def RDSpec (L : R.LevelData (Pr (RadSp k r z z' π π')) r) (st : Fr.Start (Pr (RadSp k r z z' π π'))) (Y : ℂ)
    (Θ : Fin 4 → B.DiffOp k r Wp Wq) : Prop :=
  ∀ (j : Fin 4) (J : B.Mat k r → (Wq →L[ℂ] Wp)), J ∈ Q.FFl k r z z' π π' 0 (JF.Om k r z z') →
    ∀ Φ : RadSp k r z z' π π',
      (∀ x ∈ DomR k r z z', (Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2 = resG k r (Fin.last r) J x.1 x.2) →
      ∀ x ∈ DomR k r z z',
        resG k r (Fin.last r) (B.opApply (Θ j) J) x.1 x.2 =
            ((thR L st Y j).1 Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2 ∧
          resG k r (Fin.last r) (B.opAdj (Θ j) J) x.1 x.2 =
            ((thR L st Y j).2.unop Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2
end Spec
section Grp
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def RDGrpIdProp (D : B.RealPlaceData k r Wp Wq) (Θ : Fin 4 → B.DiffOp k r Wp Wq) : Prop :=
  ∀ (s : ℂ) (J : B.Mat k r → (Wq →L[ℂ] Wp)), J ∈ Q.FFl k r D.z D.z' D.π D.π' 0 (JF.Om k r D.z D.z') →
    ∀ q ∈ JF.QDom k r D.z D.z',
      s • wvG D.z D.z' s J (B.gq D q) =
        B.opAdj (Θ 0) (wvG D.z D.z' s (B.opApply (Θ 1) J)) (B.gq D q) -
          B.opAdj (Θ 2) (wvG D.z D.z' s (B.opApply (Θ 3) J)) (B.gq D q)
end Grp
def RDIdentSpec : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ) (D : B.RealPlaceData P.k P.r Wp Wq), IsData P z z' π π' X μ L st l0 → 1 ≤ l0 → l0 ≤ P.k → D.z = z → D.z' = z' → D.π = π → D.π' = π' → 0 < P.r →
    ∃ (Y : ℂ) (Θ : Fin 4 → B.DiffOp P.k P.r Wp Wq), star Y = Y ∧ Y ∈ st.inv ∧ Y + 1 ∈ st.inv ∧
      RDOpsProp D Θ ∧ RDSpec L st Y Θ
def RDRadIdOfSpec : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ) (D : B.RealPlaceData P.k P.r Wp Wq), IsData P z z' π π' X μ L st l0 → 1 ≤ l0 → l0 ≤ P.k → D.z = z → D.z' = z' → D.π = π → D.π' = π' → 0 < P.r →
    ∀ (Y : ℂ) (Θ : Fin 4 → B.DiffOp P.k P.r Wp Wq), star Y = Y → Y ∈ st.inv → Y + 1 ∈ st.inv →
      RDOpsProp D Θ → RDSpec L st Y Θ → RDRadIdPropQ D Θ
def RDGrpIdOfSpec : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ) (D : B.RealPlaceData P.k P.r Wp Wq), IsData P z z' π π' X μ L st l0 → 1 ≤ l0 → l0 ≤ P.k → D.z = z → D.z' = z' → D.π = π → D.π' = π' → 0 < P.r →
    ∀ (Y : ℂ) (Θ : Fin 4 → B.DiffOp P.k P.r Wp Wq), star Y = Y → Y ∈ st.inv → Y + 1 ∈ st.inv →
      RDOpsProp D Θ → RDSpec L st Y Θ → RDGrpIdProp D Θ
def RDJNice : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)), NiceAll D F →
    B.JF D F ∈ Q.FFl k r D.z D.z' D.π D.π' 0 (JF.Om k r D.z D.z') ∧ B.CkOn ⊤ (JF.Om k r D.z D.z') (B.JF D F)
def RDWaveJ : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (s : ℂ) (H : B.Mat k r → (Wq →L[ℂ] Wp)), NiceAll D H →
    ∀ g ∈ JF.Om k r D.z D.z', B.JF D (wvG D.z D.z' s H) g = wvG D.z D.z' s (B.JF D H) g
def RDOpLocal : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (Θ : B.DiffOp k r Wp Wq) (f₁ f₂ : B.Mat k r → (Wq →L[ℂ] Wp)),
    (∀ g ∈ JF.Om k r D.z D.z', f₁ g = f₂ g) →
    ∀ g ∈ JF.Om k r D.z D.z', B.opApply Θ f₁ g = B.opApply Θ f₂ g ∧ B.opAdj Θ f₁ g = B.opAdj Θ f₂ g
end Formalism.FourierDecayAlt.P.CutSE


