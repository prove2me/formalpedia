-- Prove2me | Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T04:12:03.109481+00:00
-- url     : https://prove2.me/theorems/55687918-0786-5c45-8ebb-74736e5ab9ec
-- title:
--   Cut GCore GTRRot Cut
-- statement:
--   Definitions and structural lemmas for Cut GCore GTRRot Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRotCut.lean

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
def zc (k r : ℕ) (φ : ℝ) : Q.Mx k r :=
  B2.embWb k r (Complex.exp ((φ : ℂ) * Complex.I) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
def dOne (k : ℕ) (φ : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.diagonal fun j => if j = Fin.last k then 1 else Complex.exp ((φ : ℂ) * Complex.I)
def dTwo (k : ℕ) (φ : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.diagonal fun j => if j = 0 then Complex.exp ((φ : ℂ) * Complex.I) else 1
def hL (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (φ : ℝ) : Q.Mx k r :=
  B2.embWb k r (TheSec.gA k (wbPart k r z) (Tz k r z) * dOne k φ * (TheSec.gA k (wbPart k r z) (Tz k r z))⁻¹)
def hR (k r : ℕ) (z' : Fin (2 * r + k + 1) → ℂ) (φ : ℝ) : Q.Mx k r :=
  B2.embWb k r ((TheSec.gB k (wbPart k r z') (Tz k r z'))⁻¹ * dTwo k φ * TheSec.gB k (wbPart k r z') (Tz k r z'))
def rotM {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ)
    (π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp)) (π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)) (E : M.Ty P → (Wq →L[ℂ] Wp))
    (φ : ℝ) (ρ ρ' : M.Ty P) : ℂ :=
  inner ℂ (B.hsVec (E ρ)) (B.hsVec ((π (hL P.k P.r z φ)).comp ((E ρ').comp (π' (hR P.k P.r z' φ)))))
def GTRRotK : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
    [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq)
    (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'))),
    GTHyp P Bs X d → Bs.μsec = TheSec.theSection P.k P.r Bs.z Bs.z' →
    ∀ e : M.Ty P → ℂ → (Wq →L[ℂ] Wp), IsFrameB P Bs e → KapF P Bs d e → (∀ ρ (ζ ζ' : ℂ), e ρ ζ = e ρ ζ') →
    ∀ (Rt : Module.End ℂ (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')) (s : ℤ),
      (∀ (f : M.Ty P → ℂ) (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'), Rt ((d.κ f).1 Φ) = (d.κ f).1 (Rt Φ)) →
      (∀ (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'), ∀ x ∈ Q.DomR P.k P.r Bs.z Bs.z',
        (Rt Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 =
          (∑ a : Fin (Q.mdim P.k P.r (Fin.last P.r)),
            Q.EH P.k P.r (Q.posL P.k P.r (Fin.last P.r) a) (Q.posL P.k P.r (Fin.last P.r) a)
              ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1) x.2) +
            ((s : ℂ)) • (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2) →
      ∀ ρ : M.Ty P, ∃ m : ℤ, ∀ Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π',
        trR P Bs e (Rt Φ) ρ = fnZ P (fun w => w) * dzQ P (trR P Bs e Φ ρ) -
          fnZ P (fun w => star w) * dzbQ P (trR P Bs e Φ ρ) + ((m : ℂ)) • trR P Bs e Φ ρ
def GTRRCentre : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (Wp Wq : Type) [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
    [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] (π : Q.Mx k r → (Wp →L[ℂ] Wp)) (π' : Q.Mx k r → (Wq →L[ℂ] Wq))
    (Φ : Q.RadSp k r z z' π π'), ∀ x ∈ Q.DomR k r z z',
      HasDerivAt (fun φ : ℝ => (Φ : Q.Fn k r (Wq →L[ℂ] Wp)) x.1 (x.2 * zc k r φ))
        (Complex.I • ∑ a : Fin (Q.mdim k r (Fin.last r)),
          Q.EH k r (Q.posL k r (Fin.last r) a) (Q.posL k r (Fin.last r) a) ((Φ : Q.Fn k r (Wq →L[ℂ] Wp)) x.1) x.2) 0
def GTRRSec : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → inWb k r z → inWb k r z' → 0 < Tz k r z → 0 < Tz k r z' →
    (∀ φ : ℝ, hL k r z φ ∈ UWset k r z ∧ hR k r z' φ ∈ UWset k r z') ∧
    (hL k r z 0 = 1 ∧ hR k r z' 0 = 1 ∧ hL k r z (2 * Real.pi) = 1 ∧ hR k r z' (2 * Real.pi) = 1) ∧
    (∀ φ ψ : ℝ, hL k r z (φ + ψ) = hL k r z φ * hL k r z ψ ∧ hR k r z' (φ + ψ) = hR k r z' φ * hR k r z' ψ) ∧
    (∀ φ : ℝ, ∀ g ∈ UWset k r z', zc k r φ * g = g * zc k r φ) ∧
    ∀ ζ : ℂ, Tz k r z * Tz k r z' < Complex.normSq ζ → ∀ φ : ℝ,
      NF.muZ k r (TheSec.theSection k r z z') ζ * zc k r φ =
        hL k r z φ * NF.muZ k r (TheSec.theSection k r z z') (ζ * Complex.exp ((φ : ℂ) * Complex.I)) * hR k r z' φ ∧
      ∀ c : Fin r → ℂ, c ∈ OmX r → (c, NF.muZ k r (TheSec.theSection k r z z') ζ * zc k r φ) ∈ Q.DomR k r z z'
def GTRRODE : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Mf : ℝ → Matrix ι ι ℂ) (Bm : Matrix ι ι ℂ),
    Mf 0 = 1 → (∀ φ ψ : ℝ, Mf (φ + ψ) = Mf φ * Mf ψ) → Mf (2 * Real.pi) = 1 →
    (∀ i j, HasDerivAt (fun φ => Mf φ i j) (Bm i j) 0) → (∀ i j, i ≠ j → Bm i j = 0) →
    ∃ n : ι → ℤ, ∀ (φ : ℝ) (i j : ι), Mf φ i j = if i = j then Complex.exp ((n i : ℂ) * (φ : ℂ) * Complex.I) else 0
def GTRRWirt : Prop :=
  ∀ (r : ℕ) (u : MA.E r → ℂ) (x : MA.E r), DifferentiableAt ℝ u x →
    HasDerivAt (fun φ : ℝ => u (x.1, x.2 * Complex.exp ((φ : ℂ) * Complex.I)))
      (Complex.I * (x.2 * MA.wirt M.vz u x - star x.2 * MA.wirt M.vzb u x)) 0
def GTRRMat : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
    [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq)
    (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'))),
    GTHyp P Bs X d → Bs.μsec = TheSec.theSection P.k P.r Bs.z Bs.z' →
    ∀ e : M.Ty P → ℂ → (Wq →L[ℂ] Wp), IsFrameB P Bs e → KapF P Bs d e → (∀ ρ (ζ ζ' : ℂ), e ρ ζ = e ρ ζ') →
    ∀ (Rt : Module.End ℂ (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')) (s : ℤ),
      (∀ (f : M.Ty P → ℂ) (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'), Rt ((d.κ f).1 Φ) = (d.κ f).1 (Rt Φ)) →
      (∀ (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'), ∀ x ∈ Q.DomR P.k P.r Bs.z Bs.z',
        (Rt Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 =
          (∑ a : Fin (Q.mdim P.k P.r (Fin.last P.r)),
            Q.EH P.k P.r (Q.posL P.k P.r (Fin.last P.r) a) (Q.posL P.k P.r (Fin.last P.r) a)
              ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1) x.2) +
            ((s : ℂ)) • (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2) →
      ∃ n : M.Ty P → ℤ, ∀ (φ : ℝ) (ρ ρ' : M.Ty P),
        rotM P Bs.z Bs.z' Bs.π Bs.π' (fun σ => e σ 0) φ ρ ρ' =
          if ρ = ρ' then Complex.exp ((n ρ : ℂ) * (φ : ℂ) * Complex.I) else 0
def GTRRMatFrom : Prop := GTRRCentre → GTRRSec → GTRRODE → GTRRMat
def GTRRFin : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
    [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq),
    Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π' → 2 ≤ P.k → Bs.μsec = TheSec.theSection P.k P.r Bs.z Bs.z' →
    ∀ e : M.Ty P → ℂ → (Wq →L[ℂ] Wp), IsFrameB P Bs e → (∀ ρ (ζ ζ' : ℂ), e ρ ζ = e ρ ζ') →
    ∀ n : M.Ty P → ℤ, (∀ (φ : ℝ) (ρ ρ' : M.Ty P),
        rotM P Bs.z Bs.z' Bs.π Bs.π' (fun σ => e σ 0) φ ρ ρ' =
          if ρ = ρ' then Complex.exp ((n ρ : ℂ) * (φ : ℂ) * Complex.I) else 0) →
    ∀ (Rt : Module.End ℂ (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')) (s : ℤ),
      (∀ (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'), ∀ x ∈ Q.DomR P.k P.r Bs.z Bs.z',
        (Rt Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 =
          (∑ a : Fin (Q.mdim P.k P.r (Fin.last P.r)),
            Q.EH P.k P.r (Q.posL P.k P.r (Fin.last P.r) a) (Q.posL P.k P.r (Fin.last P.r) a)
              ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1) x.2) +
            ((s : ℂ)) • (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2) →
      ∀ (ρ : M.Ty P) (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'),
        trR P Bs e (Rt Φ) ρ = fnZ P (fun w => w) * dzQ P (trR P Bs e Φ ρ) -
          fnZ P (fun w => star w) * dzbQ P (trR P Bs e Φ ρ) + (((n ρ + s : ℤ) : ℂ)) • trR P Bs e Φ ρ
def GTRRFinFrom : Prop := GTRRCentre → GTRRSec → GTRRWirt → GTRRFin
def GTCRefTraceOfCutK : Prop :=
  GTRMove → GTRConst → GTRTopNF → GTRTopAct → GTRRotK → GTRInt → GTRTrans → GTCReal → GTCRefTrace
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


