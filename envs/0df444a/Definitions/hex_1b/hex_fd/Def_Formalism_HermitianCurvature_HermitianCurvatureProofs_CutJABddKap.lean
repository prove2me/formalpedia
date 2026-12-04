-- Prove2me | Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T19:11:49.164452+00:00
-- url     : https://prove2.me/theorems/1bfdcbcd-d8e9-547a-ac50-3b0081f4d958
-- title:
--   Cut JABdd Kap
-- statement:
--   Definitions and structural lemmas for Cut JABdd Kap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddKap.lean

import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
open Formalism.QuantumDeterminants
open scoped ComplexConjugate Matrix
section gen
variable (P : M.Par)
end gen
section defs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
def KapBigCell (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (κ : M.Ty (D.parOf S v) → ℂ)
    (c : B.Mat S.G.k S.G.r → ((Wq (S.pl v) →L[ℂ] Wp (S.pl v)) →L[ℂ] (Wq (S.pl v) →L[ℂ] Wp (S.pl v)))) : Prop :=
  ∀ x ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT, ∀ ρ (A : Wq (S.pl v) →L[ℂ] Wp (S.pl v)),
    inner ℂ (B.hsVec (e ρ x.2)) (B.hsVec (c (B.gq (T v).base x) A)) = κ ρ * inner ℂ (B.hsVec (e ρ x.2)) (B.hsVec A)
end defs
section fibre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
abbrev FMap (S : C.HidaSetting E Wp Wq) (v : Fin S.f) : Type :=
  (Fin (2 * S.G.r + S.G.k + 1) → ℂ) → (Fin (2 * S.G.r + S.G.k + 1) → ℂ) → B.Mat S.G.k S.G.r →
    ((Wq (S.pl v) →L[ℂ] Wp (S.pl v)) →L[ℂ] (Wq (S.pl v) →L[ℂ] Wp (S.pl v)))
def FibreMapOK (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (Φ Φa : FMap S v) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × B.Mat S.G.k S.G.r =>
      Φ x.1 x.2.1 x.2.2) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × B.Mat S.G.k S.G.r =>
      Φa x.1 x.2.1 x.2.2) ∧
  (∀ a a' ι A B', B.hsInner (Φ a a' ι A) B' = B.hsInner A (Φa a a' ι B')) ∧
  (∀ h ∈ Formalism.QuantumDeterminants.UWset S.G.k S.G.r (T v).base.z, ∀ h' ∈ Formalism.QuantumDeterminants.UWset S.G.k S.G.r (T v).base.z', ∀ a a' ι X,
    Φ (h *ᵥ a) (h' *ᵥ a') (h * ι * h'⁻¹) (((T v).base.π h).comp (X.comp ((T v).base.π' h'⁻¹))) =
      ((T v).base.π h).comp ((Φ a a' ι X).comp ((T v).base.π' h'⁻¹)) ∧
    Φa (h *ᵥ a) (h' *ᵥ a') (h * ι * h'⁻¹) (((T v).base.π h).comp (X.comp ((T v).base.π' h'⁻¹))) =
      ((T v).base.π h).comp ((Φa a a' ι X).comp ((T v).base.π' h'⁻¹)))
def KapFibre (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (κ : M.Ty (D.parOf S v) → ℂ)
    (Φ : FMap S v) : Prop :=
  ∀ x ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT, ∀ ρ (A : Wq (S.pl v) →L[ℂ] Wp (S.pl v)),
    inner ℂ (B.hsVec (e ρ x.2))
      (B.hsVec (Φ (SSn.phD x.1 • SSn.nu0 S.G.k S.G.r (T v).base.z (T v).base.z' (T v).base.μsec x.2)
        (conj (SSn.phD x.1) • SSn.nu0' S.G.k S.G.r (T v).base.z (T v).base.z' (T v).base.μsec x.2)
        (SSn.io0 S.G.k S.G.r (T v).base.z (T v).base.z' (T v).base.μsec x.2) A)) =
      κ ρ * inner ℂ (B.hsVec (e ρ x.2)) (B.hsVec A)
def KapRealC (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (Bg : ℝ) (κ : M.Ty (D.parOf S v) → ℂ)
    (c ca : SSn.Coef S v) : Prop :=
  (∀ x A B', B.hsInner (c x A) B' = B.hsInner A (ca x B')) ∧
    B.CkOn ⊤ (B.GPos (T v).base) c ∧ B.CkOn ⊤ (B.GPos (T v).base) ca ∧
    SSn.EqvC S T v c ∧ SSn.EqvC S T v ca ∧ SSn.CoefBd S T v c Bg ∧ SSn.CoefBd S T v ca Bg ∧ KapBigCell S T v e κ c
end fibre
def KapRealiser : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ Cc Cb : ℝ, K ≤ Cc → K ≤ Cb → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Wp Wq : InfinitePlace E → Type)
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
    [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
    [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
    (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (χ : ℝ → ℝ)
    (ν' : Fin S.f → Fin (2 * S.G.r + S.G.k + 1) → ℂ) (m₀ : Fin S.f → B.Mat S.G.k S.G.r)
    (top : ∀ v : Fin S.f, (B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) → List C.Letter → C.LPt → C.LPt → ℂ)
    (A₀ : ℝ),
    BuiltOW Cc S T f χ ν' m₀ top A₀ →
    ∀ v (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))), IsFrame S T v e → IsGauge S T v e →
      IsGaugeQQ S T v e → ∀ κ : M.Ty (D.parOf S v) → ℂ, ∃ c ca : SSn.Coef S v,
        KapRealC S T v e (Cb * ((S.G.r : ℝ) + 1)) κ c ca
def KapRep : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ Cc : ℝ, K ≤ Cc → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Wp Wq : InfinitePlace E → Type)
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
    [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
    [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
    (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (χ : ℝ → ℝ)
    (ν' : Fin S.f → Fin (2 * S.G.r + S.G.k + 1) → ℂ) (m₀ : Fin S.f → B.Mat S.G.k S.G.r)
    (top : ∀ v : Fin S.f, (B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) → List C.Letter → C.LPt → C.LPt → ℂ)
    (A₀ : ℝ),
    BuiltOW Cc S T f χ ν' m₀ top A₀ →
    ∀ v (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))), IsFrame S T v e → IsGauge S T v e →
      IsGaugeQQ S T v e → ∀ κ : M.Ty (D.parOf S v) → ℂ, ∃ Φ Φa : FMap S v, FibreMapOK S T v Φ Φa ∧ KapFibre S T v e κ Φ
def DatumCompose : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Wp Wq : InfinitePlace E → Type)
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
    [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
    [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
    (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))) (v : Fin S.f)
    (Bg : ℝ) (a a' : B.Mat S.G.k S.G.r → (Fin (2 * S.G.r + S.G.k + 1) → ℂ)) (ι : B.Mat S.G.k S.G.r → B.Mat S.G.k S.G.r)
    (Φ Φa : FMap S v),
    0 ≤ Bg → SSn.IsDatum S T v Bg a a' ι → FibreMapOK S T v Φ Φa →
    ∃ c ca : SSn.Coef S v, (∀ x A B', B.hsInner (c x A) B' = B.hsInner A (ca x B')) ∧
      B.CkOn ⊤ (B.GPos (T v).base) c ∧ B.CkOn ⊤ (B.GPos (T v).base) ca ∧
      SSn.EqvC S T v c ∧ SSn.EqvC S T v ca ∧ SSn.CoefBd S T v c Bg ∧ SSn.CoefBd S T v ca Bg ∧
      ∀ g ∈ B.GPos (T v).base, c g = Φ (a g) (a' g) (ι g)
section compose
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Classical in

def datumCoef (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (Φ : FMap S v) (a a' : B.Mat S.G.k S.G.r → (Fin (2 * S.G.r + S.G.k + 1) → ℂ))
    (ι : B.Mat S.G.k S.G.r → B.Mat S.G.k S.G.r) : SSn.Coef S v :=
  fun g => if g ∈ B.GPos (T v).base then Φ (a g) (a' g) (ι g) else 0
variable (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
  (v : Fin S.f) (a a' : B.Mat S.G.k S.G.r → (Fin (2 * S.G.r + S.G.k + 1) → ℂ))
  (ι : B.Mat S.G.k S.G.r → B.Mat S.G.k S.G.r)
end compose
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def DatumBd : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Wp Wq : InfinitePlace E → Type)
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
    [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
    [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
    (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))) (v : Fin S.f)
    (Bg : ℝ) (a a' : B.Mat S.G.k S.G.r → (Fin (2 * S.G.r + S.G.k + 1) → ℂ)) (ι : B.Mat S.G.k S.G.r → B.Mat S.G.k S.G.r)
    (Ψ : FMap S v),
    0 ≤ Bg → SSn.IsDatum S T v Bg a a' ι →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × B.Mat S.G.k S.G.r =>
        Ψ x.1 x.2.1 x.2.2) →
    SSn.CoefBd S T v (datumCoef S T v Ψ a a' ι) Bg
def TypeProj : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ Cc : ℝ, K ≤ Cc → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Wp Wq : InfinitePlace E → Type)
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
    [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
    [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
    (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (χ : ℝ → ℝ)
    (ν' : Fin S.f → Fin (2 * S.G.r + S.G.k + 1) → ℂ) (m₀ : Fin S.f → B.Mat S.G.k S.G.r)
    (top : ∀ v : Fin S.f, (B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) → List C.Letter → C.LPt → C.LPt → ℂ)
    (A₀ : ℝ),
    BuiltOW Cc S T f χ ν' m₀ top A₀ →
    ∀ v (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))), IsFrame S T v e → IsGauge S T v e →
      IsGaugeQQ S T v e →
      ∃ Pr : M.Ty (D.parOf S v) → (Fin (2 * S.G.r + S.G.k + 1) → ℂ) →
          ((Wq (S.pl v) →L[ℂ] Wp (S.pl v)) →L[ℂ] (Wq (S.pl v) →L[ℂ] Wp (S.pl v))),
        (∀ σ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Pr σ)) ∧
        (∀ σ a A B', B.hsInner (Pr σ a A) B' = B.hsInner A (Pr σ a B')) ∧
        (∀ σ, ∀ h ∈ Formalism.QuantumDeterminants.UWset S.G.k S.G.r (T v).base.z, ∀ h' ∈ Formalism.QuantumDeterminants.UWset S.G.k S.G.r (T v).base.z', ∀ a X,
          Pr σ (h *ᵥ a) (((T v).base.π h).comp (X.comp ((T v).base.π' h'⁻¹))) =
            ((T v).base.π h).comp ((Pr σ a X).comp ((T v).base.π' h'⁻¹))) ∧
        ∀ x ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT, ∀ σ ρ,
          Pr σ (SSn.phD x.1 • SSn.nu0 S.G.k S.G.r (T v).base.z (T v).base.z' (T v).base.μsec x.2) (e ρ x.2) =
            if σ = ρ then e ρ x.2 else 0
section tp
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end tp
end Formalism.FourierDecayAlt.P.CutMP.JA


