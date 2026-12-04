-- Prove2me | Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:06:19.381191+00:00
-- url     : https://prove2.me/theorems/5b57597b-1244-53ee-b25e-2dda77ed87d7
-- title:
--   Cut JABdd SSn
-- statement:
--   Definitions and structural lemmas for Cut JABdd SSn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddSSn.lean

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open scoped ComplexConjugate Matrix
noncomputable section
section model
variable (P : M.Par)
def phR : (DQ P).R := (∏ i, (DQ P).x (M.vcb i)) * ∏ i, (DQ P).inv ((DQ P).x (M.vc i))
def phRb : (DQ P).R := (∏ i, (DQ P).x (M.vc i)) * ∏ i, (DQ P).inv ((DQ P).x (M.vcb i))
def ssnB (l : ℕ) (ρ π : M.Ty P) : (DQ P).R :=
  if M.Up P l π ρ then algebraMap ℂ (DQ P).R ((Real.sqrt (M.Nrm P l π) : ℝ) : ℂ) * phR P else 0
def ssnV (l : ℕ) (ρ π : M.Ty P) (q : Qp P.r P.TT) : ℂ :=
  if M.Up P l π ρ then ((Real.sqrt (M.Nrm P l π) : ℝ) : ℂ) * ((∏ i, conj (q.1.1 i)) * ∏ i, (q.1.1 i)⁻¹) else 0
end model
section group
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
abbrev Coef (S : C.HidaSetting E Wp Wq) (v : Fin S.f) : Type :=
  B.Mat S.G.k S.G.r → ((Wq (S.pl v) →L[ℂ] Wp (S.pl v)) →L[ℂ] (Wq (S.pl v) →L[ℂ] Wp (S.pl v)))
def EqvC (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (c : Coef S v) : Prop :=
  ∀ p, (T v).base.inSS p → ∀ g ∈ B.GV S.G.k S.G.r, ∀ X : Wq (S.pl v) →L[ℂ] Wp (S.pl v),
    c g (((T v).base.π (Matrix.of p.1.1)).comp (X.comp ((T v).base.π' (Matrix.of p.2.1)⁻¹))) =
      ((T v).base.π (Matrix.of p.1.1)).comp ((c (B.sgs p g) X).comp ((T v).base.π' (Matrix.of p.2.1)⁻¹))
def CoefBd (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (c : Coef S v) (Bg : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ Cb : ℝ, ∀ u w : List (B.Mat S.G.k S.G.r),
    (∀ X ∈ u, B.unitLie S.G.k S.G.r X) → (∀ X ∈ w, B.unitLie S.G.k S.G.r X) → u.length + w.length ≤ m →
    ∀ g ∈ B.GV S.G.k S.G.r, ε ≤ GfP S T v g → ‖B.dLR u w c g‖ ≤ Cb * B.gN g ^ (Bg * m)
def FibMat (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (c : Coef S v)
    (V : M.Ty (D.parOf S v) → M.Ty (D.parOf S v) → Qp (D.parOf S v).r (D.parOf S v).TT → ℂ) : Prop :=
  ∀ (q : MA.E (D.parOf S v).r) (hq : q ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT) (ρ π : M.Ty (D.parOf S v)),
    inner ℂ (B.hsVec (e ρ q.2)) (B.hsVec (c (B.gq (T v).base q) (e π q.2))) = V ρ π ⟨q, hq⟩
def RealC (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (Bg : ℝ) (c ca : Coef S v)
    (V : M.Ty (D.parOf S v) → M.Ty (D.parOf S v) → Qp (D.parOf S v).r (D.parOf S v).TT → ℂ) : Prop :=
  (∀ x A B', B.hsInner (c x A) B' = B.hsInner A (ca x B')) ∧
    B.CkOn ⊤ (B.GPos (T v).base) c ∧ B.CkOn ⊤ (B.GPos (T v).base) ca ∧
    EqvC S T v c ∧ EqvC S T v ca ∧ CoefBd S T v c Bg ∧ CoefBd S T v ca Bg ∧ FibMat S T v e c V
end group
def SSnRealiser : Prop :=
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
      IsGaugeQQ S T v e →
      ∀ l ∈ Finset.Icc 1 ((D.parOf S v).k - 1), ∃ c ca : Coef S v,
        RealC S T v e (Cb * ((S.G.r : ℝ) + 1)) c ca (ssnV (D.parOf S v) l)
section datum
variable (k r : ℕ)
def wbP (v : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ :=
  fun i => if r ≤ i.val ∧ i.val ≤ r + k then v i else 0
def prWv (z v : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ :=
  wbP k r v + (Formalism.QuantumDeterminants.herm (Formalism.QuantumDeterminants.Hpk k r) (wbP k r v) z / (Formalism.QuantumDeterminants.Tz k r z : ℂ)) • z
def unitH (v : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ :=
  (((Real.sqrt (Formalism.QuantumDeterminants.herm (Formalism.QuantumDeterminants.Hpk k r) v v).re)⁻¹ : ℝ) : ℂ) • v
def nu0 (z z' : Fin (2 * r + k + 1) → ℂ) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (ζ : ℂ) :
    Fin (2 * r + k + 1) → ℂ :=
  unitH k r (prWv k r z (NF.muZ k r μsec ζ *ᵥ z'))
def nu0' (z z' : Fin (2 * r + k + 1) → ℂ) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (ζ : ℂ) :
    Fin (2 * r + k + 1) → ℂ :=
  unitH k r (prWv k r z' ((NF.muZ k r μsec ζ)⁻¹ *ᵥ z))
def io0 (z z' : Fin (2 * r + k + 1) → ℂ) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (ζ : ℂ) : B.Mat k r :=
  Matrix.of fun i j =>
    (NF.muZ k r μsec ζ *ᵥ (prWv k r z' (Pi.single j 1) -
      Formalism.QuantumDeterminants.herm (Formalism.QuantumDeterminants.Hpk k r) (prWv k r z' (Pi.single j 1)) (nu0' k r z z' μsec ζ) • nu0' k r z z' μsec ζ)) i
def phD {r : ℕ} (c : Fin r → ℂ) : ℂ := (∏ i, c i) / ((‖∏ i, c i‖ : ℝ) : ℂ)
end datum
section datumLeaves
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def FnBd {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (S : C.HidaSetting E Wp Wq)
    (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))) (v : Fin S.f)
    (φ : B.Mat S.G.k S.G.r → F) (Bg : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ Cb : ℝ, ∀ u w : List (B.Mat S.G.k S.G.r),
    (∀ X ∈ u, B.unitLie S.G.k S.G.r X) → (∀ X ∈ w, B.unitLie S.G.k S.G.r X) → u.length + w.length ≤ m →
    ∀ g ∈ B.GV S.G.k S.G.r, ε ≤ GfP S T v g → ‖B.dLR u w φ g‖ ≤ Cb * B.gN g ^ (Bg * m)
def IsDatum (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (Bg : ℝ) (ν ν' : B.Mat S.G.k S.G.r → (Fin (2 * S.G.r + S.G.k + 1) → ℂ))
    (ι : B.Mat S.G.k S.G.r → B.Mat S.G.k S.G.r) : Prop :=
  B.CkOn ⊤ (B.GPos (T v).base) ν ∧ B.CkOn ⊤ (B.GPos (T v).base) ν' ∧ B.CkOn ⊤ (B.GPos (T v).base) ι ∧
  (∀ p, (T v).base.inSS p → ∀ g ∈ B.GPos (T v).base,
    ν g = Matrix.of p.1.1 *ᵥ ν (B.sgs p g) ∧ ν' g = Matrix.of p.2.1 *ᵥ ν' (B.sgs p g) ∧
      ι g = Matrix.of p.1.1 * ι (B.sgs p g) * (Matrix.of p.2.1)⁻¹) ∧
  FnBd S T v ν Bg ∧ FnBd S T v ν' Bg ∧ FnBd S T v ι Bg ∧
  ∀ q ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT,
    ν (B.gq (T v).base q) = phD q.1 • nu0 S.G.k S.G.r (T v).base.z (T v).base.z' (T v).base.μsec q.2 ∧
    ν' (B.gq (T v).base q) = conj (phD q.1) • nu0' S.G.k S.G.r (T v).base.z (T v).base.z' (T v).base.μsec q.2 ∧
    ι (B.gq (T v).base q) = io0 S.G.k S.G.r (T v).base.z (T v).base.z' (T v).base.μsec q.2
def IsFibreMap (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (v : Fin S.f) (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (l : ℕ)
    (Φ Φa : (Fin (2 * S.G.r + S.G.k + 1) → ℂ) → (Fin (2 * S.G.r + S.G.k + 1) → ℂ) → B.Mat S.G.k S.G.r →
      ((Wq (S.pl v) →L[ℂ] Wp (S.pl v)) →L[ℂ] (Wq (S.pl v) →L[ℂ] Wp (S.pl v)))) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × B.Mat S.G.k S.G.r =>
      Φ x.1 x.2.1 x.2.2) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × (Fin (2 * S.G.r + S.G.k + 1) → ℂ) × B.Mat S.G.k S.G.r =>
      Φa x.1 x.2.1 x.2.2) ∧
  (∀ a a' ι A B', B.hsInner (Φ a a' ι A) B' = B.hsInner A (Φa a a' ι B')) ∧
  (∀ h ∈ Formalism.QuantumDeterminants.UWset S.G.k S.G.r (T v).base.z, ∀ h' ∈ Formalism.QuantumDeterminants.UWset S.G.k S.G.r (T v).base.z', ∀ a a' ι X,
    Φ (h *ᵥ a) (h' *ᵥ a') (h * ι * h'⁻¹) (((T v).base.π h).comp (X.comp ((T v).base.π' h'⁻¹))) =
      ((T v).base.π h).comp ((Φ a a' ι X).comp ((T v).base.π' h'⁻¹)) ∧
    Φa (h *ᵥ a) (h' *ᵥ a') (h * ι * h'⁻¹) (((T v).base.π h).comp (X.comp ((T v).base.π' h'⁻¹))) =
      ((T v).base.π h).comp ((Φa a a' ι X).comp ((T v).base.π' h'⁻¹))) ∧
  ∀ (q : MA.E (D.parOf S v).r) (hq : q ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT) (ρ π : M.Ty (D.parOf S v)),
    inner ℂ (B.hsVec (e ρ q.2))
      (B.hsVec (Φ (phD q.1 • nu0 S.G.k S.G.r (T v).base.z (T v).base.z' (T v).base.μsec q.2)
        (conj (phD q.1) • nu0' S.G.k S.G.r (T v).base.z (T v).base.z' (T v).base.μsec q.2)
        (io0 S.G.k S.G.r (T v).base.z (T v).base.z' (T v).base.μsec q.2) (e π q.2))) =
      ssnV (D.parOf S v) l ρ π ⟨q, hq⟩
end datumLeaves
def SSnGeom : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ Cc Cb : ℝ, K ≤ Cc → K ≤ Cb → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Wp Wq : InfinitePlace E → Type)
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
    [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
    [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
    (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (χ : ℝ → ℝ)
    (ν' : Fin S.f → Fin (2 * S.G.r + S.G.k + 1) → ℂ) (m₀ : Fin S.f → B.Mat S.G.k S.G.r)
    (top : ∀ v : Fin S.f, (B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) → List C.Letter → C.LPt → C.LPt → ℂ)
    (A₀ : ℝ),
    BuiltOW Cc S T f χ ν' m₀ top A₀ → ∀ v, ∃ (a a' : B.Mat S.G.k S.G.r → (Fin (2 * S.G.r + S.G.k + 1) → ℂ))
      (ι : B.Mat S.G.k S.G.r → B.Mat S.G.k S.G.r), IsDatum S T v (Cb * ((S.G.r : ℝ) + 1)) a a' ι
def SSnRep : Prop :=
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
      ∀ l ∈ Finset.Icc 1 ((D.parOf S v).k - 1), ∃ Φ Φa, IsFibreMap S T v e l Φ Φa
def SSnAssemble : Prop := SSnGeom → SSnRep → SSnRealiser
section star
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
end star
def RealToBdd : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Wp Wq : InfinitePlace E → Type)
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
    [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
    [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
    (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))) (v : Fin S.f),
    Q.IsPlace (D.parOf S v) (T v).base.z (T v).base.z' (T v).base.π (T v).base.π' →
    ∀ (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (Cb : ℝ) (c ca : Coef S v)
      (V : M.Ty (D.parOf S v) → M.Ty (D.parOf S v) → Qp (D.parOf S v).r (D.parOf S v).TT → ℂ)
      (b : A (D.parOf S v) (DQ (D.parOf S v))),
      IsFrame S T v e → RealC S T v e (Cb * ((S.G.r : ℝ) + 1)) c ca V →
      (∀ ρ π, ∃ β : (DQ (D.parOf S v)).R, b ρ π = (DQ (D.parOf S v)).fnP β (cjD (D.parOf S v) β) ∧
        ∀ q, evD (D.parOf S v) q β = V ρ π q) →
      BddReal S T v e Cb b
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn


