-- Prove2me | Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:09:36.236056+00:00
-- url     : https://prove2.me/theorems/b4d04c71-7650-551f-9c7f-7564a5308156
-- title:
--   SBridge
-- statement:
--   Definitions and structural lemmas for SBridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SBridge.lean

import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Formalism.MainNotions.S.Bridge
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
def orbSqO {k r : ℕ} (L : LocBessel k r) (F : Mx k r → (L.Wq →L[ℂ] L.Wp)) (γ : Point ℂ (r + 1)) : ℝ≥0∞ :=
  ⨆ (g : Mx k r) (μR : Measure (Mt k r)) (ν : Measure (PairSp k r))
    (_ : IsPtRepO L γ g ∧ IsRelStab L g ∧ IsRootMeas L γ g μR ∧ IsOrbQuot L g μR ν),
    ENNReal.ofReal (hsNormSq (OrbInt L F g ν))
def kaS (D : D7) : ℝ := D.host.ka / gg D
section
variable (D : D7) (large₂ : SizeData₂ D)
def AmpIsBessel (C' Cl Cg cb Cu cT CT C0 Cn C1 C : ℝ) : Prop :=
  Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 →
  ∀ τ w w', HypTT D w w' → ∀ θ, normWin D large₂ C1 θ → ∀ (W : LocW D.R.k D.R.rS) (hW : GoodW D τ w w' θ W)
    (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (_ : l1dist lam' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3)
    (A : LocS W) (hA : GoodS D lam' A) (hT : 0 < Tr D w) (hT' : 0 < Tr D w'),
    ∃ (f : Mx D.R.k D.R.rS →
        ((toBessel D τ w w' θ W lam' A hW hA hT hT').Wq →L[ℂ] (toBessel D τ w w' θ W lam' A hW hA hT hT').Wp))
      (K : ℝ), 0 < K ∧ IsKFinCoefH (toBessel D τ w w' θ W lam' A hW hA hT hT').σ f ∧
      (∀ μsec, IsSection D.R.k D.R.rS W.z W.z' μsec →
        jNorm2 (toBessel D τ w w' θ W lam' A hW hA hT hT') f μsec ≠ 0 ∧
        ENNReal.ofReal K * jNorm2 (toBessel D τ w w' θ W lam' A hW hA hT hT') f μsec ≤ MMv D w w' A μsec) ∧
      ∀ γ p, RelPt D W.z W.z' γ p → ∀ θ', normWin D large₂ C1 θ' → ∀ νR, RMeas D W γ θ' νR →
        ENNReal.ofReal (hsNormSq (A.J νR γ)) ≤
          ENNReal.ofReal (K * large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 2)) *
            orbSqO (toBessel D τ w w' θ W lam' A hW hA hT hT') f p
def FrameChange (Ch Cs Cn Cf : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (f : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)) (ka b : ℝ),
    Real.exp 1 ≤ b → 0 < ka → ka ≤ b ^ Ch → ka⁻¹ ≤ b ^ Ch → L.c = ((2 * ka : ℝ) : ℂ) → L.κN ≠ ⊤ →
    L.ε = epsSH D.R → 0 < L.κN →
    StdHyp Ch Cs D.R.k D.R.rS L.ε lam0 L.u L.u' (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') ka b →
    l1dist L.lam lam0 ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 →
    IsKFinCoefH L.σ f →
    ∃ (L₁ : LocBessel D.R.k D.R.rS) (f₁ : Mx D.R.k D.R.rS → (L₁.Wq →L[ℂ] L₁.Wp)),
      L₁.ε = L.ε ∧ L₁.lam = L.lam ∧ L₁.u = L.u ∧ L₁.u' = L.u' ∧ L₁.c = cOfDpsi ((1 : ℝ) : ℂ) ∧ 0 < L₁.κN ∧ L₁.κN ≠ ⊤ ∧
      Tz D.R.k D.R.rS L₁.z = Tz D.R.k D.R.rS L.z * ka ^ (2 * D.R.rS) ∧
      Tz D.R.k D.R.rS L₁.z' = Tz D.R.k D.R.rS L.z' * ka ^ (2 * D.R.rS) ∧
      IsKFinCoefH L₁.σ f₁ ∧
      ∀ μsec, IsSection D.R.k D.R.rS L.z L.z' μsec → ∃ μsec₁, IsSection D.R.k D.R.rS L₁.z L₁.z' μsec₁ ∧
        ∃ K₁ : ℝ, 0 < K₁ ∧
        jNorm2 L₁ f₁ μsec₁ ≤ ENNReal.ofReal K₁ * jNorm2 L f μsec ∧
        (jNorm2 L f μsec ≠ 0 → jNorm2 L₁ f₁ μsec₁ ≠ 0) ∧
        ∀ p : Point ℂ (D.R.rS + 1), Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') p ≠ 0 →
          ∃ p₁ : Point ℂ (D.R.rS + 1), Gpt (Tz D.R.k D.R.rS L₁.z) (Tz D.R.k D.R.rS L₁.z') p₁ ≠ 0 ∧
            max 1 (1 / Gpt (Tz D.R.k D.R.rS L₁.z) (Tz D.R.k D.R.rS L₁.z') p₁) ≤
              b ^ (Cf * (D.R.m : ℝ) ^ 2) * max 1 (1 / Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') p) ∧
            ENNReal.ofReal (K₁ * ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') p) * orbSqO L f p ≤
              ENNReal.ofReal (b ^ (Cf * (D.R.m : ℝ) ^ 2) *
                ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L₁.z) (Tz D.R.k D.R.rS L₁.z') p₁) * orbSq L₁ f₁ p₁
def StdOfHyp (C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ : ℝ) : Prop :=
  Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 →
  ∀ τ w w', StdHyp Ch Cs D.R.k D.R.rS (epsSH D.R) (lamD D τ) (uS D w τ) (uS D w' τ) (Tr D w) (Tr D w') (kaS D)
      (large₂.sc.b ^ Cβ) ∧
    AllGaps (lamD D τ) (Cs' * D.R.k * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3)
def GfOfRelPt : Prop :=
  ∀ (z z' : Fin (2 * D.R.rS + D.R.k + 1) → ℂ) (γ : MatKR D.R.k D.R.rS) (p : Point ℂ (D.R.rS + 1)),
    RelPt D z z' γ p → Gf D.R.k D.R.rS z z' γ = Gpt (Tz D.R.k D.R.rS z) (Tz D.R.k D.R.rS z') p
end
def toBesselK (D : D7) (τ : D.what₂.Tau) (w w' : D.what₂.Word) (θ : ℝ) (W : LocW D.R.k D.R.rS)
    (lam : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W) (hW : GoodW D τ w w' θ W) (hA : GoodS D lam A)
    (hT : 0 < Tr D w) (hT' : 0 < Tr D w') : LocBessel D.R.k D.R.rS :=
  { toBessel D τ w w' θ W lam A hW hA hT hT' with c := cOfDpsi ((kaS D : ℝ) : ℂ) }
section
variable (D : D7) (large₂ : SizeData₂ D)
def MomNorm : Prop :=
  ∀ τ w w' θ (W : LocW D.R.k D.R.rS) (hW : GoodW D τ w w' θ W) (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (A : LocS W) (hA : GoodS D lam' A) (hT : 0 < Tr D w) (hT' : 0 < Tr D w'),
    ∃ (Bf : A.H → W.Wp) (P : Mx D.R.k D.R.rS) (w0 : A.H),
      IsBesselMapSm W.z (psi D.R.k D.R.rS W.z (cOfDpsi ((kaS D : ℝ) : ℂ))) A.σ W.π Bf ∧
      (∀ v ∈ smoothVecs (k := D.R.k) (r := D.R.rS) A.σ,
        l2SG W.νS (fun g => Bf (A.σ g v)) = (‖v‖₊ : ℝ≥0∞) ^ 2) ∧
      IsCayleyU D.R.k D.R.rS (epsSH D.R) P ∧
      w0 ∈ shell (toBesselK D τ w w' θ W lam' A hW hA hT hT') P 0 ∧ w0 ≠ 0 ∧
      ∀ F : (Fin (D.R.rS + 1) → ℝ) → ℝ≥0∞, Measurable F →
        ∫⁻ x, F (fun a => lA D.R.k D.R.rS W.z (Matrix.of x) a) * (‖A.Φ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2 ∂W.νS =
          l2SG W.νS A.Φ * Emom (toBesselK D τ w w' θ W lam' A hW hA hT hT') Bf W.νS w0
            (fun g => F (fun a => lA D.R.k D.R.rS W.z g a))
def MomNormR (C' Cl Cg cb Cu cT CT C0 Cn : ℝ) : Prop :=
  Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 →
  ∀ τ w w' θ (W : LocW D.R.k D.R.rS) (hW : GoodW D τ w w' θ W) (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ),
    l1dist lam' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 →
    ∀ (A : LocS W) (hA : GoodS D lam' A) (hT : 0 < Tr D w) (hT' : 0 < Tr D w'),
    ∃ (Bf : A.H → W.Wp) (P : Mx D.R.k D.R.rS) (w0 : A.H),
      IsBesselMapSm W.z (psi D.R.k D.R.rS W.z (cOfDpsi ((kaS D : ℝ) : ℂ))) A.σ W.π Bf ∧
      (∀ v ∈ smoothVecs (k := D.R.k) (r := D.R.rS) A.σ,
        l2SG W.νS (fun g => Bf (A.σ g v)) = (‖v‖₊ : ℝ≥0∞) ^ 2) ∧
      IsCayleyU D.R.k D.R.rS (epsSH D.R) P ∧
      w0 ∈ shell (toBesselK D τ w w' θ W lam' A hW hA hT hT') P 0 ∧ w0 ≠ 0 ∧
      ∀ F : (Fin (D.R.rS + 1) → ℝ) → ℝ≥0∞, Measurable F →
        ∫⁻ x, F (fun a => lA D.R.k D.R.rS W.z (Matrix.of x) a) * (‖A.Φ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2 ∂W.νS =
          l2SG W.νS A.Φ * Emom (toBesselK D τ w w' θ W lam' A hW hA hT hT') Bf W.νS w0
            (fun g => F (fun a => lA D.R.k D.R.rS W.z g a))
def BesselSchur : Prop :=
  ∀ τ w w' θ (W : LocW D.R.k D.R.rS), GoodW D τ w w' θ W → ∀ (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W),
    GoodS D lam' A → ∀ v ∈ smoothVecs (k := D.R.k) (r := D.R.rS) A.σ,
      l2SG W.νS (fun g => A.B (A.σ g v)) * (‖A.v0‖₊ : ℝ≥0∞) ^ 2 = l2SG W.νS A.Φ * (‖v‖₊ : ℝ≥0∞) ^ 2
def MuSHaar : Prop :=
  ∀ τ w w' θ (W : LocW D.R.k D.R.rS), GoodW D τ w w' θ W → IsHaarOn (Sset D.R.k D.R.rS W.z) (muS W.μW W.μN)
def RangeOfHyp (C' Cl Cg cb Cu cT CT C0 Cs Cn Cq Cq0 Cr : ℝ) : Prop :=
  Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 →
  ∀ τ w, ∃ bv : ℝ, Cs * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 ≤ bv ∧ ShapeS (uS D w τ) (lamD D τ) bv ∧
    ∀ (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (q : ℕ), l1dist lam' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 →
      (q : ℝ) ≤ Cq * (D.R.rS : ℝ) ^ 3 →
      l1dist lam' (lamD D τ) + (((2 * D.R.rS + 2) * q : ℕ) : ℝ) ≤ q0 Cq0 (2 * D.R.rS + 2) (epsSH D.R) (uS D w τ) (lamD D τ) ∧
      (((2 * D.R.rS + 2) * q + 0 : ℕ) : ℝ) ≤ bv / (Cr * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 4)
end
section
variable (D : D7) (large₂ : SizeData₂ D)
def DegStep (C' Cl Cg cb Cu cT CT C0 Cn C1 : ℝ) : Prop :=
  Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 →
  ∀ τ w w', HypTT D w w' → ∀ θ, normWin D large₂ C1 θ → ∀ W, GoodW D τ w w' θ W →
    ∀ μ, l1dist μ (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 + 1 →
    ∀ (A A' : LocS W) (i : Fin (2 * D.R.rS + D.R.k + 1)), GoodS D μ A → GoodS D (μ + Pi.single i 1) A' →
      ∃ (P : Mx D.R.k D.R.rS)
        (X : TensorDS (2 * D.R.rS + D.R.k + 1) (epsSH D.R) μ A.H (fun g => A.σ (P⁻¹ * g * P)))
        (v : A.H) (vs : X.Hs i),
        IsDS (epsSH D.R) μ (fun g => A.σ (P⁻¹ * g * P)) ∧
        (∀ v w : A.H, IsKFin (epsSH D.R) (fun g => A.σ (P⁻¹ * g * P)) v →
          IsKFin (epsSH D.R) (fun g => A.σ (P⁻¹ * g * P)) w →
          MemLp (fun g : Formalism.REAL.UJ (epsSH D.R) =>
            (frob (umat g) : ℂ) * coefOn (fun g => A.σ (P⁻¹ * g * P)) v w g) 2 (Formalism.REAL.muG (epsSH D.R))) ∧
        i ∈ X.Sm ∧ v ≠ 0 ∧ vs ≠ 0 ∧
        A'.deg / A.deg = fdegOf (Formalism.REAL.muG (epsSH D.R)) (X.σs i) vs /
          fdegOf (Formalism.REAL.muG (epsSH D.R)) (fun g => A.σ (P⁻¹ * g * P)) v
def ProdBound (C' Cl Cg cb Cu cT CT C0 Cn C : ℝ) : Prop :=
  Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 →
  ∀ τ (μ : Fin (2 * D.R.rS + D.R.k + 1) → ℝ), l1dist μ (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 + 1 →
    ∀ i, (D.R.r : ℝ) ^ (-C) ≤ ∏ s' ∈ Finset.univ.erase i, (μ i + 1 - μ s') / (μ i - μ s') ∧
      ∏ s' ∈ Finset.univ.erase i, (μ i + 1 - μ s') / (μ i - μ s') ≤ (D.R.r : ℝ) ^ C
end
end Formalism.MainNotions.S.Bridge
end


