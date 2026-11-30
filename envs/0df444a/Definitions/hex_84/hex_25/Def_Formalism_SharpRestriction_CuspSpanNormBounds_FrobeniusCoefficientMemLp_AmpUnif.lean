-- Prove2me | Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:08:39.514345+00:00
-- url     : https://prove2.me/theorems/84257bfc-c1fa-4c76-9e42-67c24d17b5e6
-- title:
--   Amp Unif
-- statement:
--   Definitions and structural lemmas for Amp Unif, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpUnif.lean

import Definitions.hex_58.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LemmaJ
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
namespace Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
def AmpUnif : Prop :=
  ∀ Cg cb Cu cT CT C0 C1 : ℝ, ∃ Ca : ℝ, 0 ≤ Ca ∧ ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D), AmpIsBessel D large₂ C' Cl Cg cb Cu cT CT C0 0 C1 Ca
def AmpOrbU : Prop :=
  ∀ Cg cb Cu cT CT C0 : ℝ, ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D), AmpOrb D large₂ C' Cl Cg cb Cu cT CT C0 0
def OrbEq (D : D7) {τ : D.what₂.Tau} {w w' : D.what₂.Word} {θ : ℝ} {W : LocW D.R.k D.R.rS}
    {lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ} {A : LocS W} (hW : GoodW D τ w w' θ W) (hA : GoodS D lam' A)
    (hT : 0 < Tr D w) (hT' : 0 < Tr D w')
    (f : MatKR D.R.k D.R.rS →
      ((toBessel D τ w w' θ W lam' A hW hA hT hT').Wq →L[ℂ] (toBessel D τ w w' θ W lam' A hW hA hT hT').Wp)) : Prop :=
  ∀ γ : MatKR D.R.k D.R.rS, γ ∈ UH (Hpk D.R.k D.R.rS) → 0 < Gf D.R.k D.R.rS W.z W.z' γ →
    Formalism.FourierDecayAlt.C2.IsMonomial (Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS W.z W.z' γ) →
    IsRelStab (toBessel D τ w w' θ W lam' A hW hA hT hT') γ →
    ∀ (μR νR : Measure (Mt D.R.k D.R.rS)) (ν : Measure (PairSp D.R.k D.R.rS)),
      IsHaarOn (RStab D.R.k D.R.rS γ) μR →
      IsOrbQuot (toBessel D τ w w' θ W lam' A hW hA hT hT') γ μR ν →
      IsQuotMeas W.μG (μR.map (fun x => fun i j => (γ⁻¹ * Matrix.of x * γ) i j)) νR →
      A.J νR γ = OrbInt (toBessel D τ w w' θ W lam' A hW hA hT hT') f γ ν
def BigCellEq : Prop :=
  ∀ (D : D7) (τ : D.what₂.Tau) (w w' : D.what₂.Word) (θ : ℝ) (W : LocW D.R.k D.R.rS) (hW : GoodW D τ w w' θ W)
    (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W) (hA : GoodS D lam' A) (hT : 0 < Tr D w) (hT' : 0 < Tr D w')
    (f : MatKR D.R.k D.R.rS →
      ((toBessel D τ w w' θ W lam' A hW hA hT hT').Wq →L[ℂ] (toBessel D τ w w' θ W lam' A hW hA hT hT').Wp)),
    OrbEq D hW hA hT hT' f →
    ∀ μsec, IsSection D.R.k D.R.rS W.z W.z' μsec →
      jNorm2 (toBessel D τ w w' θ W lam' A hW hA hT hT') f μsec = MMv D w w' A μsec
def RootCmp : Prop :=
  ∀ (D : D7) (τ : D.what₂.Tau) (w w' : D.what₂.Word) (θ : ℝ) (W : LocW D.R.k D.R.rS) (hW : GoodW D τ w w' θ W)
    (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W) (hA : GoodS D lam' A) (hT : 0 < Tr D w) (hT' : 0 < Tr D w')
    (γ : MatKR D.R.k D.R.rS) (p : Point ℂ (D.R.rS + 1)), RelPt D W.z W.z' γ p →
    ∀ (θ' : ℝ), 0 < θ' → ∀ νR : Measure (Mt D.R.k D.R.rS), RMeas D W γ θ' νR →
      ∃ (g₀ : MatKR D.R.k D.R.rS) (μR νR₀ : Measure (Mt D.R.k D.R.rS)) (ν : Measure (PairSp D.R.k D.R.rS)),
        IsPtRepO (toBessel D τ w w' θ W lam' A hW hA hT hT') p g₀ ∧
        0 < Gf D.R.k D.R.rS W.z W.z' g₀ ∧ Formalism.FourierDecayAlt.C2.IsMonomial (Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS W.z W.z' g₀) ∧
        IsRelStab (toBessel D τ w w' θ W lam' A hW hA hT hT') g₀ ∧
        IsRootMeas (toBessel D τ w w' θ W lam' A hW hA hT hT') p g₀ μR ∧
        IsHaarOn (RStab D.R.k D.R.rS g₀) μR ∧ IsOrbQuot (toBessel D τ w w' θ W lam' A hW hA hT hT') g₀ μR ν ∧
        IsQuotMeas W.μG (μR.map (fun x => fun i j => (g₀⁻¹ * Matrix.of x * g₀) i j)) νR₀ ∧
        ENNReal.ofReal (hsNormSq (A.J νR γ)) ≤ ENNReal.ofReal (θ' ^ (-(2 : ℤ))) * ENNReal.ofReal (hsNormSq (A.J νR₀ g₀))
def AmpNZ : Prop :=
  ∀ Cg cb Cu cT CT C0 : ℝ, ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl → ∀ (D : D7) (large₂ : SizeData₂ D),
    Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 →
    ∀ τ w w', HypTT D w w' → ∀ θ (W : LocW D.R.k D.R.rS), GoodW D τ w w' θ W →
    ∀ (A : LocS W), GoodS D (lamD D τ) A → 0 < Tr D w → 0 < Tr D w' →
    ∀ μsec, IsSection D.R.k D.R.rS W.z W.z' μsec → MMv D w w' A μsec ≠ 0
end Formalism.MainNotions.S.Pv.LemmaJ


