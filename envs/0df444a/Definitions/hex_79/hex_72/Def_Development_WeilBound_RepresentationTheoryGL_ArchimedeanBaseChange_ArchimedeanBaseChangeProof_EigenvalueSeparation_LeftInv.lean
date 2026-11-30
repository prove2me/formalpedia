-- Prove2me | Definitions.hex_79.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:54:17.637145+00:00
-- url     : https://prove2.me/theorems/79725e66-893a-5d4c-b6c1-cc77eb45ac16
-- title:
--   Left Inv
-- statement:
--   Definitions and structural lemmas for Left Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/LeftInv.lean

import Definitions.hex_50.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
namespace PositivityTheory.Rg.BcB.E
open PositivityTheory.Rg.BcB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
abbrev H (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) : Type := GA E a × GA E b
def ratH (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) : Subgroup (H E a b) :=
  ((ratGL E a).prodMap (ratGL E b)).range
abbrev borelH (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) : MeasurableSpace (H E a b) := borel _
attribute [local instance] borelH
structure Dom (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) where
  μ : Measure (H E a b)
  haar : μ.IsMulLeftInvariant ∧ μ.IsMulRightInvariant ∧ μ.IsOpenPosMeasure ∧ IsLocallyFiniteMeasure μ
  F : Set (H E a b)
  fd : IsFundamentalDomain (ratH E a b) F μ
def Dom.ν (D : Dom E a b) : Measure (H E a b) := D.μ.restrict D.F
def IsTestH (φ : H E a b → ℂ) : Prop := Continuous φ ∧ HasCompactSupport φ
def IsTestM {ι : Type} (Φ : Matrix ι ι (H E a b → ℂ)) : Prop := ∀ i j, IsTestH (Φ i j)
def conv {ι : Type} [Fintype ι] (μ : Measure (H E a b)) (Φ : Matrix ι ι (H E a b → ℂ)) (f : ι → H E a b → ℂ) :
    ι → H E a b → ℂ :=
  fun i x => ∑ j, ∫ y, Φ i j y * f j (x * y) ∂μ
def kerH (φ : H E a b → ℂ) (x y : H E a b) : ℂ := ∑ᶠ γ : ratH E a b, φ (x⁻¹ * (γ : H E a b) * y)
def kerM {ι : Type} (Φ : Matrix ι ι (H E a b → ℂ)) (x y : H E a b) : Matrix ι ι ℂ := fun i j => kerH (Φ i j) x y
abbrev Hs {ι : Type} (D : Dom E a b) : Type := PiLp 2 fun _ : ι => Lp ℂ 2 D.ν
def IsROp {ι : Type} [Fintype ι] (D : Dom E a b) (Φ : Matrix ι ι (H E a b → ℂ)) (T : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) :
    Prop :=
  ∀ f i, (T f i : H E a b → ℂ) =ᵐ[D.ν] fun x => ∑ j, ∫ y, kerH (Φ i j) x y * (f j : H E a b → ℂ) y ∂D.ν
def adjM {ι : Type} (Φ : Matrix ι ι (H E a b → ℂ)) : Matrix ι ι (H E a b → ℂ) :=
  fun i j y => starRingEnd ℂ (Φ j i y⁻¹)
def mulM {ι : Type} [Fintype ι] (μ : Measure (H E a b)) (Φ₁ Φ₂ : Matrix ι ι (H E a b → ℂ)) : Matrix ι ι (H E a b → ℂ) :=
  fun i j y => ∑ k, ∫ z, Φ₁ i k z * Φ₂ k j (z⁻¹ * y) ∂μ
def redSize {n : ℕ} (g : GA E n) : ℝ := ⨅ γ : GL (Fin n) E, logSize (ratGL E n γ * g)
def wt (x : H E a b) : ℝ := 1 + redSize x.1 + redSize x.2
def LeftInv {ι : Type} (f : ι → H E a b → ℂ) : Prop := ∀ i (γ : ratH E a b) x, f i ((γ : H E a b) * x) = f i x
def WL2 {ι : Type} [Fintype ι] (D : Dom E a b) (M : ℕ) (f : ι → H E a b → ℂ) : Prop :=
  ∀ i, ∫⁻ x, ENNReal.ofReal (wt x ^ (-(2 * M : ℤ))) * ‖f i x‖ₑ ^ 2 ∂D.ν < ⊤
end PositivityTheory.Rg.BcB.E
end


