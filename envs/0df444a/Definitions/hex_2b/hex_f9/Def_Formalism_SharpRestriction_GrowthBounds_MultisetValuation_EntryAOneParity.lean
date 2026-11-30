-- Prove2me | Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:00:43.060656+00:00
-- url     : https://prove2.me/theorems/2bf9e02d-12e4-5f34-9dee-0290446e5ff6
-- title:
--   Entry AOne Parity
-- statement:
--   Definitions and structural lemmas for Entry AOne Parity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
def ea_geR {K : Type} [Field K] (p : ℕ) (R : Subring K) (x : K) (g : ℝ) : Prop :=
  ∀ (a : ℤ) (b : ℕ), 0 < b → (a : ℝ) ≤ g * b → x ^ b * (p : K) ^ (-a) ∈ R
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
abbrev ea_K (Y : Pend X) : Type := AlgebraicClosure Y.Kc
def ea_InClassA (X : Sys p) {K' : Type} [Field K'] (R' : Subring K') (j : ℕ) (h F : MvPowerSeries (X.ZA j) K') : Prop :=
  ∃ g : ℕ → MvPowerSeries (X.ZA j) K', (∀ i, IntR R' (g i)) ∧ ∀ α : X.ZA j →₀ ℕ,
    MvPowerSeries.coeff α F = ∑ i ∈ range (α.degree + 1),
      (((p : K') ^ i)⁻¹ * MvPowerSeries.coeff α (h ^ i * g i))
def ea_RestSU (X : Sys p) (Y : Pend X) : Prop :=
  DworkLemma p → BeProp p Y.be → ∀ (v : X.Pl) (j : ℕ) (U : MvPowerSeries (X.EA j ⊕ X.EA j) Y.Kc),
    IntR Y.Oc (inParamK p Y.Kc U) →
    ∀ (K' : Type) [Field K'] [Algebra (K0 p) K'] [Algebra Y.Kc K'] [IsScalarTower (K0 p) Y.Kc K'] (R' : Subring K')
      (vp : K'), vp ^ (p ^ 2 - 1) = (p : K') → Rp p K' vp ≤ R' → (∀ x ∈ Y.Oc, algebraMap Y.Kc K' x ∈ R') →
      ∃ u : Fin (X.G.P.n' v) → K', (∀ s, u s ∈ R') ∧
        ea_InClassA X R' j (X.hhA K' j v u) (atPi vp (MvPowerSeries.map (algebraMap Y.Kc K')
          (X.ThZA Y.Kc j (MvPowerSeries.map (algebraMap (K0 p) Y.Kc) (expS p (-Y.PhAt j v)) * U))))
structure ea_Cls (X : Sys p) (j : ℕ) (v : X.Pl) (K' : Type) [Field K'] [Algebra (K0 p) K'] (R' : Subring K') (vp : K')
    (F : MvPowerSeries (X.ZA j) K') : Prop where
  vp_pow : vp ^ (p ^ 2 - 1) = (p : K')
  Rp_le : Rp p K' vp ≤ R'
  val : ∀ x : K', x ∈ R' ∨ x⁻¹ ∈ R'
  cls : ∃ u : Fin (X.G.P.n' v) → K', (∀ s, u s ∈ R') ∧ ea_InClassA X R' j (X.hhA K' j v u) (atPi vp F)
def SeriesGaussValuationFirst (X : Sys p) : Prop :=
  ∀ (v : X.Pl), ∀ j < X.mm, ∀ (K' : Type) [Field K'] [Algebra (K0 p) K'] (R' : Subring K') (vp : K')
    (F : MvPowerSeries (X.ZA j) K'), ea_Cls X j v K' R' vp F → ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
      ea_geR p R' (MvPolynomial.coeff n (applyD (X.PIv j I v) F)) (X.g0v v (j + 1))
def SeriesGaussValuationSecond (X : Sys p) : Prop :=
  ∀ (v : X.Pl), ∀ j < X.mm, ∀ (K' : Type) [Field K'] [Algebra (K0 p) K'] (R' : Subring K') (vp : K')
    (F : MvPowerSeries (X.ZA j) K'), ea_Cls X j v K' R' vp F → ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
      ea_geR p R' (MvPolynomial.coeff n (applyD (X.PIv j I v) F)) (X.gv v (j + 1) - X.alEven v)
def ea_RestKerB (X : Sys p) : Prop :=
  ∀ (v : X.Pl), ∀ j < X.mm, ∀ i ∈ Icc 1 X.G.P.r, ∀ (K' : Type) [Field K'] [Algebra (K0 p) K'] (R' : Subring K')
    (vp : K') (F : MvPowerSeries (X.ZA j) K'), ea_Cls X j v K' R' vp F → ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
      ea_geR p R' (MvPolynomial.coeff n (applyD (PIvS X j I (fun _ => i) v) F)) (X.gv v (j + 1))
end Formalism.MainNotions.FormalGroupSystem.Pf


