-- Prove2me | Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:50:07.044808+00:00
-- url     : https://prove2.me/theorems/516c7c80-fb3e-410e-820d-fbae8679677f
-- title:
--   Aux UOf First Theorem Place Bound
-- statement:
--   Definitions and structural lemmas for Aux UOf First Theorem Place Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AuxUOfFirstTheoremPlaceBound.lean

import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
def PIvS (j : ℕ) (I : X.ColCh j) (i0 : X.Pl → ℕ) (v : X.Pl) : MvPolynomial (X.ZA j) (MvPolynomial (X.FrI j) ℤ) :=
  ∏ s : Fin (X.G.P.n' v), ∏ c ∈ range (X.nuv v (j + 1) s 1).toNat,
    (p : MvPolynomial (X.ZA j) (MvPolynomial (X.FrI j) ℤ)) ^ (X.colExp j I i0 v s c) * X.colFac j I v s c
def LowAtI (j : ℕ) (v : X.Pl) (i : ℕ) (g : ℝ) : Prop :=
  ∀ U : MvPowerSeries (X.EA j ⊕ X.EA j) Y.Kc, IntR Y.Oc (inParamK p Y.Kc U) →
    ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
      Y.geC (MvPolynomial.coeff n (applyD (PIvS X j I (fun _ => i) v)
        (X.ThZA Y.Kc j (MvPowerSeries.map (algebraMap (K0 p) Y.Kc) (expS p (-Y.PhAt j v)) * U)))) g
variable {X Y}
variable (X Y)
def PlacewiseLowerBoundEvenShift (D : Formalism.BasicNotions.D7) : Prop :=
  admitted D X Y → ∀ v, ∀ j < X.mm, Y.LowAt j v (X.gv v (j + 1) - X.alEven v)
def RestBU (D : Formalism.BasicNotions.D7) : Prop :=
  admitted D X Y → ∀ v, ∀ j < X.mm, ∀ i ∈ Icc 1 X.G.P.r, LowAtI X Y j v i (X.gv v (j + 1))
def EntryBoundOfHypotheses (D : Formalism.BasicNotions.D7) : Prop := admitted D X Y → VolumeRatio₂ D X Y
def RestPlaces (D : Formalism.BasicNotions.D7) : Prop :=
  admitted D X Y → ∀ j < X.mm, ∀ (i0 : X.Pl → ℕ) (gP : X.Pl → ℚ), (∀ v, LowAtI X Y j v (i0 v) (gP v)) →
    EntB X Y j i0 (∑ v, (gP v : ℝ))
variable {X Y}
end Formalism.MainNotions.FormalGroupSystem.Pf


