-- Prove2me | Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T09:12:46.235494+00:00
-- url     : https://prove2.me/theorems/468c588f-c61a-5a91-8487-2a6b1250912d
-- title:
--   Mean Defs
-- statement:
--   Definitions and structural lemmas for Mean Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/MeanDefs.lean

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_a1.hex_e9.Def_Formalism_PolynomialDimension_DigitClassSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Dat
variable (X : Dat) (K : Cst)
def ua : ℕ := ⌊X.ar + X.ar / (X.k * X.Y)⌋₊
def lb : ℕ := ⌈X.bl⌉₊
def ub : ℕ := ⌊X.bu⌋₊
def Wa (τ : ℕ) : Finset ℕ := Finset.Icc (X.a + τ) (X.ua + τ)
def Wb (τ : ℕ) : Finset ℕ := Finset.Icc (X.lb + τ) (X.ub + τ)
def WaP : Finset ℕ := Finset.Icc X.a (X.ua + X.Jn K + X.ccl)
def WbP : Finset ℕ := Finset.Icc X.lb (X.ub + X.Jn K + X.ccl)
end Dat
def meanN {ι : Type} [Fintype ι] [DecidableEq ι] (Sa Sb : Finset ℕ) (f : (ι → ℕ) → (ι → ℕ) → ℝ) : ℝ :=
  (∑ A ∈ Fintype.piFinset (fun _ : ι => Sa), ∑ B ∈ Fintype.piFinset (fun _ : ι => Sb), f A B) /
    ((Sa.card : ℝ) ^ Fintype.card ι * (Sb.card : ℝ) ^ Fintype.card ι)
def RestDims : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (m : ℕ), 1 ≤ m → ∀ (TT : Finset (Fin n')) (A B : TT → ℕ),
    dimHH (m := m) R.Kf TT (ex A) (ex B) = ∏ s, Formalism.CountingSumsFrames.dimPol m (A s) * Formalism.CountingSumsFrames.dimPol m (B s) ∧
    dimV R.Kf (flatW m A B) = ∏ s, Formalism.CountingSumsFrames.dimHar m (A s) (B s)
def KeyIneq (K : Cst) (X : Dat) (R : RS X.p X.n') : Prop :=
  ∀ A ∈ Fintype.piFinset (fun _ : X.TT => X.WaP K), ∀ B ∈ Fintype.piFinset (fun _ : X.TT => X.WbP K),
    ∑ j ∈ Fintype.piFinset (fun _ : X.TT => Finset.range (X.Jn K + 1)),
        X.kF K R (fun s => A s - j s) (fun s => B s - j s) *
          dL R (flatW X.m (fun s => A s - j s) (fun s => B s - j s)) ≤
      X.kx K R A B * ((dimHH (m := X.m) R.Kf X.TT (ex A) (ex B) : ℝ) / gaussianNumber (X.p ^ X.n') (X.m + 1))
def Avg (K : Cst) (X : Dat) (R : RS X.p X.n') (τ : ℕ) : Prop :=
  meanN (X.Wa τ) (X.Wb τ) (X.kF K R) ≤ 2 * meanN (X.WaP K) (X.WbP K) (X.kx K R)
def MeanX (K : Cst) (X : Dat) (R : RS X.p X.n') : Prop :=
  meanN (X.WaP K) (X.WbP K) (X.kx K R) ≤ (K.CA + K.Cs) * X.N * X.N₁ / X.Y
def MidMean (D : Formalism.BasicNotions.D7) (K : Cst) (F : Dat → Prop) : Prop :=
  K.admitted D → ∀ X : Dat, F X → ∀ R : RS X.p X.n',
    meanKap X.TT X.m X.Y X.ar X.bl X.bu (X.kText K R) ≤ K.Cmean * X.TT.card * X.N₁ / X.Y
end Formalism.MainNotions.flipOneThree.Pf
end


