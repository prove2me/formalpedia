-- Prove2me | Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:28:04.541492+00:00
-- url     : https://prove2.me/theorems/cbe8e78a-1a60-5844-a5af-3cc9b02a6f75
-- title:
--   NEq RZero Mul XPow
-- statement:
--   Definitions and structural lemmas for NEq RZero Mul XPow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
section Ranks
variable (D)
end Ranks
section Point
variable (L : SizeData₂ D)
end Point
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
def Den : ℝ := (D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) * large₂ L ^ 2 +
    (D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + large₂ L)
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
structure Large (x eps C : ℝ) : Prop where
  x100 : 100 ≤ x
  X8 : 8 * x ≤ Real.exp (x ^ (eps / 3))
  b4 : 4 ≤ Real.exp (x ^ eps)
  Xb : x ^ (C + 2) * Real.exp (x ^ (eps / 3)) ≤ Real.exp (x ^ eps)
  c48 : 48 * C ≤ x ^ ((1 : ℝ) / 2)
  lg : (C + 3) ^ 2 * (1 + Real.log x) ^ 2 ≤ x ^ eps
  ex : x ^ (20 * C + 40) * Real.exp (20 * x ^ (eps / 4)) ≤ Real.exp (x ^ (eps / 3))
  xK : 10 ^ 8 * (C + 1) ^ 3 ≤ x
variable {D : D7} (L : SizeData₂ D)
section Facts
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Facts
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Facts
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Facts
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
def cB (l : ℕ) : Prop := ¬ SplitK D l ∧ ((l : ℝ) < lA L ∧ 4 * D.host.Lw < ordH D l)
def cC (l : ℕ) : Prop := ¬ SplitK D l ∧ ¬ ((l : ℝ) < lA L ∧ 4 * D.host.Lw < ordH D l) ∧ lA L ≤ l
def cD (l : ℕ) : Prop := ¬ SplitK D l ∧ ¬ ((l : ℝ) < lA L ∧ 4 * D.host.Lw < ordH D l) ∧ (l : ℝ) < lA L
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end


