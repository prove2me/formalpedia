-- Prove2me | Definitions.hex_3d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorBoundaryPotentialsExist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorBoundaryPotentialsExist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:06:34.067966+00:00
-- url     : https://prove2.me/theorems/3d33a2f0-09fc-5b34-860a-74d3f7608f25
-- title:
--   Divisor Boundary Potentials Exist
-- statement:
--   Definitions and structural lemmas for Divisor Boundary Potentials Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorBoundaryPotentialsExist.lean

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_62.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundaryPotentialSnc
import Definitions.hex_01.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorPotentialIsSNCBoundary
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CurvInterp
namespace GlobalTheory.DivSec
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {σ : F →+* ℂ} {m : ℕ} {C : Fin m → Closeds Y.X}
  {n : Fin m → Pts Y σ → ℝ} (hn : ∀ i, IsDivNorm (Y.an σ) (C i) (n i))
def compPot (i : Fin m) : LocPot (Pts Y σ) where
  U := (divPot hn).U
  isOpen_U := (divPot hn).isOpen_U
  mem_U := (divPot hn).mem_U
  φ y z := eqF hn i y z / 2
def compSec (i : Fin m) (y z : Pts Y σ) : ℂ := ev Y.str σ (eqV hn i y).1 (eqT hn i y) z
end GlobalTheory.DivSec
namespace GlobalTheory.DivSec
end GlobalTheory.DivSec


