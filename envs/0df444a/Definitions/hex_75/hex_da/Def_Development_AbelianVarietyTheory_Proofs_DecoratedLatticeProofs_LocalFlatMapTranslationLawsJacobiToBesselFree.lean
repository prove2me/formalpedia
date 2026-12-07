-- Prove2me | Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:28:08.12522+00:00
-- url     : https://prove2.me/theorems/75da5e9d-6712-5b0e-b347-543c80126ecc
-- title:
--   Local Flat Map Translation Laws Jacobi To Bessel Free
-- statement:
--   Definitions and structural lemmas for Local Flat Map Translation Laws Jacobi To Bessel Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
namespace GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
def colMx {T : HSp D} {ρ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (FT : Frame k T.rank Y) (r : Y) (i : Fin ρ)
    (b : k) : Mx D T.rank ρ :=
  Matrix.of fun row col => if col = i then p.ι (b * FT.β row r) else 0
def rowMx {ρ m : ℕ} (l : Fin ρ) (v : Fin m → k) : Mx D ρ m :=
  Matrix.of fun row col => if row = l then p.ι (v col) else 0
def lastMat {T T₀ : HSp D} {σ : ℕ} (d : HypDec T T₀ σ) (z : Fin T₀.rank → D.host.E) :
    Matrix (Fin T.rank) (Fin (σ + 1)) D.host.E :=
  Matrix.of fun row => Fin.snoc (d.e row) ((d.i₀ *ᵥ z) row)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def pairVal {T : HSp D} {ρ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (FT : Frame k T.rank Y)
    (X : Matrix (Fin T.rank) (Fin ρ) D.host.E) (r : Y) (i : Fin ρ) : k :=
  ∑ c, (Xᴴ * T.gram).map p.pr i c * FT.β c r
section Dec
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
end Dec
section Jac
variable {ρ : ℕ} {J : JacLev D ρ} {s hh : k} {n' : Type} [Fintype n'] [DecidableEq n'] {c : ℕ}
  {G₀ : Frame k J.W₀.rank n'} {FW : Frame k J.W.rank (n' ⊕ Fin c)}
end Jac
section Pair
variable {T : HSp D} {ρ : ℕ} (X : Matrix (Fin T.rank) (Fin ρ) D.host.E) {Y : Type} [Fintype Y] [DecidableEq Y]
  (FT : Frame k T.rank Y) (r : Y) (i : Fin ρ) (b : k)
end Pair
section Bes
variable {σ : ℕ} (B : BesLev D σ)
def zCol : Matrix (Fin B.V.rank) (Fin 1) D.host.E := B.d.i₀ * (B.o.iB * Matrix.of fun r (_ : Fin 1) => B.ζ r)
variable {B} {s : k} {n : Type} [Fintype n] [DecidableEq n] {c : ℕ} {FA : Frame k B.A.rank n}
  {FV : Frame k B.V.rank (n ⊕ Fin c)}
end Bes
end GlobalTheory.LocMod.TransLaw
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.StepData
end


