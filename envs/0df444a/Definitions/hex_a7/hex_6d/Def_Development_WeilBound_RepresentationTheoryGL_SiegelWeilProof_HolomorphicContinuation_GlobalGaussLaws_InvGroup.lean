-- Prove2me | Definitions.hex_a7.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_InvGroup
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_InvGroup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:54:57.666859+00:00
-- url     : https://prove2.me/theorems/a76d7a29-d780-5cd4-a17c-7cc44ddc7bb3
-- title:
--   Inv Group
-- statement:
--   Definitions and structural lemmas for Inv Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/InvGroup.lean

import Definitions.hex_b6.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ConvRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open MvPolynomial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.Rg.Sw.Glob
variable {D : D7} {m n : ℕ}
def IsUe (ε : Fin m → Bool) (X : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  Xᴴ * Matrix.diagonal (sgn ε) + Matrix.diagonal (sgn ε) * X = 0
def xyP (X : Matrix (Fin m) (Fin m) ℂ) (a : Fin m) (i : Fin n) (b : Bool) : PX m n :=
  ∑ c, C (if b then star (X a c) else X a c) * MvPolynomial.X (c, i, b)
def vfX (c : ℝ) (X : Matrix (Fin m) (Fin m) ℂ) (P : PX m n) : PX m n :=
  ∑ a, ∑ i, (xyP X a i false * pderiv (a, i, false) P + xyP X a i true * pderiv (a, i, true) P -
    C (c : ℂ) * (xyP X a i false * MvPolynomial.X (a, i, true) + xyP X a i true * MvPolynomial.X (a, i, false)) * P)
def zRe (ε : Fin m → Bool) (a b : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  (1 / 2 : ℂ) • (Matrix.single a b 1 - (sgn ε a * sgn ε b) • Matrix.single b a 1)
def zIm (ε : Fin m → Bool) (a b : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  (-(Complex.I / 2) : ℂ) • (Matrix.single a b 1 + (sgn ε a * sgn ε b) • Matrix.single b a 1)
open Classical in

def phiSF (θ : InfFam D) (τ : D.what₂.Tau) (fr : Matrix (Fin m) (Fin m) ℂ) (Ψ : Mx D m n → ℂ)
    (f : (Fin m → Fin n → ℂ) → ℂ) : schwartzA θ m n :=
  if h : tens θ τ fr f Ψ ∈ schwartzA θ m n then ⟨_, h⟩ else 0
def InvGroup : Prop :=
  ∀ D n V ψ χ θ μ ω H l s ν τ ε fr ι, Cx D n V ψ χ θ μ ω H l s ν τ ε fr ι → ∀ Ψ ∈ awayA θ V n l s τ,
    ∀ X : Matrix (Fin V.rank) (Fin V.rank) ℂ, IsUe ε X → ∀ (t : ℝ) (P : PX V.rank n) (g : G D n),
      tens θ τ fr (fun y => fP (cLoc l τ) P ((NormedSpace.exp ((t : ℂ) • X) : Matrix (Fin V.rank) (Fin V.rank) ℂ) * (Matrix.of y : Matrix (Fin V.rank) (Fin n) ℂ))) Ψ ∈ schwartzA θ V.rank n ∧
      thetaInt ω ν (phiSF θ τ fr Ψ (fun y => fP (cLoc l τ) P ((NormedSpace.exp ((t : ℂ) • X) : Matrix (Fin V.rank) (Fin V.rank) ℂ) * (Matrix.of y : Matrix (Fin V.rank) (Fin n) ℂ)))) g =
        thetaInt ω ν (phiS θ τ fr (cLoc l τ) Ψ P) g
def DerivT : Prop :=
  ∀ D n V ψ χ θ μ ω H l s ν τ ε fr ι, Cx D n V ψ χ θ μ ω H l s ν τ ε fr ι → ∀ Ψ ∈ awayA θ V n l s τ,
    ∀ X : Matrix (Fin V.rank) (Fin V.rank) ℂ, IsUe ε X → ∀ (P : PX V.rank n) (g : G D n),
      HasDerivAt (fun t : ℝ => thetaInt ω ν (phiSF θ τ fr Ψ (fun y => fP (cLoc l τ) P ((NormedSpace.exp ((t : ℂ) • X) : Matrix (Fin V.rank) (Fin V.rank) ℂ) * (Matrix.of y : Matrix (Fin V.rank) (Fin n) ℂ)))) g)
        (thetaInt ω ν (phiS θ τ fr (cLoc l τ) Ψ (vfX (cLoc l τ) X P)) g) 0
end PositivityTheory.Rg.Sw.Glob


