-- Prove2me | Definitions.hex_3b.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_GoodCongruenceDataOf
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_GoodCongruenceDataOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:08:44.231056+00:00
-- url     : https://prove2.me/theorems/3b7eebea-5204-5582-9422-96bdefc4ac8a
-- title:
--   Good Congruence Data Of
-- statement:
--   Definitions and structural lemmas for Good Congruence Data Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GoodCongruenceDataOf.lean

import Definitions.hex_a6.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEqOfProdEq
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
namespace Formalism.MainNotions.N.RepresentationBoundsCohomology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
  Formalism.MainNotions.N.Inst Formalism.MainNotions.LargeLevelLemmas.Br
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i)
abbrev blk (R : Ranks) : Fin R.nV → Fin (R.t + 1) := blkG R.r R.t
def repX : GE N →* (N.X i → MatN N i) := MonoidHom.pi fun x => rO N i r x
def NormAt : Prop :=
  (∀ g a b, blk R a ≠ blk R b → rO N i r π g a b = 0) ∧
  (∀ g (c : Fin R.t), rO N i r π g (Fin.natAdd R.r c) (Fin.natAdd R.r c) =
    ((chiU N i ((c : ℕ) + 1) g : (N.O i)ˣ) : N.O i)) ∧
  (∀ g (a b : Fin R.r), rO N i r π g (Fin.castAdd R.t a) (Fin.castAdd R.t b) = rhoO N i ρ π g a b)
section Mk
variable (g0 : GE N) (eB e₁ X0 : N.X i → MatN N i)
abbrev Pf : N.X i → Polynomial (N.O i) := fun x => blockPoly (eB x) (X0 x)
def mk51 (hfin : Finite (SplitPts R.t (Pf N eB X0))) (π' : SplitPts R.t (Pf N eB X0)) :
    IdempotentChoiceData N i where
  eB := eB
  e1 := e₁
  g0 := g0
  X0 := X0
  X' := SplitPts R.t (Pf N eB X0)
  finX' := @Fintype.ofFinite _ hfin
  decX' := Classical.decEq _
  p := fun y => y.1.1
  T' := splitT (N.T i) R.t (Pf N eB X0)
  rr := fun c y => if h : 1 ≤ c ∧ c ≤ R.t then y.1.2 ⟨c - 1, by omega⟩ else 0
  π' := π'
  e := eG R.r R.t (KK N i)
  ψρ := fun a => (a π').submatrix (Fin.castAdd R.t) (Fin.castAdd R.t)
  ψχ := fun c a => a π' (Fin.natAdd R.r c) (Fin.natAdd R.r c)
variable (hfin : Finite (SplitPts R.t (Pf N eB X0))) (π' : SplitPts R.t (Pf N eB X0))
end Mk
end Formalism.MainNotions.N.RepresentationBoundsCohomology
end


