-- Prove2me | Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStableRationalLattice
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStableRationalLattice
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:18:58.021116+00:00
-- url     : https://prove2.me/theorems/264f01e7-df18-54de-8859-91bce189875e
-- title:
--   Hecke Stable Rational Lattice
-- statement:
--   Definitions and structural lemmas for Hecke Stable Rational Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStableRationalLattice.lean

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistSideFormsLeSpanGoodLiftForms
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.HeightCounting.HeckeLat
def eqL (D : D7) (S : RatDat D.ntw) (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ) (j : ℕ) :
    Option ↥(Formalism.IndefR.NX.U D.nd) → Module.End D.what₂.LL (S.WL j)
  | none => (∑ᶠ g : G0g D.nd, ((D.nexp.eLL0 g : ↥D.LL0) : D.what₂.LL) • actL D S j g) - 1
  | some u => actL D S j u - (((psiUOf D.nd (NX.xiRed D) θ u : (↥D.LL0)ˣ) : ↥D.LL0) : D.what₂.LL) • 1
def eqT (D : D7) (T : TwR D.LL0 D.nd) (S : RatDat D.ntw) (In : RatIn D S) (i : T.Tw) (j : ℕ) (b : Bool) :
    Option ↥(Formalism.IndefR.NX.U D.nd) → Module.End (FractionRing (T.O i)) (FmT D T S i j b)
  | none => eGT D T S In.rho In.chi i j b - 1
  | some u => (actGT D T S In.rho In.chi i j b u).toLinearMap -
      readT D T i b ((psiUOf D.nd (NX.xiRed D) In.θ u : (↥D.LL0)ˣ) : ↥D.LL0) • 1
local instance algOKT (D : D7) (T : TwR D.LL0 D.nd) (i : T.Tw) (b : Bool) : Algebra (T.O i) (KT D T i b) :=
  inferInstanceAs (Algebra (T.O i) (FractionRing (T.O i)))
local instance fracKT (D : D7) (T : TwR D.LL0 D.nd) (i : T.Tw) (b : Bool) : IsFractionRing (T.O i) (KT D T i b) :=
  inferInstanceAs (IsFractionRing (T.O i) (FractionRing (T.O i)))
end GlobalTheory.HeightCounting.HeckeLat


