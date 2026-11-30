-- Prove2me | Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T09:06:17.356136+00:00
-- url     : https://prove2.me/theorems/15d37dcd-499b-4507-97d5-dbc3ef2c25cb
-- title:
--   Bw AVal Integral Nonneg
-- statement:
--   Definitions and structural lemmas for Bw AVal Integral Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
section Val
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) (w : Pl.Pl)
end Val
section Weyl
variable (R : Type) [CommRing R] {r n : ℕ}
def bwA_elem : Set (Matrix (Fin r) (Fin r) R) := {g | ∃ (a b : Fin r) (c : R), g = 1 + Matrix.single b a c}
end Weyl
section Grade
variable {R : Type} [CommRing R] {r n : ℕ}
def bwA_wZ (r n : ℕ) : Fin r × Fin n → (Fin r → ℤ) := fun v => Pi.single v.1 1
def bwA_del (a b : Fin r) : Fin r → ℤ := Pi.single a 1 - Pi.single b 1
def bwA_G (a b : Fin r) (p : MvPolynomial (Fin r × Fin n) R) (μ : Fin r → ℤ) : Prop :=
  ∀ k : ℕ, MvPolynomial.IsWeightedHomogeneous (bwA_wZ r n) (Formalism.GradedWeylDivisibility.rowDiv R a b k p) (μ + (k : ℤ) • bwA_del a b)
end Grade
section Span
variable {K : Type} [Field K] (O : Subring K) {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
def bwA_span : Submodule O (MvPolynomial (Fin r × Fin n) K) :=
  Submodule.span O (MvPolynomial.map (Int.castRingHom K) '' (Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν : Set _))
end Span
section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
end Blocks
def bwA_Ow (D : D7) (w : D.what₂.places.Pl) : Subring ℂ := (intW D.what₂.places w).map D.what₂.embLL
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases


