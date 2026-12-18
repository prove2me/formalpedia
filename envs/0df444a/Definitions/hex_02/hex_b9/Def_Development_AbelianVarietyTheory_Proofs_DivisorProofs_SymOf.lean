-- Prove2me | Definitions.hex_02.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymOf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T06:43:30.520306+00:00
-- url     : https://prove2.me/theorems/02b91ef5-8f1e-57a5-bee1-08570892242c
-- title:
--   Sym Of
-- statement:
--   Definitions and structural lemmas for Sym Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymOf.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e3.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteTwistingNotIsGenerator
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmEx
import Definitions.hex_2a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
noncomputable section
namespace GlobalTheory.VertTerm
abbrev Idx (D : D7) (N : ℕ) : Type := (Bool × Rt D.what₂.Tau N) ⊕ (Bool × (Fin (D.R.f * N) ⊕ Fin (D.R.f * N)))
def symOf {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j) (Sx : Finset ℕ) (R : ℝ) (p : ℕ) :
    Idx D N → Sym D.host.E →₀ ℤ :=
  Sum.elim (fun q => rootSym S.Dw (Function.update (ArIn.ind Sx) p q.1) (some R) (tauEmb D q.2.1) q.2.2)
    fun q => wholeSym (Function.update (ArIn.ind Sx) p q.1) (some R) q.2
def evIdx (D : D7) (N : ℕ) : MvPolynomial (Vm D.what₂.Tau N) ℝ →ₐ[ℝ] MvPolynomial (Idx D N) ℝ :=
  aeval fun v => match v with
    | Sum.inl q => X (Sum.inl q)
    | Sum.inr (b, k) => C ((k.factorial : ℝ)⁻¹) * ∑ l, X (Sum.inr (b, l)) ^ k
end GlobalTheory.VertTerm
end


