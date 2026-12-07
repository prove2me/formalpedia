-- Prove2me | Definitions.hex_db.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSqNormEqDot
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSqNormEqDot
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T18:50:11.066763+00:00
-- url     : https://prove2.me/theorems/dbec6666-f75b-5c08-a722-5ecd773e264e
-- title:
--   Sum Sq Norm Eq Dot
-- statement:
--   Definitions and structural lemmas for Sum Sq Norm Eq Dot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumSqNormEqDot.lean

import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open Matrix
noncomputable section
open scoped MatrixOrder ComplexOrder
namespace GlobalTheory.HermFamFrame
def formRight {K V : Type} [Field K] [AddCommGroup V] [Module K V] (nm : HermFam K V)
    (σ : K →+* ℂ) (x : V) : V →+ ℂ :=
  AddMonoidHom.mk' (nm.form σ x) (nm.add_right σ x)
def basisGram {K V : Type} [Field K] [AddCommGroup V] [Module K V] (nm : HermFam K V)
    (σ : K →+* ℂ) {ι : Type} (b : Module.Basis ι K V) : Matrix ι ι ℂ :=
  Matrix.of fun i j => nm.form σ (b i) (b j)
end GlobalTheory.HermFamFrame
end


