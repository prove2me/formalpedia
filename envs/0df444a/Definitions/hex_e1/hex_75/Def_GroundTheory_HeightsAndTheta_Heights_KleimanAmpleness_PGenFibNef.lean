-- Prove2me | Definitions.hex_e1.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGenFibNef
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGenFibNef
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:57:07.569446+00:00
-- url     : https://prove2.me/theorems/e175ea1d-651f-5d92-831f-2a16df1c3efc
-- title:
--   PGen Fib Nef
-- statement:
--   Definitions and structural lemmas for PGen Fib Nef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PGenFibNef.lean

import Mathlib
import Definitions.hex_95.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight IsMultiHomog IsMultiProjPrime gradedPiece hilbFn intNum
  genFib)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
namespace GenFibNef
section Transport
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {F₁ F₂ : Type} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
noncomputable def quotEquiv (P : Ideal (MRing ι F₁)) :
    (MRing ι F₁ ⧸ P) ≃+* (MRing ι F₂ ⧸ P.map (map (e : F₁ →+* F₂))) :=
  Ideal.quotientEquiv P _ (mapEquiv (Σ k, ι k) e) (by
    congr 1)
end Transport
end GenFibNef
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


