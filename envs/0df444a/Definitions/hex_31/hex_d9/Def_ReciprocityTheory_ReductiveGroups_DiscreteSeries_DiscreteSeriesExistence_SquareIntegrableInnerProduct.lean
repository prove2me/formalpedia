-- Prove2me | Definitions.hex_31.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SquareIntegrableInnerProduct
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SquareIntegrableInnerProduct
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T14:28:05.086372+00:00
-- url     : https://prove2.me/theorems/31d9bb9d-0099-585e-9d96-eabdaf71a6dd
-- title:
--   Square Integrable Inner Product
-- statement:
--   Definitions and structural lemmas for Square Integrable Inner Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SquareIntegrableInnerProduct.lean

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
abbrev L2 (ε : Fin n → Bool) : Type := Lp ℂ 2 (Formalism.REAL.muG ε)
def rregG (ε : Fin n → Bool) (y : Formalism.REAL.UJ ε) : L2 ε →L[ℂ] L2 ε :=
  if hm : MeasurePreserving (fun x : Formalism.REAL.UJ ε => x * y) (Formalism.REAL.muG ε) (Formalism.REAL.muG ε) then
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Formalism.REAL.UJ ε => x * y) hm).toContinuousLinearMap
  else 1
def rreg (ε : Fin n → Bool) (g : Matrix (Fin n) (Fin n) ℂ) : L2 ε →L[ℂ] L2 ε :=
  if h : ∃ y : Formalism.REAL.UJ ε, Formalism.MainNotions.S.umat y = g then rregG ε h.choose else 1
def toL2 (ε : Fin n → Bool) (F : Matrix (Fin n) (Fin n) ℂ → ℂ) : L2 ε :=
  if h : MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε) then h.toLp _ else 0
end ReciprocityTheory.ChartRestriction.DS


