-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.lenCoker_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:18:05.612013+00:00
-- url     : https://prove2.me/submissions/afe3e3cc-aa3f-4e26-8120-cfc5eb60d35f

import Definitions.hex_90.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_CharacterHypothesisUnramified
import Definitions.hex_92.hex_7f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCharS
import Definitions.hex_f9.hex_51.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrSf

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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ CharacteristicFromRanks ValuationFitting
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (IsCh dl res HasAF)
variable {C : Type} [Field C] [CharZero C] {V : VF C} {OE : Type} [CommRing OE] [StarRing OE] {dd : ℕ} {d : ℕ} [NeZero d]
  {I0 : Type} [Fintype I0]
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution {v : AddValuation C (WithTop ℝ)} {m h : ℕ} (B : Matrix (Fin m) (Fin h) C) {γ : C} (hγ : v γ = 0) :
    S4.lenCoker v (γ • B) = S4.lenCoker v B := by
  unfold S4.lenCoker
  congr 1
  funext g
  have e : (γ • B).submatrix id g = γ • B.submatrix id g := Matrix.ext fun i j => rfl
  rw [e, Matrix.det_smul, AddValuation.map_mul, AddValuation.map_pow, hγ, smul_zero, zero_add]
end Formalism.L2.FormalSeriesBounds.UpFBr
