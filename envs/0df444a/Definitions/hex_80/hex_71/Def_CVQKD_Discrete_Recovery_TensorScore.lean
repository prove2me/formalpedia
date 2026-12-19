-- Prove2me | Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
-- name    : CVQKD_Discrete_Recovery_TensorScore
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:37:20.018134+00:00
-- url     : https://prove2.me/theorems/8071b6ad-96b6-5c79-9900-e5be9dc4c8e7
-- title:
--   CVQKD definitions for Discrete / Recovery / TensorScore
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Recovery.TensorScore` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Tensorisation on the full countable occupation space. The cost of the test is evaluated at the original Bob record, before any change of variables. Specifically, it provides `TupleSpace`, `fieldPrice`, `joinKet`, `measurable_fieldPrice`, `prependKet`, `prependKet_product`, `samplePrice`, `tupleCoherent`, `tupleCoherent_cons`, `tupleSample`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Recovery.TensorScore` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/TensorScore.lean#L14-L83

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor

/-! Tensorisation on the full countable occupation space. The cost of the
test is evaluated at the original Bob record, before any change of variables. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

abbrev TupleSpace (n : ℕ) := lp (fun _ : Fin n → Occupation (Fin 1) => ℂ) 2

def joinKet {I J : Type} : lp (fun _ : I => ℂ) 2 →L[ℂ]
    lp (fun _ : J => ℂ) 2 →L[ℂ] lp (fun _ : I × J => ℂ) 2 :=
  occupationProductBilinear.mkContinuous₂ 1 (fun x y => by
    change ‖occupationProduct x y‖ ≤ _
    rw [occupationProduct_norm, one_mul])

def prependKet (n : ℕ) : Mode →L[ℂ] TupleSpace n →L[ℂ] TupleSpace (n + 1) :=
  (ContinuousLinearMap.compL ℂ _ _ _ (occupationReindex
    (finiteTupleSplit n)).toLinearIsometry.toContinuousLinearMap).comp joinKet

def tupleCoherent {n : ℕ} (x : Fin n → ℂ) : TupleSpace n :=
  finiteOccupationProduct n (fun i => oneModeCoherent (x i))

def tupleSample {n m : ℕ} (L : Levels m →L[ℂ] Levels m) (r : Fin n → Fin m) : TupleSpace n :=
  finiteOccupationProduct n (fun i => sampleKet L (r i))

theorem prependKet_product (n : ℕ) (u : Fin (n + 1) → Mode) :
    finiteOccupationProduct (n+1) u =
      prependKet n (u 0) (finiteOccupationProduct n (fun i => u i.succ)) := by
  apply lp.ext
  funext k
  rw [finiteOccupationProduct_apply, Fin.prod_univ_succ]
  rfl

theorem tupleCoherent_cons {n : ℕ} (x : ℂ) (z : Fin n → ℂ) :
    tupleCoherent (Fin.cons x z) = prependKet n (oneModeCoherent x) (tupleCoherent z) := by
  unfold tupleCoherent
  rw [prependKet_product]
  rfl

theorem tupleSample_cons {m n : ℕ} (L : Levels m →L[ℂ] Levels m) (i : Fin m) (r : Fin n → Fin m) :
    tupleSample L (Fin.cons i r) = prependKet n (sampleKet L i) (tupleSample L r) := by
  unfold tupleSample
  rw [prependKet_product]
  rfl

def samplePrice {n m : ℕ} (s h a : ℝ) (q : Fin m → ℂ) (y : Fin n → ℂ)
    (r : Fin n → Fin m) : ℝ≥0∞ :=
  ∏ i, scoreWeight s h a (q (r i)) (y i)

def fieldPrice {n : ℕ} (s h a : ℝ) (y x : Fin n → ℂ) : ℝ≥0∞ :=
  ∏ i, piWeight * scoreWeight s h a (x i) (y i)

theorem measurable_fieldPrice {n : ℕ} (s h a : ℝ) (y : Fin n → ℂ) :
    Measurable (fieldPrice s h a y) := by
  apply Finset.measurable_prod
  intro i _
  refine measurable_const.mul (Continuous.measurable (f := fun x : Fin n → ℂ =>
    Real.exp (-s * opticalScore h a (x i) (y i))) ?_).ennreal_ofReal
  unfold opticalScore
  fun_prop

end CVQKD.Discrete


