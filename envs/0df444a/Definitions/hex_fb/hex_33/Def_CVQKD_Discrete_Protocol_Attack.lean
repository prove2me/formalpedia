-- Prove2me | Definitions.hex_fb.hex_33.Def_CVQKD_Discrete_Protocol_Attack
-- name    : CVQKD_Discrete_Protocol_Attack
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:43:04.856751+00:00
-- url     : https://prove2.me/theorems/fb33ec0b-051f-5cab-afed-7a0472357462
-- title:
--   CVQKD definitions for Discrete / Protocol / Attack
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Attack` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Finite ancilla amplification of the actual attack, including off-diagonal entries. Specifically, it provides `attackEmbed`, `attacked`, `attacked_positive`, `bra_place`, `placeIsometry`, `placeNumbers`, `placeNumbers_apply`, `placeNumbers_inner`, `selectRow`, `selectRow_apply` (10 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Attack` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Attack.lean#L20-L99

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

/-! Finite ancilla amplification of the actual attack, including off-diagonal entries. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

variable {I H G : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def selectRow (a : I → ℂ) : Blocks I H →L[ℂ] H :=
  ∑ i, a i • coord i

omit [CompleteSpace H] in
theorem selectRow_apply (a : I → ℂ) (v : Blocks I H) :
    selectRow a v = ∑ i, a i • v i := by
  simp only [selectRow, _root_.sum_apply, smul_apply, coord_apply]

def placeNumbers (n m : ℕ) :
    Blocks (Words n m) H →L[ℂ] EveSpace (Occupation (Fin n)) H :=
  ∑ k, (eveKet (numberProduct k)).comp (coord k)

omit [CompleteSpace H] in
theorem placeNumbers_apply (v : Blocks (Words n m) H) :
    placeNumbers n m v = ∑ k, eveProduct (numberProduct k) (v k) := by
  simp only [placeNumbers, _root_.sum_apply, comp_apply, coord_apply, eveKet_apply]

omit [CompleteSpace H] in
theorem placeNumbers_inner (u v : Blocks (Words n m) H) :
    inner ℂ (placeNumbers n m u) (placeNumbers n m v) = inner ℂ u v := by
  rw [placeNumbers_apply, placeNumbers_apply, sum_inner, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  simp [eveProduct_inner, numberProduct_inner, ite_mul]

def placeIsometry (n m : ℕ) :
    Blocks (Words n m) H →ₗᵢ[ℂ] EveSpace (Occupation (Fin n)) H where
  toLinearMap := (placeNumbers n m).toLinearMap
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re (placeNumbers_inner v v)

theorem bra_place (m : ℕ) (x : Space (Fin n)) :
    (eveBra (E := H) x).comp (placeIsometry n m).toContinuousLinearMap =
      selectRow (fun k : Words n m => inner ℂ x (numberProduct k)) := by
  apply ContinuousLinearMap.ext
  intro v
  change eveBra x (placeNumbers n m v) = _
  rw [placeNumbers_apply, selectRow_apply, map_sum]
  simp only [eveBra_product]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def attackEmbed (n m : ℕ) :
    Blocks (Words n m) (EveSpace (Occupation (Fin n)) E) →ₗᵢ[ℂ] Joint n E :=
  (abEveSplit n).symm.toLinearIsometry.comp (placeIsometry n m)

variable (C : Constellation m) (K : Mixing m) (N : BlockChannel n E)

def attacked : TC (Joint n E) :=
  let A := (attackEmbed (E := E) n m).toContinuousLinearMap
  let v := sourceBlock C K n
  crossMap A A (finiteAmplification N.map (Words n m) (rankOneTC v v))

theorem attacked_positive : (attacked C K N).val.IsPositive :=
  TraceClass.sandwich_positive _ (N.completely_positive _ _ (isPositive_rankOne_self _))

end CVQKD.Discrete


