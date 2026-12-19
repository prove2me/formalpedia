-- Prove2me | Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
-- name    : CVQKD_Discrete_Protocol_Block
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:42:41.312858+00:00
-- url     : https://prove2.me/theorems/4069057e-7d7f-5b6d-8b3d-dcf52e5f3ef8
-- title:
--   CVQKD definitions for Discrete / Protocol / Block
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Block` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Sampling a tensor power before arbitrary whole-block processing. Specifically, it provides `Words`, `aliceSample`, `aliceSample_inner`, `modeProduct`, `modeProduct_inner`, `modeProduct_norm`, `numberProduct`, `numberProduct_inner`, `sent`, `sourceBlock`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Block` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Block.lean#L17-L79

import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Sampling a tensor power before arbitrary whole-block processing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

abbrev Words (n m : ℕ) := Fin n → Fin m

def modeProduct (v : Fin n → Mode) : Space (Fin n) :=
  aliceTuple n (finiteOccupationProduct n v)

theorem modeProduct_inner (u v : Fin n → Mode) :
    inner ℂ (modeProduct u) (modeProduct v) = ∏ i, inner ℂ (u i) (v i) := by
  refine Eq.trans ?_ (finiteOccupationProduct_inner n u v)
  exact (occupationReindex (outcomeOccupationCopies n)).inner_map_map _ _

theorem modeProduct_norm (v : Fin n → Mode) :
    ‖modeProduct v‖ ^ 2 = ∏ i, ‖v i‖ ^ 2 := by
  refine Eq.trans ?_ (finiteOccupationProduct_norm_sq n v)
  exact congrArg (fun r : ℝ => r ^ 2) ((occupationReindex (outcomeOccupationCopies n)).norm_map _)

def numberProduct (k : Words n m) : Space (Fin n) :=
  modeProduct (fun i => numberEmbed m (unitLevel (k i)))

theorem numberProduct_inner (k j : Words n m) :
    inner ℂ (numberProduct k) (numberProduct j) = if k = j then 1 else 0 := by
  simp only [numberProduct, modeProduct_inner, numberEmbed_unit, oneModeBasis_inner,
    Fin.val_inj, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, forall_const,
    funext_iff]

def aliceSample (L : Levels m →L[ℂ] Levels m) (r : Words n m) : Space (Fin n) :=
  aliceTuple n (tupleSample L r)

theorem aliceSample_inner (L : Levels m →L[ℂ] Levels m) (r k : Words n m) :
    inner ℂ (aliceSample L r) (numberProduct k) = ∏ i, entry L (r i) (k i) := by
  change inner ℂ (modeProduct (fun i => sampleKet L (r i))) (numberProduct k) = _
  rw [numberProduct, modeProduct_inner]
  apply Finset.prod_congr rfl
  intro i _
  rw [sampleKet_inner, ← comp_apply (numberExtract m), numberExtract_embed, id_apply]
  rfl

variable (C : Constellation m) (K : Mixing m)

def wordProb (r : Words n m) : ℝ := ∏ i, C.p (r i)

def sent (r : Words n m) : Outcome n := WithLp.toLp 2 (fun i => C.α (r i))

theorem wordProb_nonneg (r : Words n m) : 0 ≤ wordProb C r :=
  Finset.prod_nonneg (fun _ _ => C.nonneg _)

theorem wordProb_total (n : ℕ) : ∑ r : Words n m, wordProb C r = 1 := by
  rw [show (∑ r : Words n m, wordProb C r) = ∏ _i : Fin n, ∑ j, C.p j from
    (Fintype.prod_sum (fun _ : Fin n => fun j : Fin m => C.p j)).symm]
  simp [C.total]

def sourceBlock (n : ℕ) : Blocks (Words n m) (Space (Fin n)) :=
  WithLp.toLp 2 (fun k => modeProduct (fun i => virtualRow C K (k i)))

end CVQKD.Discrete


