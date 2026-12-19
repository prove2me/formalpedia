-- Prove2me | Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
-- name    : CVQKD_Discrete_Matching_Code
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:15:34.004479+00:00
-- url     : https://prove2.me/theorems/fa89b0f2-0f59-5d97-a7d8-46257261825c
-- title:
--   CVQKD definitions for Discrete / Matching / Code
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Matching.Code` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `Code`, `certify`, `kernel`, `match_pass`, `send`, `weight`, `weight_measurable`, `weight_total`, `Message` (9 declarations in total).
--
--   Mathematically, these definitions belong to the reconciliation coding, Bob's pretest, Alice's certification, cell decompositions, and leakage accounting layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Matching.Code` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/Code.lean#L18-L88

import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_bd.hex_29.Def_CVQKD_Discrete_Matching_Matched
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}

/-- Fixed public code, Bob's local pretest, and a decoder on exactly the
information available to Alice. -/
structure Code (n m t : ℕ) (q : Quantization) where
  blocks : 4 ∣ n
  parity : Matrix (Fin t) (Fin (2*n)) (ZMod 2)
  bob : Set (Outcome n)
  measurable : MeasurableSet bob
  decode : Words n m → Announcement n q → Syndrome t → Option (RawTargets n)

abbrev Message (n t : ℕ) (q : Quantization) := Announcement n q × Syndrome t

variable (D : Code n m t q) (T : ScoreTest n m l)

def Code.send (z : RawTargets n) (y : Outcome n) : Message n t q :=
  (announce n D.blocks q z y, binarySyndrome n t D.blocks D.parity z)

/-- Alice accepts the decoded word only if every consistent Bob record
passing Bob's private pretest gives an accepted optical sample. -/
def Code.certify (r : Words n m) (j : Message n t q) (a : RawTargets n) : Prop :=
  D.decode r j.1 j.2 = some a ∧
  ∀ y ∈ D.bob, D.send a y = j → y ∈ T.accepted r

def Code.weight (i : (RawTargets n × RawTargets n) × Message n t q)
    (x : Sample n m) : ℝ :=
  if D.send i.1.2 x.1 = i.2 then
    if x.1 ∈ D.bob ∧ D.certify T x.2 i.2 i.1.1 then ((2 : ℝ)^(2*n))⁻¹ else 0
  else 0

theorem Code.weight_measurable (i : (RawTargets n × RawTargets n) × Message n t q) :
    Measurable (D.weight T i) := by
  have hc : MeasurableSet {r | D.certify T r i.2 i.1.1} := Set.toFinite _ |>.measurableSet
  have hs : Measurable (D.send i.1.2) :=
    (measurable_announce _ _ _ _).prodMk measurable_const
  exact Measurable.ite ((measurableSet_singleton i.2).preimage (hs.comp measurable_fst))
    (Measurable.ite ((D.measurable.preimage measurable_fst).inter (hc.preimage measurable_snd))
      measurable_const measurable_const) measurable_const

theorem Code.weight_total (x : Sample n m) : ∑ i, D.weight T i x ≤ 1 := by
  simp only [Fintype.sum_prod_type,Code.weight,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Finset.sum_comm]
  have h : ∑ _ : RawTargets n, ((2 : ℝ)^(2*n))⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_univ,rawTargets_card n D.blocks,nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  refine le_trans ?_ h.le
  apply Finset.sum_le_sum
  intro z _
  let j := D.send z x.1
  let a := (D.decode x.2 j.1 j.2).getD z
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) _]
  · split <;> simp [show 0 ≤ ((2 : ℝ)^(2*n))⁻¹ by positivity]
  · intro b _ hb
    apply if_neg
    rintro ⟨_,hdec,_⟩
    apply hb
    simp [a,j,hdec]

def Code.kernel : FiniteClassicalKernel (Sample n m)
    ((RawTargets n × RawTargets n) × Message n t q) where
  weight := D.weight T
  measurable := D.weight_measurable T
  nonneg _ _ := by unfold Code.weight; split_ifs <;> positivity
  total_le_one := D.weight_total T

theorem Code.match_pass (z : RawTargets n) (j : Message n t q) (x : Sample n m)
    (hx : x ∉ scoreEvent T) : (D.kernel T).weight ((z,z),j) x = 0 := by
  change D.weight T _ _ = _
  unfold Code.weight
  split_ifs with hs hc
  · exact (hx (hc.2.2 x.1 hc.1 hs)).elim
  all_goals rfl

end CVQKD.Discrete


