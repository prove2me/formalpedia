-- Prove2me | solution 1 for CVQKD.Discrete.sample_state_preparation
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:46:22.304595+00:00
-- url     : https://prove2.me/submissions/c1c735a4-53a1-4893-b88a-b9b10a560b59

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_fb.hex_33.Def_CVQKD_Discrete_Protocol_Attack
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_4b.hex_8e.Def_CVQKD_Discrete_Recovery_Physical
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_4e.hex_c2.Thm_CVQKD_Channels_rankOneTC_smul
import Theorems.hex_1e.hex_96.Thm_CVQKD_Discrete_exact_block_preparation

noncomputable section

section
/-! Finite ancilla amplification of the actual attack, including off-diagonal entries. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

variable {I H G : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem selectRow_cross (a b : I → ℂ) (T : TC (Blocks I H)) :
    crossMap (selectRow a) (selectRow b) T =
      ∑ i, ∑ j, (a i * conj (b j)) • block T i j := by
  apply Subtype.ext
  ext x : 1
  simp only [crossMap_val, selectRow, map_sum, map_smulₛₗ, comp_apply,
    _root_.sum_apply, smul_apply, Submodule.coe_sum, Submodule.coe_smul,
    RingHom.id_apply, Finset.smul_sum, ← smul_assoc, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  rfl

private theorem selectRow_channel (N : SchrodingerCPTP H G) (a b : I → ℂ) (v : Blocks I H) :
    crossMap (selectRow a) (selectRow b) (finiteAmplification N.map I (rankOneTC v v)) =
      N.map (rankOneTC (selectRow a v) (selectRow b v)) := by
  rw [← crossMap_rankOne, selectRow_cross, selectRow_cross]
  simp only [map_sum, map_smul, finiteAmplification_block]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (C : Constellation m) (K : Mixing m) (N : BlockChannel n E)

private theorem sample_product (L : Levels m →L[ℂ] Levels m) (r : Words n m) (y : Outcome n)
    (e : E) :
    abEveSplit n (eveProduct (recordSample L r y) e) =
      eveProduct (aliceSample L r) (eveProduct (opticalCoherent (conjugateRecord n y)) e) := by
  ext i j
  rw [abEveSplit_apply, eveProduct_apply, eveProduct_apply]
  change recordSample L r y (finiteCopyOccupationPair n (i,j)) • e = _
  rw [recordSample, packRows_apply, mul_smul]
  simp only [lp.coeFn_smul, Pi.smul_apply, eveProduct_apply, opticalCoherent_apply]
  rfl

private theorem sample_bra (L : Levels m →L[ℂ] Levels m) (r : Words n m) (y : Outcome n) :
    (eveBra (E := E) (recordSample L r y)).comp (attackEmbed n m).toContinuousLinearMap =
      (eveBra (opticalCoherent (conjugateRecord n y))).comp
        (selectRow (fun k : Words n m => inner ℂ (aliceSample L r) (numberProduct k))) := by
  rw [← bra_place]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro e
  simp only [comp_apply, eveBra, adjoint_inner_right, eveKet_apply, ← sample_product]
  change inner ℂ (eveProduct (recordSample L r y) e)
    ((abEveSplit n).symm (placeNumbers n m v)) =
    inner ℂ (abEveSplit n (eveProduct (recordSample L r y) e)) (placeNumbers n m v)
  rw [← (abEveSplit (E := E) n).symm.inner_map_map, (abEveSplit n).symm_apply_apply]
end CVQKD.Discrete
end

/-! Finite ancilla amplification of the actual attack, including off-diagonal entries. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
variable {I H G : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (C : Constellation m) (K : Mixing m) (N : BlockChannel n E)

theorem solution (r : Words n m) (y : Outcome n) :
    sampleState (samplingMap C K) (attacked C K N) r y =
      (wordProb C r : ℂ) • TraceClass.HermitianTC.toTC (preparedDensity n N (sent C r) y) := by
  unfold sampleState attacked
  dsimp only
  rw [crossMap_comp, sample_bra, ← crossMap_comp, selectRow_channel, selectRow_apply,
    exact_block_preparation, rankOneTC_smul, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← sq, Real.sq_sqrt (wordProb_nonneg C r), map_smul, map_smul]
  rfl
