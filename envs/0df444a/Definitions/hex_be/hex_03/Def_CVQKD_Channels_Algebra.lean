-- Prove2me | Definitions.hex_be.hex_03.Def_CVQKD_Channels_Algebra
-- name    : CVQKD_Channels_Algebra
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:25.114147+00:00
-- url     : https://prove2.me/theorems/be0300b0-3780-513b-83e4-31bdb2b0f57f
-- title:
--   CVQKD Gaussian definitions for Channels / Algebra
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Channels.Algebra` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Narrow finite algebra and auxiliary bounds for the direct source action. Specifically, it provides `unit_cross_operator_norm_le`, `ambientCross`, `ambientCross_apply`, `ambientCross_comp`, `ambientCross_norm_le`, `block_rankOneTC`, `rankOneTC_polarization`, `rankOneTC_sum` (8 declarations in total).
--
--   Mathematically, these definitions belong to the whole-block trace-class CPTP attack channels and prepare-and-measure density models layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Channels.Algebra` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/Algebra.lean#L25-L127

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_d2.hex_40.Def_CVQKD_Channels_Normal_GaussExt
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

/-! Narrow finite algebra and auxiliary bounds for the direct source action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
namespace CVQKD.Channels
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] in
theorem rankOneTC_polarization (x y : H) :
    rankOneTC x y = (1 / 4 : ℂ) •
      (rankOneTC (x + y) (x + y) - rankOneTC (x - y) (x - y) +
        Complex.I • rankOneTC (x + Complex.I • y) (x + Complex.I • y) -
        Complex.I • rankOneTC (x - Complex.I • y) (x - Complex.I • y)) := by
  apply Subtype.ext
  ext z
  simp only [rankOneTC, rankOne_apply, Submodule.coe_smul, Submodule.coe_add,
    Submodule.coe_sub, smul_apply, add_apply, sub_apply, inner_add_left,
    inner_sub_left, inner_smul_left, Complex.conj_I]
  match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
  ring

omit [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] in
theorem block_rankOneTC {I : Type*} [Fintype I] (x y : Blocks I H) (i j : I) :
    block (rankOneTC x y) i j = rankOneTC (x i) (y j) := by
  simpa only [block, coord_apply] using
    crossMap_rankOne (coord (F := H) i) (coord (F := H) j) x y

omit [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] in
theorem rankOneTC_sum {I J : Type*} (s : Finset I) (t : Finset J) (x : I → H) (y : J → H) :
    rankOneTC (∑ i ∈ s, x i) (∑ j ∈ t, y j) =
      ∑ i ∈ s, ∑ j ∈ t, rankOneTC (x i) (y j) := by
  apply Subtype.ext
  ext z
  simp only [rankOneTC, rankOne_apply, Submodule.coe_sum, sum_apply,
    sum_inner, Finset.sum_smul, Finset.smul_sum]

namespace SchrodingerCPTP
variable (N : SchrodingerCPTP H G)

/-- A uniform auxiliary bound on occupation matrix units. -/
theorem unit_cross_operator_norm_le (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(N.map (rankOneTC x y)).val‖ ≤ 4 := by
  have hxy : ‖x + y‖ ≤ 2 := (norm_add_le x y).trans_eq (by rw [hx, hy]; norm_num)
  have hxy' : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans_eq (by rw [hx, hy]; norm_num)
  have hxiy : ‖x + Complex.I • y‖ ≤ 2 := by
    exact (norm_add_le x (Complex.I • y)).trans_eq (by rw [hx, norm_smul, Complex.norm_I, hy]; norm_num)
  have hxiy' : ‖x - Complex.I • y‖ ≤ 2 := by
    exact (norm_sub_le x (Complex.I • y)).trans_eq (by rw [hx, norm_smul, Complex.norm_I, hy]; norm_num)
  have h1 : ‖(N.map (rankOneTC (x + y) (x + y))).val‖ ≤ 4 := by
    exact (N.rankOne_operator_norm_le _).trans (by nlinarith [norm_nonneg (x + y)])
  have h2 : ‖(N.map (rankOneTC (x - y) (x - y))).val‖ ≤ 4 := by
    exact (N.rankOne_operator_norm_le _).trans (by nlinarith [norm_nonneg (x - y)])
  have h3 : ‖(N.map (rankOneTC (x + Complex.I • y) (x + Complex.I • y))).val‖ ≤ 4 := by
    exact (N.rankOne_operator_norm_le _).trans (by nlinarith [norm_nonneg (x + Complex.I • y)])
  have h4 : ‖(N.map (rankOneTC (x - Complex.I • y) (x - Complex.I • y))).val‖ ≤ 4 := by
    exact (N.rankOne_operator_norm_le _).trans (by nlinarith [norm_nonneg (x - Complex.I • y)])
  rw [rankOneTC_polarization]
  simp only [map_smul, map_sub, map_add, Submodule.coe_smul,
    Submodule.coe_add, Submodule.coe_sub, norm_smul]
  calc
    _ ≤ ‖(1 / 4 : ℂ)‖ *
        ((‖(N.map (rankOneTC (x + y) (x + y))).val‖ +
          ‖(N.map (rankOneTC (x - y) (x - y))).val‖) +
          ‖Complex.I • (N.map (rankOneTC (x + Complex.I • y) (x + Complex.I • y))).val‖ +
          ‖Complex.I • (N.map (rankOneTC (x - Complex.I • y) (x - Complex.I • y))).val‖) := by
      gcongr
      have ha := norm_sub_le
        ((N.map (rankOneTC (x + y) (x + y))).val -
          (N.map (rankOneTC (x - y) (x - y))).val +
          Complex.I • (N.map (rankOneTC (x + Complex.I • y) (x + Complex.I • y))).val)
        (Complex.I • (N.map (rankOneTC (x - Complex.I • y) (x - Complex.I • y))).val)
      have hb := norm_add_le
        ((N.map (rankOneTC (x + y) (x + y))).val - (N.map (rankOneTC (x - y) (x - y))).val)
        (Complex.I • (N.map (rankOneTC (x + Complex.I • y) (x + Complex.I • y))).val)
      have hc := norm_sub_le (N.map (rankOneTC (x + y) (x + y))).val
        (N.map (rankOneTC (x - y) (x - y))).val
      linarith
    _ ≤ 4 := by simp only [norm_smul, Complex.norm_I, one_mul]; norm_num; linarith

end SchrodingerCPTP

/-- Bounded-operator continuity is used only in the construction of a TC element;
the resulting channel and security statements use the established trace norm. -/
def ambientCross (A B : H →L[ℂ] G) : (H →L[ℂ] H) →L[ℂ] (G →L[ℂ] G) :=
  LinearMap.mkContinuous
    { toFun := fun T => A ∘L T ∘L B.adjoint
      map_add' := fun T S => by simp only [comp_add, add_comp]
      map_smul' := fun c T => by simp only [comp_smul, smul_comp, RingHom.id_apply] }
    (‖A‖ * ‖B‖) (fun T => by
      calc
        ‖A ∘L T ∘L B.adjoint‖ ≤ ‖A‖ * (‖T‖ * ‖B.adjoint‖) :=
          (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
        _ = (‖A‖ * ‖B‖) * ‖T‖ := by rw [adjoint.norm_map]; ring)

@[simp] theorem ambientCross_apply (A B : H →L[ℂ] G) (T : H →L[ℂ] H) :
    ambientCross A B T = A ∘L T ∘L B.adjoint := rfl

theorem ambientCross_norm_le (A B : H →L[ℂ] G) (T : H →L[ℂ] H) :
    ‖ambientCross A B T‖ ≤ (‖A‖ * ‖B‖) * ‖T‖ := by
  change ‖A ∘L T ∘L B.adjoint‖ ≤ _
  calc
    _ ≤ ‖A‖ * (‖T‖ * ‖B.adjoint‖) :=
      (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ = _ := by rw [adjoint.norm_map]; ring

theorem ambientCross_comp {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (A B : G →L[ℂ] L) (C D : H →L[ℂ] G) (T : H →L[ℂ] H) :
    ambientCross A B (ambientCross C D T) = ambientCross (A ∘L C) (B ∘L D) T := by
  simp only [ambientCross_apply, adjoint_comp, comp_assoc]

end CVQKD.Channels


