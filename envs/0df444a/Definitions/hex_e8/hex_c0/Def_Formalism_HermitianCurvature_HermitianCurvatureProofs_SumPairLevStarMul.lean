-- Prove2me | Definitions.hex_e8.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairLevStarMul
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairLevStarMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:42:17.843083+00:00
-- url     : https://prove2.me/theorems/e8c01e32-c7e3-5bdd-8e9b-a2259245c796
-- title:
--   Sum Pair Lev Star Mul
-- statement:
--   Definitions and structural lemmas for Sum Pair Lev Star Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SumPairLevStarMul.lean

import Definitions.hex_47.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormSplit
import Definitions.hex_7f.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSplitAssocMeasurePreserving
import Theorems.hex_2d.hex_81.Thm_Formalism_FourierDecayAlt_P5_pairAt_add_smul_left
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
section Lev
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)} {S : Type} [Fintype S] [DecidableEq S]
def pairLev (μ : Measure (Mt k r)) (i : Fin (r + 1)) (Φ Ψ : RadSp k r z z' π π') (c : Fin r → ℂ) : ℂ :=
  ∫ c' : Cf r i, ((∏ l, ‖c' l‖ ^ (-2 : ℤ) : ℝ) : ℂ) * pairAt μ Φ Ψ (glue i c c')
variable {μ : Measure (Mt k r)} {i : Fin (r + 1)} {U : Submodule ℂ (RadSp k r z z' π π')}
theorem pairLev_swap (Φ Ψ : RadSp k r z z' π π') (c : Fin r → ℂ) :
    pairLev μ i Ψ Φ c = conj (pairLev μ i Φ Ψ c) := by
  unfold pairLev
  rw [← integral_conj]
  congr 1
  funext c'
  rw [pairAt_swap, map_mul, Complex.conj_ofReal]
theorem pairLev_smul_left (Φ Ψ : RadSp k r z z' π π') (c : Fin r → ℂ) (a : ℂ) :
    pairLev μ i (a • Φ) Ψ c = a * pairLev μ i Φ Ψ c := by
  unfold pairLev
  rw [← integral_const_mul]
  congr 1
  funext c'
  rw [pairAt_smul_left]
  ring
theorem pairLev_smul_right (Φ Ψ : RadSp k r z z' π π') (c : Fin r → ℂ) (a : ℂ) :
    pairLev μ i Φ (a • Ψ) c = conj a * pairLev μ i Φ Ψ c := by
  unfold pairLev
  rw [← integral_const_mul]
  congr 1
  funext c'
  rw [pairAt_smul_right]
  ring
theorem pairLev_add_left (hI : IntLevOn μ i U) {c : Fin r → ℂ} (hc : c ∈ OmX r) {Φ Φ' Ψ : RadSp k r z z' π π'}
    (hΦ : Φ ∈ U) (hΦ' : Φ' ∈ U) (hΨ : Ψ ∈ U) :
    pairLev μ i (Φ + Φ') Ψ c = pairLev μ i Φ Ψ c + pairLev μ i Φ' Ψ c := by
  unfold pairLev
  rw [← integral_add (hI c hc Φ hΦ Ψ hΨ).2 (hI c hc Φ' hΦ' Ψ hΨ).2]
  congr 1
  funext c'
  have := pairAt_add_smul_left μ Φ Φ' Ψ (glue i c c') 1 ((hI c hc Φ hΦ Ψ hΨ).1 c') ((hI c hc Φ' hΦ' Ψ hΨ).1 c')
  rw [one_smul, one_mul] at this
  rw [this, mul_add]
theorem pairLev_add_right (hI : IntLevOn μ i U) {c : Fin r → ℂ} (hc : c ∈ OmX r) {Φ Ψ Ψ' : RadSp k r z z' π π'}
    (hΦ : Φ ∈ U) (hΨ : Ψ ∈ U) (hΨ' : Ψ' ∈ U) :
    pairLev μ i Φ (Ψ + Ψ') c = pairLev μ i Φ Ψ c + pairLev μ i Φ Ψ' c := by
  rw [pairLev_swap, pairLev_add_left hI hc hΨ hΨ' hΦ, map_add, ← pairLev_swap, ← pairLev_swap]
def adjLev (μ : Measure (Mt k r)) (i : Fin (r + 1)) (U : Submodule ℂ (RadSp k r z z' π π')) (hI : IntLevOn μ i U)
    (c : Fin r → ℂ) (hc : c ∈ OmX r) : StarSubalgebra ℂ (Pr (RadSp k r z z' π π')) where
  carrier := {a | (∀ Φ ∈ U, a.1 Φ ∈ U) ∧ (∀ Φ ∈ U, a.2.unop Φ ∈ U) ∧
    ∀ Φ ∈ U, ∀ Ψ ∈ U, pairLev μ i (a.1 Φ) Ψ c = pairLev μ i Φ (a.2.unop Ψ) c}
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha⟩ ⟨hb1, hb2, hb⟩
    refine ⟨fun Φ hΦ => ha1 _ (hb1 Φ hΦ), fun Φ hΦ => hb2 _ (ha2 Φ hΦ), fun Φ hΦ Ψ hΨ => ?_⟩
    change pairLev μ i (a.1 (b.1 Φ)) Ψ c = pairLev μ i Φ (b.2.unop (a.2.unop Ψ)) c
    rw [ha _ (hb1 Φ hΦ) Ψ hΨ, hb Φ hΦ _ (ha2 Ψ hΨ)]
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha⟩ ⟨hb1, hb2, hb⟩
    refine ⟨fun Φ hΦ => U.add_mem (ha1 Φ hΦ) (hb1 Φ hΦ), fun Φ hΦ => U.add_mem (ha2 Φ hΦ) (hb2 Φ hΦ),
      fun Φ hΦ Ψ hΨ => ?_⟩
    change pairLev μ i (a.1 Φ + b.1 Φ) Ψ c = pairLev μ i Φ (a.2.unop Ψ + b.2.unop Ψ) c
    rw [pairLev_add_left hI hc (ha1 Φ hΦ) (hb1 Φ hΦ) hΨ, pairLev_add_right hI hc hΦ (ha2 Ψ hΨ) (hb2 Ψ hΨ),
      ha Φ hΦ Ψ hΨ, hb Φ hΦ Ψ hΨ]
  algebraMap_mem' := by
    intro a
    refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_, fun Φ _ Ψ _ => ?_⟩
    · rw [pr_alg_fst, Module.algebraMap_end_apply]; exact U.smul_mem a hΦ
    · rw [pr_alg_snd, Module.algebraMap_end_apply]; exact U.smul_mem _ hΦ
    · rw [pr_alg_fst, pr_alg_snd, Module.algebraMap_end_apply, Module.algebraMap_end_apply, pairLev_smul_left,
        pairLev_smul_right, Complex.conj_conj]
  star_mem' := by
    rintro a ⟨ha1, ha2, ha⟩
    refine ⟨ha2, ha1, fun Φ hΦ Ψ hΨ => ?_⟩
    change pairLev μ i (a.2.unop Φ) Ψ c = pairLev μ i Φ (a.1 Ψ) c
    rw [pairLev_swap (Φ := Ψ), ← ha Ψ hΨ Φ hΦ, ← pairLev_swap]
end Lev
section Top
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
end Top
end Formalism.FourierDecayAlt.P5.HerA


