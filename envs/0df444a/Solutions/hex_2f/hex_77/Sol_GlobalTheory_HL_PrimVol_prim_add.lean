-- Prove2me | solution 1 for GlobalTheory.HL.PrimVol.prim_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:09:39.453561+00:00
-- url     : https://prove2.me/submissions/9e895361-18f5-4519-8ec3-5324cbbb280e

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermLat
import Definitions.hex_c3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardPrimitiveTuplesHermitianGramModUniformizerStatement
import Definitions.hex_36.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthonormalBasisAndOneOrbit
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommensurableCosetUnionContentIndependentNonnegStatement
import Definitions.hex_9d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexTupleLatticeHermitianLatticeUniformizerStatement
import Definitions.hex_29.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveTuplesHermitianGramCosetContent
import Theorems.hex_c5.hex_d7.Thm_GlobalTheory_HL_PrimVol_form_add_left
import Theorems.hex_ee.hex_8f.Thm_GlobalTheory_HL_PrimVol_form_smul_left
import Theorems.hex_53.hex_c9.Thm_GlobalTheory_HL_PrimVol_form_sum_right
import Theorems.hex_6d.hex_0a.Thm_GlobalTheory_HL_PrimVol_smul_mem_lat
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.PrimVol
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E)
namespace GlobalTheory.HL.PrimVol
theorem _root_.solution {n m : ℕ} {Hm : Matrix (Fin n) (Fin n) E} {Λ : Submodule L.O (Fin n → E)}
    (hΛ : IsSD L Hm Λ) (hcj : ∀ x ∈ L.O, L.cj x ∈ L.O) {p : E} (hp : p ∈ L.O)
    (hu : ∀ c ∈ L.O, ∃ u ∈ L.O, (1 + p * c) * u = 1) {z w : Fin m → Fin n → E}
    (hz : IsPrimT L Hm Λ z) (hw : ∀ a, w a ∈ Λ) : IsPrimT L Hm Λ (z + p • w) := by
  obtain ⟨hz, y, hy, hzy⟩ := hz
  refine ⟨fun a => Λ.add_mem (hz a) (smul_mem_lat L hp (hw a)), ?_⟩
  let C : Matrix (Fin m) (Fin m) L.O := Matrix.of fun a b => ⟨hf L Hm (w a) (y b), (hΛ.2 _).2 (hy b) _ (hw a)⟩
  let p' : L.O := ⟨p, hp⟩
  have hdet : IsUnit (1 + p' • C).det := by
    obtain ⟨c, hc⟩ : ∃ c : L.O, (1 + p' • C).det = 1 + p' * c := by
      rw [Matrix.det_one_add_smul, sq, ← mul_assoc, add_assoc, ← add_mul, mul_comm _ p']
      exact ⟨_, rfl⟩
    obtain ⟨u, hu1, hu2⟩ := hu c c.2
    rw [hc]
    exact IsUnit.of_mul_eq_one (⟨u, hu1⟩ : L.O) (Subtype.ext hu2)
  set M := (1 + p' • C) with hM
  have hMv : ∀ a b, hf L Hm ((z + p • w) a) (y b) = (M a b : E) := by
    intro a b
    simp only [Pi.add_apply, Pi.smul_apply, form_add_left, form_smul_left, hzy, hM, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, C, p', Matrix.of_apply]
    split_ifs <;> simp
  refine ⟨fun b => ∑ c, L.cj (M⁻¹ c b : E) • y c, fun b => Λ.sum_mem fun c _ =>
    smul_mem_lat L (hcj _ (M⁻¹ c b).2) (hy c), fun a b => ?_⟩
  rw [form_sum_right]
  simp only [L.cj_cj, hMv]
  have h1 := congrArg (fun X : Matrix (Fin m) (Fin m) L.O => (X a b : E)) (Matrix.mul_nonsing_inv M hdet)
  simp only [Matrix.mul_apply, Matrix.one_apply] at h1
  push_cast at h1
  simp only [mul_comm ((M⁻¹ _ _ : L.O) : E)]
  rw [h1]
  split_ifs <;> simp
end GlobalTheory.HL.PrimVol
