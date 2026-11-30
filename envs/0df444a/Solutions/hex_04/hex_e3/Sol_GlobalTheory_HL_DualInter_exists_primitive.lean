-- Prove2me | solution 1 for GlobalTheory.HL.DualInter.exists_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:39:16.243144+00:00
-- url     : https://prove2.me/submissions/00614396-8f74-486e-83e7-f320ef4e941f

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_82.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualInterSelfDualHermitianLatticeSubspace
import Theorems.hex_bd.hex_9f.Thm_GlobalTheory_HL_DualInter_smul_l
import Theorems.hex_7d.hex_c6.Thm_GlobalTheory_HL_DualInter_smul_r
import Theorems.hex_75.hex_9b.Thm_GlobalTheory_HL_DualInter_cj_hf
import Theorems.hex_20.hex_02.Thm_GlobalTheory_HL_DualInter_eq_zero_of_hf
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_HL_DualInter_hf_eq_zero_of_span
import Theorems.hex_5f.hex_af.Thm_GlobalTheory_HL_DualInter_exists_denom_fg
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_27.Thm_GlobalTheory_UnramOrder_order_facts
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
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.DualInter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable (L : LocE F E) {n : ℕ} (Hm : Matrix (Fin n) (Fin n) E)
variable {L Hm}
variable [IsNonarchimedeanLocalField F]
namespace GlobalTheory.HL.DualInter
theorem _root_.solution [CharZero F] (h : IsHermND L Hm) {Λ : Submodule L.O (Fin n → E)}
    (hΛ : IsSD L Hm Λ) {y : Fin n → E} (hy : ∀ s : E, s • y = 0 → s = 0) :
    ∃ t : E, IsUnit t ∧ t • y ∈ Λ ∧ ∃ c ∈ Λ, hf L Hm (t • y) c = 1 := by
  have := L.free
  have : Module.Finite F E := Module.finite_of_finrank_pos (by rw [L.rank]; omega)
  have : IsArtinianRing E := IsArtinianRing.of_finite F E
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hP : IsPrincipalIdealRing L.O := (GlobalTheory.UnramOrder.order_facts L ϖ hϖ).2.2.2.1
  obtain ⟨d, -, hd, hdx⟩ := exists_denom_fg (Hm := Hm) hΛ.1.1 y
  let I : Ideal L.O :=
    { carrier := {r | ∃ x ∈ Λ, (r : E) = d * hf L Hm x y}
      zero_mem' := ⟨0, Λ.zero_mem, by simp [hf]⟩
      add_mem' := by
        rintro r s ⟨a, ha, hr⟩ ⟨b, hb, hs⟩
        refine ⟨a + b, Λ.add_mem ha hb, ?_⟩
        have : hf L Hm (a + b) y = hf L Hm a y + hf L Hm b y := (hfL L Hm y).map_add a b
        rw [this, Subring.coe_add, hr, hs, mul_add]
      smul_mem' := by
        rintro s r ⟨a, ha, hr⟩
        refine ⟨s • a, Λ.smul_mem s ha, ?_⟩
        have : hf L Hm (s • a) y = s * hf L Hm a y := smul_l L Hm s a y
        rw [this, smul_eq_mul, Subring.coe_mul, hr, mul_left_comm] }
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  obtain ⟨c, hc, hgc⟩ : g ∈ I := by rw [hg]; exact Submodule.mem_span_singleton_self g
  have hdiv : ∀ x ∈ Λ, ∃ r ∈ L.O, hf L Hm x y = r * hf L Hm c y := by
    intro x hx
    have : (⟨_, hdx x hx⟩ : L.O) ∈ I := ⟨x, hx, rfl⟩
    rw [hg] at this
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
    have hr' : (r : E) * g = d * hf L Hm x y := congrArg Subtype.val hr
    refine ⟨r, r.2, hd.mul_left_cancel ?_⟩
    rw [← hr', hgc]; ring
  have hu : IsUnit (hf L Hm c y) := by
    refine IsArtinianRing.isUnit_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_right.2 ?_)
    intro s hs
    have h1 : L.cj s • y = 0 := eq_zero_of_hf h fun x =>
      hf_eq_zero_of_span (S := Λ) (fun z hz => by
        obtain ⟨r, -, hr⟩ := hdiv z hz
        rw [smul_r, L.cj_cj, hr, mul_left_comm, hs, mul_zero]) x (by rw [hΛ.1.2]; trivial)
    exact L.cj.injective (by simpa using hy _ h1)
  obtain ⟨u, hu'⟩ := hu.exists_left_inv
  refine ⟨L.cj u, (IsUnit.of_mul_eq_one _ hu').map _, (hΛ.2 _).1 fun x hx => ?_, c, hc, ?_⟩
  · obtain ⟨r, hr0, hr⟩ := hdiv x hx
    rw [smul_r, L.cj_cj, hr, mul_left_comm, hu', mul_one]
    exact hr0
  · rw [← cj_hf h, smul_r, L.cj_cj, hu', map_one]
end GlobalTheory.HL.DualInter
