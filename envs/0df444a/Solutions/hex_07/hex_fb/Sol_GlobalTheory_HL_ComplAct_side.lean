-- Prove2me | solution 1 for GlobalTheory.HL.ComplAct.side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:35:28.352729+00:00
-- url     : https://prove2.me/submissions/e7d6edfb-e221-4c7c-aa09-6deb01c86884

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_49.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeUnipotentTranslateStandardStatement
import Definitions.hex_e7.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnessesStatement
import Definitions.hex_b2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesComplementUnitaryActsOnTerms
import Theorems.hex_61.hex_c0.Thm_GlobalTheory_HL_ComplAct_mem_smul
import Theorems.hex_85.hex_04.Thm_GlobalTheory_HL_ComplAct_isSD_smul
import Theorems.hex_10.hex_fe.Thm_GlobalTheory_HL_ComplAct_spanTo_mono
import Theorems.hex_34.hex_5a.Thm_GlobalTheory_HL_ComplAct_nof_mem
import Theorems.hex_3b.hex_24.Thm_GlobalTheory_HL_ComplAct_perp_map
import Theorems.hex_3d.hex_62.Thm_GlobalTheory_HL_ComplAct_inv_fix
import Theorems.hex_eb.hex_fc.Thm_GlobalTheory_HL_ComplAct_inner_iff
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6e.hex_f3.Thm_GlobalTheory_HL_FrameOnto_spanTo_mono
import Theorems.hex_f9.hex_f8.Thm_GlobalTheory_HL_StdLat_stdLat_spec
import Theorems.hex_49.hex_ee.Thm_GlobalTheory_T_selfDual_lattice_unipotent_translate_standard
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
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.ComplAct
open GlobalTheory.HL.Eichler GlobalTheory.HL.StdLat
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
variable [IsNonarchimedeanLocalField F] [CharZero F]
namespace GlobalTheory.HL.ComplAct
theorem _root_.solution {g : Fin (r + 1) → S.V} {gs : Fin r → S.V}
    (hg : (g = S.f ∧ gs = S.es) ∨ (g = S.f' ∧ gs = S.es')) {A : Submodule L.O S.V}
    (hA : S.IsInner g gs A) {n : S.GLV} (hn : n ∈ S.Nof g) {h : S.GLV} (hh : h ∈ isomG L S.Hm)
    (hfix : ∀ x ∈ S.spanTo g (r + 1), h x = x) :
    S.IsInner g gs (h • A) ∧ ∃ m ∈ S.Nof g, (∀ b, m (g b) = n (g b)) ∧
      h • n • S.stdLat g gs A = m • S.stdLat g gs (h • A) := by
  have hs := stdLat_spec L r k S g gs hg A hA
  have hi := (S.Nof g).inv_mem hn
  have hhi := (isomG L S.Hm).inv_mem hh
  have hfi : ∀ x ∈ S.spanTo g (r + 1), h⁻¹ x = x := fun x hx => inv_fix S (hfix x hx)
  have hsp : n • Submodule.span L.O (g '' {i | (i : ℕ) < r + 1}) =
      Submodule.span L.O (Set.range fun b => n (g b)) := by
    have hs : {i : Fin (r + 1) | (i : ℕ) < r + 1} = Set.univ := by
      ext i; simpa using i.2
    rw [Submodule.smul_span, hs, Set.image_univ, Set.smul_set_range]
    rfl
  obtain ⟨B, hB, m, hm, hmn, hL⟩ := GlobalTheory.T.selfDual_lattice_unipotent_translate_standard L r k S g gs hg (h • n • S.stdLat g gs A)
    (isSD_smul S hh (isSD_smul S hn.1.1 hs.1)) n hn (fun x => by
      rw [← hsp, mem_smul S n, ← hs.2.1 _ le_rfl, mem_smul, mem_smul]
      constructor
      · rintro ⟨h1, h2⟩
        rw [hfi x h2] at h1
        exact ⟨h1, nof_mem S hg hi h2⟩
      · rintro ⟨h1, h2⟩
        have h3 := nof_mem S hg hn h2
        have h4 : n (n⁻¹ x) = x := n.apply_symm_apply x
        rw [h4] at h3
        exact ⟨by rwa [hfi x h3], h3⟩)
  have hBA : B = h • A := by
    ext x
    rw [inner_iff S hg hB hm, ← hL, mem_smul, inner_iff S hg hA hn]
    constructor
    · rintro ⟨y, hy, h1, h2⟩
      refine ⟨h⁻¹ y, (mem_smul S h _ y).1 hy,
        perp_map S hhi (fun y hy => hfi y (spanTo_mono S g hy)) h1, ?_⟩
      rw [← map_sub, hfi _ (spanTo_mono S g h2)]; exact h2
    · rintro ⟨y, hy, h1, h2⟩
      refine ⟨h y, Submodule.smul_mem_pointwise_smul y h _ hy,
        perp_map S hh (fun y hy => hfix y (spanTo_mono S g hy)) h1, ?_⟩
      have h4 : h (h⁻¹ x) = x := h.apply_symm_apply x
      have h5 := hfix _ (spanTo_mono S g h2)
      rw [map_sub, h4] at h5
      rw [h5]; exact h2
  subst hBA
  exact ⟨hB, m, hm, hmn, hL⟩
end GlobalTheory.HL.ComplAct
