-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SubEigIrr.subEig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:24:42.195238+00:00
-- url     : https://prove2.me/submissions/be2bed5f-e1ed-4c17-8ba6-628faa1d0e41

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_e7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfEigencharacter
import Definitions.hex_67.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubEigenTailHecke
import Theorems.hex_30.hex_e3.Thm_GlobalTheory_CompanionTheory_SubEigIrr_mem_fixed_iff
import Theorems.hex_98.hex_6d.Thm_GlobalTheory_CompanionTheory_SubEigIrr_hkS_map
import Theorems.hex_89.hex_1e.Thm_GlobalTheory_CompanionTheory_SubEig_cyc_gen
import Theorems.hex_75.hex_73.Thm_GlobalTheory_CompanionTheory_SubEig_exists_max_avoid
import Theorems.hex_6e.hex_39.Thm_GlobalTheory_CompanionTheory_SubEig_quot_irred
import Theorems.hex_7b.hex_90.Thm_GlobalTheory_CompanionTheory_SubEig_smooth_quot
import Theorems.hex_19.hex_bc.Thm_GlobalTheory_CompanionTheory_SubEig_smooth_sub
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fd.hex_de.Thm_UpperTheory_Reformulated_B_Gwb5_smooth_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep PositivityTheory.Rg.BcB.F.Tail.PExp GlobalTheory.CompanionTheory.SubEig
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SubEigIrr
namespace GlobalTheory.CompanionTheory.SubEigIrr
theorem _root_.solution : SubEig := by
  intro G _ _ _ V _ _ ρ hρ K X f e hfin u hu hu0 heig
  let S := cyc ρ u
  let u' : S.toSubmodule := ⟨u, mem_cyc ρ u⟩
  have hu' : u' ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  obtain ⟨T, huT, hmax⟩ := exists_max_avoid S.toRepresentation hu'
  have hst : ∀ g, T.toSubmodule ≤ T.toSubmodule.comap (S.toRepresentation g) :=
    fun g _ hv => T.apply_mem_toSubmodule g hv
  let τ := S.toRepresentation.quotient T.toSubmodule hst
  have hirr : τ.IsIrreducible := quot_irred S.toRepresentation T huT hmax (cyc_gen ρ u) hst
  have hsm : IsSmooth τ := smooth_quot (smooth_sub hρ S) _ hst
  let p := mkI S.toRepresentation T.toSubmodule hst
  let w : S.toSubmodule ⧸ T.toSubmodule := p u'
  have hw0 : w ≠ 0 := by
    show (Submodule.Quotient.mk u' : S.toSubmodule ⧸ T.toSubmodule) ≠ 0
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  have hsub : IsSubquotient τ ρ := by
    refine ⟨S, p, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨x, rfl⟩
  refine ⟨⟨_, τ, hsm, hirr⟩, hsub, w, ?_, hw0, fun x => ?_⟩
  · refine mem_fixed_iff.2 fun k hk => ?_
    have hh' : S.toRepresentation k u' = u' := Subtype.ext (mem_fixed_iff.1 hu k hk)
    have := p.isIntertwining _ _ k u'
    rw [hh'] at this
    exact this.symm
  · have h1 : hkS S.toRepresentation K (f x) u' = e x • u' := by
      apply Subtype.ext
      have := hkS_map (inclI S) K (f x) (hfin x) u'
      exact this.trans (heig x)
    have := hkS_map p K (f x) (hfin x) u'
    rw [h1, map_smul] at this
    exact this.symm
end GlobalTheory.CompanionTheory.SubEigIrr
