-- Prove2me | solution 1 for PositivityTheory.Xgn.character_data_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:07:06.555001+00:00
-- url     : https://prove2.me/submissions/71ecbbfa-14ca-486a-87fa-df857eedfcab

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Theorems.hex_ca.hex_25.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_div
import Theorems.hex_98.hex_4c.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_mul
import Theorems.hex_90.hex_df.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_mono
import Theorems.hex_a6.hex_71.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_std
import Theorems.hex_75.hex_bf.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_isBC
import Theorems.hex_b9.hex_e8.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_gam_bc
import Theorems.hex_28.hex_78.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_del_bc
import Theorems.hex_bf.hex_d3.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_th_bc
import Theorems.hex_75.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_locFree_baseChange
import Theorems.hex_91.hex_88.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_mem_span
import Theorems.hex_2a.hex_22.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory.Xgn.A_graph_restrict_bc PositivityTheory.Xgn.LocallyFreeLatticeSpans
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → ∀ (C : Type) [Field C] [Algebra o C] [Algebra Ω C] [IsScalarTower o Ω C] (RC : Subalgebra o C), (∀ a ∈ R, algebraMap Ω C a ∈ RC) → CharData RC p (algebraMap Ω C w) (fun τ a => algebraMap Ω C (χ τ a)) ∧ (D.bc RC).Base RC p (algebraMap Ω C w) := by
  intro o Ω _ _ _ F _ _ _ n Sg r s D R p w χ hχ hD C _ _ _ _ RC hR
  obtain ⟨hp, hw, ⟨c, hc, hpc⟩, h01, hχ⟩ := hχ
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hp (by simpa using hpc)
  have hpC : algebraMap Ω C (p : Ω) = (p : C) := map_natCast _ p
  have fr := fun (ι : Type) [Finite ι] (N : ℕ) (L : AddSubgroup (ι → Ω)) (h : LocFree R N L) =>
    LocFreeBC.locFree_baseChange R RC hR (bcMap Ω C ι) (isBC Ω C ι) N L h
  refine ⟨⟨?_, hR w hw, ⟨_, hR c hc, ?_⟩, h01, fun τ => ⟨?_, ?_, fun a => hR _ ((hχ τ).2.2 a)⟩⟩,
    ⟨fr _ _ _ hD.freeM, ?_, ?_, ?_, fun τ => ?_, fun τ => ?_, fun τ a ha => ?_, gam_bc hD hw0 hR,
      del_bc hD hw0 hR, th_bc hD hR⟩⟩
  · rw [← hpC]
    simpa only [ne_eq, map_eq_zero] using hp
  · rw [← hpC, hpc, map_mul]
  · simp [(hχ τ).1]
  · simp [(hχ τ).2.1]
  · rw [← span_std RC R hR]
    exact span_mono RC _ hD.M_le
  · obtain ⟨m, hm⟩ := hD.le_M
    refine ⟨m, fun x hx => span_mono RC _ hm ?_⟩
    rw [span_mul, span_std RC R hR, map_pow, hpC]
    exact hx
  · refine mem_span ⟨1, hD.one_mem, ?_⟩
    funext j
    simp [bcMap]
  · obtain ⟨h1, h2, h3, h4⟩ := hD.free τ
    exact ⟨fr _ _ _ h1, fr _ _ _ h2, fr _ _ _ h3, fr _ _ _ h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hD.incl τ
    exact ⟨span_mono RC _ h1, fun x hx => (span_div RC _ hw0 _ x).1 (span_mono RC _ h2 hx),
      span_mono RC _ h3, fun x hx => (span_div RC _ hw0 _ x).1 (span_mono RC _ h4 hx)⟩
  · exact ⟨fun v hv => smul_mem ha hv, fun v hv => smul_mem ha hv, fun v hv => smul_mem ha hv⟩
end PositivityTheory.Xgn
