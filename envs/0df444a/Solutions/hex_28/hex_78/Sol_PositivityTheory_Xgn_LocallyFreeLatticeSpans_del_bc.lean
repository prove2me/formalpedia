-- Prove2me | solution 1 for PositivityTheory.Xgn.LocallyFreeLatticeSpans.del_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:58:51.017108+00:00
-- url     : https://prove2.me/submissions/db222f07-e7a5-4e40-8509-882d0a6bcdb3

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Theorems.hex_e1.hex_46.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_locFree_std
import Theorems.hex_4c.hex_0f.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_locFree_div
import Theorems.hex_3d.hex_70.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_sec_fst
import Theorems.hex_82.hex_ee.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_sec_snd
import Theorems.hex_eb.hex_5a.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_fst
import Theorems.hex_27.hex_20.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_snd
import Theorems.hex_e0.hex_58.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_ker_fst
import Theorems.hex_87.hex_6d.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_ker_snd
import Theorems.hex_ca.hex_25.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_div
import Theorems.hex_a6.hex_71.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_std
import Theorems.hex_75.hex_bf.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_isBC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LocallyFreeLatticeSpans
open PositivityTheory.Xgn.A_graph_restrict_bc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [Fintype F] {n : ℕ}
  {Sg : Type} {r s : Sg → ℕ} {D : LieLatticeData Ω F n Sg r s} {R : Subalgebra o Ω} {p : ℕ} {w : Ω}
  {C : Type} [Field C] [Algebra o C] [Algebra Ω C] {RC : Subalgebra o C}
namespace PositivityTheory.Xgn.LocallyFreeLatticeSpans
theorem _root_.solution (hD : D.Base R p w) (hw0 : w ≠ 0) (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC) (τ : Sg) :
    (∀ b, (∃ c, (b, c) ∈ (D.bc RC).Del τ) ↔ algebraMap Ω C w • b ∈ stdLat RC _) ∧
    (∀ c, (∃ b, (b, c) ∈ (D.bc RC).Del τ) ↔ algebraMap Ω C w • c ∈ (D.bc RC).omHT τ) ∧
    (∀ c, (0, c) ∈ (D.bc RC).Del τ ↔ c ∈ (D.bc RC).omHT τ) ∧
    ∀ b, (b, 0) ∈ (D.bc RC).Del τ ↔ ∃ a, (a, b) ∈ (D.bc RC).Gam τ := by
  have hstd := locFree_div R hw0 (locFree_std R n)
  obtain ⟨d1, d2, d3, d4⟩ := hD.del τ
  obtain ⟨-, -, -, fH⟩ := hD.free τ
  have sD : ∀ a ∈ R, ∀ v ∈ D.Del τ, a • v ∈ D.Del τ := fun a ha => (hD.stable τ a ha).2.1
  dsimp only [LieLatticeData.bc]
  refine ⟨fun b => ?_, fun y => ?_, fun y => ?_, fun b => ?_⟩
  · rw [← span_std RC R hR (Fin n)]
    exact (span_fst RC (bcMap Ω C _) (bcMap Ω C _) (D.Del τ) (divLat w (stdLat R (Fin n))) d1
      b).trans (span_div RC (bcMap Ω C _) hw0 (stdLat R (Fin n)) b)
  · exact (span_snd RC (bcMap Ω C _) (bcMap Ω C _) (D.Del τ) (divLat w (D.omHT τ)) d2 y).trans
      (span_div RC (bcMap Ω C _) hw0 (D.omHT τ) y)
  · exact span_ker_fst RC (bcMap Ω C _) (bcMap Ω C _) (isBC Ω C _) (D.Del τ)
      (sec_fst R (D.Del τ) sD LinearMap.id _ hstd (fun v hv => (d1 v).2 hv)
        fun v z h => ⟨(d1 v).1 ⟨z, h⟩, rfl⟩) (D.omHT τ) d3 y
  · exact (span_ker_snd RC (bcMap Ω C _) (bcMap Ω C _) (isBC Ω C _) (D.Del τ)
      (sec_snd R (D.Del τ) sD _ (locFree_div R hw0 fH) d2) {z | ∃ a, (a, z) ∈ D.Gam τ} d4 b).trans
      (span_snd RC (bcMap Ω C _) (bcMap Ω C _) (D.Gam τ) {z | ∃ a, (a, z) ∈ D.Gam τ}
        (fun _ => Iff.rfl) b).symm
end PositivityTheory.Xgn.LocallyFreeLatticeSpans
