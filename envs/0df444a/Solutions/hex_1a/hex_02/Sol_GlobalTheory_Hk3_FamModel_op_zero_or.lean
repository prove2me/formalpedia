-- Prove2me | solution 1 for GlobalTheory.Hk3.FamModel.op_zero_or
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:06:23.998978+00:00
-- url     : https://prove2.me/submissions/6ed41737-e002-46c4-a5b3-36ef965b04df

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdAllAway
import Definitions.hex_64.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotGoodGenericSign
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Theorems.hex_f4.hex_bb.Thm_Formalism_L2_Col_heckeI_op_apply
import Theorems.hex_b2.hex_4b.Thm_GlobalTheory_Hk3_FamModel_nb_congr
import Theorems.hex_f9.hex_7a.Thm_GlobalTheory_InertRank_two_mul_length_le
import Theorems.hex_45.hex_df.Thm_GlobalTheory_InertTypeIso_inType_iso_sorted_pos
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
section HeckeI
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
private theorem portHelpera22125e03350 (c : DecoPts S E n ST SG) (P : Ideal (𝓞 E)) (s : List ℕ) (d e : S.D) :
    e ∈ c.nbI P s d ↔ c.pts e ∈ (c.pts d).inertNb P s := by
  unfold DecoPts.nbI
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
end HeckeI
end Formalism.L2.Col
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.FamModel
open Formalism.L2.Col

theorem solution {K : Type} [Field K] [NumberField K] [StarRing K] {E : Type} [Field E] [NumberField E]
    [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : Col.GSD K} (c : Col.DecoPts S E n ST SG)
    (P : HeightOneSpectrum (𝓞 E)) (s : List ℕ) :
    (Col.heckeI c P.asIdeal s).op = 0 ∨ ∃ y, Col.InertTypeOk n y ∧ (Col.heckeI c P.asIdeal s).op = (Col.heckeI c P.asIdeal y).op := by
  obtain ⟨y, hy₁, hy₂, ⟨f⟩⟩ := GlobalTheory.InertTypeIso.inType_iso_sorted_pos P.asIdeal s
  have hnb : ∀ d, c.nbI P.asIdeal s d = c.nbI P.asIdeal y d := by
    intro d
    rw [DecoPts.nbI, DecoPts.nbI, DecoSet.inertNb, DecoSet.inertNb, nb_congr f]
  have hop : (Col.heckeI c P.asIdeal s).op = (Col.heckeI c P.asIdeal y).op := by
    refine LinearMap.ext fun φ => Subtype.ext (funext fun d => ?_)
    rw [heckeI_op_apply, heckeI_op_apply, hnb]
  by_cases hlen : 2 * y.length ≤ n
  · exact Or.inr ⟨y, ⟨hy₁, hy₂, hlen⟩, hop⟩
  · left
    rw [hop]
    refine LinearMap.ext fun φ => Subtype.ext (funext fun d => ?_)
    rw [heckeI_op_apply]
    have hempty : c.nbI P.asIdeal y d = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he => hlen ?_
      rw [Formalism.L2.Col.portHelpera22125e03350, DecoSet.inertNb] at he
      split_ifs at he with hfin
      · exact GlobalTheory.InertRank.two_mul_length_le P y (c.pts d) (c.pts e) hy₂ (hfin.mem_toFinset.mp he)
      · simp at he
    simp [hempty]
