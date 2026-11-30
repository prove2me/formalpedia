-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.avg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:26:49.48671+00:00
-- url     : https://prove2.me/submissions/1fa03152-731e-4b76-9278-9cea217a3edd

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Theorems.hex_c4.hex_58.Thm_PositivityTheory_RgUd_Form_U_Atom_inv_smul_eq_of_smul_eq_alt
import Theorems.hex_de.hex_c1.Thm_PositivityTheory_RgUd_Form_U_Atom_avgF_add
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d1.hex_43.Thm_GlobalTheory_CompanionTheory_Transversal_card_smul_sum_eq
import Theorems.hex_70.hex_36.Thm_PositivityTheory_RgUd_Form_U_Atom_card_smul_sum_eq
import Theorems.hex_b5.hex_81.Thm_PositivityTheory_RgUd_Form_U_Atom_transversal_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
  (ψ : AddChar k Circle)
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution {ξ : Fin (m + 1) → k} {A : AddSubgroup (Fin (m + 1) → k)} {v : V}
    {p : AddSubgroup (Fin (m + 1) → k) × Finset (Fin (m + 1) → k)} (hp : AvgData ψ h π ξ A v p) :
    avg ψ h π ξ A v = ((p.2.card : ℂ)⁻¹) •
      ∑ t ∈ p.2, (starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) • π (colEl k m N h t) v := by
  have hd : ∃ p, AvgData ψ h π ξ A v p := ⟨p, hp⟩
  rw [avg, dif_pos hd]
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := hd.choose_spec
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := hp
  have key := card_smul_sum_eq hq1 hp1 hq5 hq6 hp5 hp6
    (fun t => (starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) • π (colEl k m N h t) v)
    (fun a b hb => avgF_add h π ψ a b (hq3 b hb) (hq4 b hb)) (fun a b hb => avgF_add h π ψ a b (hp3 b hb) (hp4 b hb))
  have hcq : (hd.choose.2.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (transversal_nonempty hq6).card_pos.ne'
  have hcp : (p.2.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (transversal_nonempty hp6).card_pos.ne'
  exact inv_smul_eq_of_smul_eq_alt hcq hcp key
end PositivityTheory.RgUd.Form.U.Atom
