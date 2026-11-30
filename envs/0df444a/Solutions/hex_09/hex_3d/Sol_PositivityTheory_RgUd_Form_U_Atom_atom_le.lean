-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.atom_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:47.976724+00:00
-- url     : https://prove2.me/submissions/70d61627-256f-4537-93e1-5c68a8de3c23

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_35.hex_eb.Thm_PositivityTheory_RgUd_Form_U_Atom_q_le
import Theorems.hex_f5.hex_5d.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_tendsto
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir Filter Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
local notation "P" => avg (1 : AddChar k Circle) h π 0
local notation "LT" => {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}
variable (hπ : IsSmooth π) (hpsd : IsPsd B) (hB : MirEq π (m + 1) h s B)
include hπ hpsd hB
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution (v : V) : (atomForm hπ hpsd hB v v).re ≤ (B v v).re :=
  le_of_tendsto' ((Complex.continuous_re.tendsto _).comp (atom_tendsto hπ hpsd hB v v))
    fun A => q_le hπ hpsd hB A v
end PositivityTheory.RgUd.Form.U.Atom
