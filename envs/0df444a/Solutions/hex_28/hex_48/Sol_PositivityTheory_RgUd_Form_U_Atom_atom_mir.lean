-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.atom_mir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:56:27.25404+00:00
-- url     : https://prove2.me/submissions/84fe376b-7b5a-4b88-9b1b-89ce7b9f63a9

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_cd.hex_0a.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_colEl
import Theorems.hex_e7.hex_a5.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_colEl_right
import Theorems.hex_75.hex_28.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_gl
import Theorems.hex_9b.hex_ac.Thm_PositivityTheory_RgUd_Form_U_Atom_mir_decomp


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
theorem _root_.solution : MirEq π (m + 1) h s (atomForm hπ hpsd hB) := by
  intro p hp v w
  obtain ⟨x, g, e, hdet⟩ := mir_decomp m N h p hp
  show atomForm hπ hpsd hB (π (blkAt k (m + 2) N h p) v) (π (blkAt k (m + 2) N h p) w) = _
  rw [hdet, e, map_mul, Module.End.mul_apply, Module.End.mul_apply, atom_colEl, atom_colEl_right, atom_gl]
end PositivityTheory.RgUd.Form.U.Atom
