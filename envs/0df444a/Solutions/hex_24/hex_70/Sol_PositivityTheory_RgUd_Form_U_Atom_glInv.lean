-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.glInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:03:30.118429+00:00
-- url     : https://prove2.me/submissions/73d3bd69-e85e-43b3-bf1c-57912979591d

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_ac.hex_80.Thm_P2M_PositivityTheory_RgUd_Form_U_Atom_glEmb_mem_Mir__c56aae50e2b1
import Theorems.hex_e7.hex_ef.Thm_PositivityTheory_RgUd_Form_U_Atom_blkAt_glEmb
import Theorems.hex_f3.hex_88.Thm_PositivityTheory_RgUd_Form_U_Atom_det_glEmb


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
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution (hB : MirEq π (m + 1) h s B) (g : GL (Fin (m + 1)) k) (v w : V) :
    B (π (blkAt k (m + 1) N (by omega) g) v) (π (blkAt k (m + 1) N (by omega) g) w) =
      ((nabs k (Matrix.GeneralLinearGroup.det g) ^ s : ℝ) : ℂ) * B v w := by
  have := hB (glEmb k (m + 1) g) (glEmb_mem_Mir' m g) v w
  rw [det_glEmb, blkAt_glEmb] at this
  exact this
end PositivityTheory.RgUd.Form.U.Atom
