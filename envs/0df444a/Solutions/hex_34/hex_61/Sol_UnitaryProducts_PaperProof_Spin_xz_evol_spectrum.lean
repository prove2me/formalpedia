-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.xz_evol_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:23:32.332689+00:00
-- url     : https://prove2.me/submissions/43318b45-d49e-437d-bb23-56915af34c2d

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_5e.hex_ba.Thm_UnitaryProducts_PaperProof_Spin_evol_spectrum
public import Theorems.hex_cd.hex_2f.Thm_UnitaryProducts_PaperProof_Spin_xz_relations
public import Theorems.hex_ed.hex_59.Thm_UnitaryProducts_PaperProof_Spin_xz_spectrum

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (a b : ℝ) :
    spectrum ℂ (evol (xz a b) (1 / 2)) =
      {Complex.exp (-I * ((Real.sqrt (a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ)),
        Complex.exp (I * ((Real.sqrt (a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ))} := by
  rw [evol_spectrum _ (xz_relations a b).1, xz_spectrum, Set.image_pair]
  congr 2 <;> push_cast <;> ring
end UnitaryProducts.PaperProof.Spin
