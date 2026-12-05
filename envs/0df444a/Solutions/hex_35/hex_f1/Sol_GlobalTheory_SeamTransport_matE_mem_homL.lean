-- Prove2me | solution 1 for GlobalTheory.SeamTransport.matE_mem_homL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:28:46.626713+00:00
-- url     : https://prove2.me/submissions/75b1cfcc-29e9-4518-b75a-efb1615b7d3a

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_ac.hex_9f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_ZeroDimA
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespond
import Theorems.hex_28.hex_a6.Thm_GlobalTheory_SeamTransport_matE_mulVec
import Theorems.hex_ef.hex_b0.Thm_GlobalTheory_SeamTransport_mem_lat
import Theorems.hex_32.hex_34.Thm_GlobalTheory_ThetaLatImage_mem_homL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory.IdealTransport GlobalTheory.ThetaLatImage
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SeamTransport
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
theorem solution (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (x : HomE X.E a b) :
    matE s a b x ∈ TaylorLogMetric.homL D (s.lat N) (s.lat N') ↔ x ∈ homO N N' := by
  rw [mem_homL]
  constructor
  · intro H y hy
    have := H (fun j => s.iE (y j)) ((mem_lat s N _).2 (by simpa using hy))
    rw [matE_mulVec, mem_lat] at this
    simpa using this
  · intro H v hv
    have hv' : v = fun i => s.iE (s.iE.symm (v i)) := by simp
    rw [hv', matE_mulVec, mem_lat]
    simpa using H _ ((mem_lat s N _).1 hv)
