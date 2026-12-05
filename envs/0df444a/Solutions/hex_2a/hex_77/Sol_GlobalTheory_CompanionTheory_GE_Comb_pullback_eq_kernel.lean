-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Comb.pullback_eq_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:42:52.30297+00:00
-- url     : https://prove2.me/submissions/cf13f786-7342-489a-9018-8e57d814f817

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_ef.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobjectStatement
import Definitions.hex_27.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheavesStatement
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
theorem solution (D S : Subobject E) :
    (Subobject.pullback D.arrow).obj S = Subobject.mk (kernel.ι (D.arrow ≫ cokernel.π S.arrow)) := by
  have hp := Subobject.isPullback D.arrow S
  apply le_antisymm
  · refine Subobject.le_mk_of_comm (kernel.lift _ ((Subobject.pullback D.arrow).obj S).arrow ?_) ?_
    · rw [← Category.assoc, ← hp.w, Category.assoc, cokernel.condition, comp_zero]
    · simp
  · have hw : (kernel.ι (D.arrow ≫ cokernel.π S.arrow) ≫ D.arrow) ≫ cokernel.π S.arrow = 0 := by
      rw [Category.assoc, kernel.condition]
    let l := Abelian.monoLift S.arrow (kernel.ι (D.arrow ≫ cokernel.π S.arrow) ≫ D.arrow) hw
    refine Subobject.mk_le_of_comm (hp.lift l (kernel.ι _) ?_) (hp.lift_snd _ _ _)
    exact Abelian.monoLift_comp _ _ _
