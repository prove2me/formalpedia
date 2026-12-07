-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiArch.tiA_expG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:22.29151+00:00
-- url     : https://prove2.me/submissions/6408dea0-4a15-4347-b908-45b4ae4a30ee

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_65.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInv
import Theorems.hex_a8.hex_f8.Thm_GlobalTheory_CompanionTheory_TiArch_tr_neg
import Theorems.hex_8f.hex_15.Thm_GlobalTheory_CompanionTheory_TiArch_tr_exp
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_CompanionTheory_TiArch_coe_tiA
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiArch
open scoped ContDiff
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TiArch
theorem _root_.solution (Y : archLie K n) :
    tiA ((isExpLieAlgebra K n).expG Y) = (isExpLieAlgebra K n).expG (dtiA Y) := by
  apply Subtype.ext
  apply Units.ext
  have h : ((((isExpLieAlgebra K n).expG Y : archGroup K n) : (ArchMatrix K n)ˣ)⁻¹ : (ArchMatrix K n)ˣ) =
      (((isExpLieAlgebra K n).expG (-Y) : archGroup K n) : (ArchMatrix K n)ˣ) := by
    rw [IsExpLieAlgebra.expG_neg]; rfl
  rw [coe_tiA, h]
  show tr (NormedSpace.exp (-(Y : ArchMatrix K n))) = NormedSpace.exp (-tr (Y : ArchMatrix K n))
  rw [← tr_exp, tr_neg]
end GlobalTheory.CompanionTheory.TiArch
