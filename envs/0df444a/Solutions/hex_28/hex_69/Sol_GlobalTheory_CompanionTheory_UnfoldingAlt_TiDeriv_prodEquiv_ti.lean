-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv.prodEquiv_ti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:38.696796+00:00
-- url     : https://prove2.me/submissions/331355a1-1b0b-4cfb-b54d-b61da08c5e4d

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_cf.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInv
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv
theorem _root_.solution (g : G3) : AdelicGLn.prodEquiv ℚ 3 (ti g) =
    (ti (AdelicGLn.prodEquiv ℚ 3 g).1, ti (AdelicGLn.prodEquiv ℚ 3 g).2) := by
  have e : (AdelicGLn.prodEquiv ℚ 3 g)⁻¹ = AdelicGLn.prodEquiv ℚ 3 g⁻¹ := (map_inv _ _).symm
  have e1 : ((AdelicGLn.prodEquiv ℚ 3 g).1)⁻¹ = (AdelicGLn.prodEquiv ℚ 3 g⁻¹).1 := congrArg Prod.fst e
  have e2 : ((AdelicGLn.prodEquiv ℚ 3 g).2)⁻¹ = (AdelicGLn.prodEquiv ℚ 3 g⁻¹).2 := congrArg Prod.snd e
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · refine Matrix.ext fun a b => ?_
    change (Units.val (g⁻¹ : G3) b a).1 = Units.val ((AdelicGLn.prodEquiv ℚ 3 g).1)⁻¹ b a
    rw [e1]; rfl
  · refine Matrix.ext fun a b => ?_
    change (Units.val (g⁻¹ : G3) b a).2 = Units.val ((AdelicGLn.prodEquiv ℚ 3 g).2)⁻¹ b a
    rw [e2]; rfl
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv
