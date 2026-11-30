-- Prove2me | solution 1 for GlobalTheory.ResDual.Tmat_map_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:31:58.422163+00:00
-- url     : https://prove2.me/submissions/aa4360d6-eb26-485c-a3cd-fcbd06ca6868

import Mathlib
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityFiniteDiscreteModulesStatement
import Definitions.hex_09.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDualBlochKatoOfOrthogonalResidualStatement
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBlochKatoLatticeDualOrthogonalStatement
import Definitions.hex_d0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBaseChangeCoefficientFieldStatement
import Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetupStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_6a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerFinrankEqDual
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
open GlobalTheory GlobalTheory.ResDual
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.ResDual
theorem _root_.solution (i : X.Tw) (s : X.Sig i) (g : GE N) :
    (Tmat i s g).map (IsLocalRing.residue (X.O0 i)) =
      IsLocalRing.residue (X.O0 i) (((chiS i s g)⁻¹ : (X.O0 i)ˣ) : X.O0 i) • rbar X i s g := by
  rw [Tmat, Matrix.map_smul' _ _ _ (map_mul _)]
  rfl
end GlobalTheory.ResDual
