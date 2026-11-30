-- Prove2me | solution 1 for PIW.MassDataColumns.hYc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:04:49.852017+00:00
-- url     : https://prove2.me/submissions/9babe92b-2112-4a43-b06a-8741fc8b9db3

import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt
import Definitions.hex_3a.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjMulVecZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_23.hex_1d.Thm_MassDataIdxRed_glRed_coe
import Theorems.hex_f7.hex_47.Thm_PIW_MassDataColumns_crd_mulVec
import Theorems.hex_54.hex_a4.Thm_PIW_MassDataColumns_hEmbGL_val
import Theorems.hex_40.hex_44.Thm_PIW_MassDataColumns_hEmb_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (u : D.what₂.Word) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
    (Q : GL (Idx D.R.rS D.R.k) (FpX X p)) (ψ : KvA X p.1 →* GL (Idx D.R.rS D.R.k) (Op X p))
    (hform : ∀ x : KvA X p.1, ((MassDataIdxRed.glRed (algebraMap (Op X p) (FpX X p)) (ψ x) : GL (Idx D.R.rS D.R.k) (FpX X p)) :
        Matrix (Idx D.R.rS D.R.k) (Idx D.R.rS D.R.k) (FpX X p)) =
      ((Q⁻¹ : GL (Idx D.R.rS D.R.k) (FpX X p)) : Matrix (Idx D.R.rS D.R.k) (Idx D.R.rS D.R.k) (FpX X p)) *
        Matrix.reindex (idxEquiv X) (idxEquiv X) (cmp1 X.B.I.cm.sig X.B.I.J θ (x : HAp X p)) *
        (Q : Matrix (Idx D.R.rS D.R.k) (Idx D.R.rS D.R.k) (FpX X p)))
    (x : KvH X u p.1) (B : GL (Fin D.R.k) (Op X p)) (hB : ψ (inclH X u p x) = hEmbGL D.R.rS D.R.k B)
    (v : Fin X.B.I.n → TpX X p) :
    crd X p θ Q ((Ymat X u p x : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ v) =
      hEmb D.R.rS ((B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)).map (algebraMap (Op X p) (FpX X p))) *ᵥ
        crd X p θ Q v := by
  rw [crd_mulVec]
  congr 1
  have h1 := hform (inclH X u p x)
  rw [hB, MassDataIdxRed.glRed_coe, hEmbGL_val, hEmb_map] at h1
  rw [h1]
  rfl
end PIW.MassDataColumns
