-- Prove2me | solution 2 for GlobalTheory.St.G.Stabk.key1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:35:29.805418+00:00
-- url     : https://prove2.me/submissions/e0886d2f-c698-48ce-8bf5-42b9656c62b2

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_78.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinkUnique
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGram
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFacts
import Definitions.hex_d2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MiddleLatticeSelfDualAnisotropicPairingStatement
import Definitions.hex_63.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedColumnLatticeHasLevelAndDualGeneratorStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLattice
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_St_G_Stabk_ic_add
import Theorems.hex_63.hex_f1.Thm_GlobalTheory_St_G_Stabk_ic_smul
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_St_G_Stabk_isometry_fix_flagAnisotropicVector_of_fix_frame
import Theorems.hex_73.hex_7f.Thm_GlobalTheory_St_G_Stabk_key0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Stabk
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
variable {X u}
variable {wt} {ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F}
namespace GlobalTheory.St.G.Stabk
theorem _root_.solution (hι : IsAdeleIso X ιA) (h : Hfin X u)
    (Yc : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] Ad D.host.F))
    (hrep : ∀ x, X.B.I.fmat (h : X.B.I.Gf) *ᵥ embA X wt ιA x = embA X wt ιA (Yc *ᵥ x))
    (d : Fin (D.R.N 0) → D.host.E) (x₀ : (VS D).V) (a : D.host.E)
    (hd : Fintype.linearCombination D.host.E (qFr wt) d = x₀ + a • X.zu u) :
    embA X wt ιA ((Yc - 1) *ᵥ ratA d) = X.B.I.fmat (h : X.B.I.Gf) *ᵥ ic X x₀ - ic X x₀ := by
  rw [key0 hι h Yc hrep d]
  have e : ∑ j, d j • qFr wt j = x₀ + a • X.zu u := by
    rw [← hd, Fintype.linearCombination_apply]
  rw [e, ic_add, ic_smul, Matrix.mulVec_add, Matrix.mulVec_smul, isometry_fix_flagAnisotropicVector_of_fix_frame h]
  abel
end GlobalTheory.St.G.Stabk
