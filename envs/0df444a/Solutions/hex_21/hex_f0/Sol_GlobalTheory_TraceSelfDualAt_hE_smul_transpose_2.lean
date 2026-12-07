-- Prove2me | solution 2 for GlobalTheory.TraceSelfDualAt.hE_smul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:47.082204+00:00
-- url     : https://prove2.me/submissions/ab95a368-9eab-4a56-8bd5-32bfc909bc5f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_50.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLatticeLocalisedByDifferent
import Theorems.hex_94.hex_2f.Thm_PositivityTheory_ThKG_Loc_Iwa_hE_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.TraceSelfDualAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (δ : E) (x y : Fin n → E) :
    hE σ (δ • Jᵀ) x y = δ * form σ J y x := by
  first
  | exact (PositivityTheory.ThKG.Loc.Iwa.hE_smul δ J x y)
  | (intros; exact (PositivityTheory.ThKG.Loc.Iwa.hE_smul δ J x y))
  | (apply PositivityTheory.ThKG.Loc.Iwa.hE_smul <;> first | assumption | infer_instance)
