-- Prove2me | solution 1 for GlobalTheory.RawLiftTrans.heckeOn_mem_wall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:50.708512+00:00
-- url     : https://prove2.me/submissions/69e3f56e-68c3-4daa-837f-ce0d6a9bdeb3

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLawsStatement
import Definitions.hex_4f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffHeckePolyOfComplex
import Definitions.hex_91.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSumFundamentalDomain
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ae.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermitiStatement
import Definitions.hex_7a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormIntegralStarMulSqLeMulStatement
import Definitions.hex_3a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalDoubleCosetRepresentativesStatement
import Definitions.hex_f0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalHeckeSumPreservesPrincipalLevelFormsStatement
import Definitions.hex_7b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubleCosetHeckeSumPreservesPrincipalFormsStatement
import Definitions.hex_5e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormIntegralStarMulSqLe
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5e.hex_cc.Thm_GlobalTheory_T_local_hecke_sum_preserves_principal_level_forms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory GlobalTheory.RawLiftTrans
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m}
namespace GlobalTheory.RawLiftTrans
theorem _root_.solution (hLP : LevProd R i) (v : HeightOneSpectrum (𝓞 D.host.F)) (f : AE D) (hf : IsFinIdem D v f)
    (α : GA D (Wc D i)) (hα : SuppF (Wc D i) f α) (C : Finset (GA D (Wc D i))) (hC : ∀ γ ∈ C, SuppF (Wc D i) f γ)
    (hR : IsCosetRep (Wc D i) {k | k ∈ levW R i ∧ SuppF (Wc D i) f k} α C) (T : MMap (R.MW i (sg0 D A)))
    (hT : T ∈ R.Wall i (sg0 D A)) : heckeOn (R.MW i (sg0 D A)) C T ∈ R.Wall i (sg0 D A) :=
  GlobalTheory.T.local_hecke_sum_preserves_principal_level_forms hLP v f hf α hα C hC hR T hT
end GlobalTheory.RawLiftTrans
