-- Prove2me | Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnRealDatumFockCombinationLargeDepth
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnRealDatumFockCombinationLargeDepth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:21:15.877352+00:00
-- url     : https://prove2.me/theorems/119fda2d-a862-5c0d-9c9c-d5c9c20d876d
-- title:
--   Column Real Datum Fock Combination Large Depth
-- statement:
--   Definitions and structural lemmas for Column Real Datum Fock Combination Large Depth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnRealDatumFockCombinationLargeDepth.lean

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDefinitePeriodChangeOfMeasures
import Definitions.hex_ed.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpAttChrMu
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvariant
import Definitions.hex_a2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerFockMovedReal
import Definitions.hex_5d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftReductionToFockVectorsUniform
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CentralEigenThetaIsFockVectorBoundedDegree
import Definitions.hex_dc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmZeroRat
import Definitions.hex_9c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealCentreActsByCharacterOnIsotypicSlices
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_51.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvari
import Definitions.hex_c2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContAutRapidDecBoundedIntegrable
import Definitions.hex_39.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealComponentCentralDefiniteUnitaryEqUnitScalar
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_e5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientSpaceEndomorphismScalarSchur
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_d4.hex_fd.Thm_Formalism_FourierDecayAlt_P_WittOrthonormalBasis_onb
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_DefLift_AllPlus_cart
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_a7.hex_4e.Thm_GlobalTheory_Unf_VolExist_nonempty_vol
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.ColFockPf
section Generic
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
abbrev wv {V : HSp D} (x : DefSp V) (v : GlobalTheory.Unf.Vol V) : DefSp V := ⟨x.s, x.B, x.L, v⟩
end Generic
section Grid
open scoped ComplexOrder
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil)
def sp (j : ℕ) : DefSp (G.V (.top j)) :=
  ⟨W.cart (.top j), W.onb (.top j), G.Λ (.top j), (GlobalTheory.Unf.Inhab.nonempty_vol _).some⟩
variable (G) in

abbrev Pols : Type := ∀ j : ℕ, PolF D (G.V (.top (j + 1))).rank (G.V (.top j)).rank
variable (v : ∀ j : ℕ, WO (G.V (.top j)) (G.V (.top (j + 1))) → ℂ)
abbrev kd (t : T) (c : Combs G) (j : ℕ) : KerDat (G.V (.top j)) (G.V (.top (j + 1))) := ⟨W.om (.top t j), v j, c.1 j⟩
def Lp (M : Vol G) (t : T) (c : Combs G) (j : ℕ) (Q : Pols G) (φ : Fn G (.top 0)) : Fn G (.top j) :=
  liftP W M (colPath t j) (colFam t j fun i : Fin j => W.fock (.top t i) (comb W.ψ _ _ (c.1 i) (v i)) (Q i)) φ
def volT {M : Vol G} (hM : IsHaarDef M) {j : ℕ} (hj : j < D.R.m) : GlobalTheory.Unf.Vol (G.V (.top j)) :=
  ⟨M.ν (.top j), M.fd (.top j), (hM (.top j) hj.le fun e => by injection e; omega).1,
    (hM (.top j) hj.le fun e => by injection e; omega).2⟩
variable {v} (hv : ∀ t j, j < D.R.m → W.IsVac (.top t j) (v j))
include hv
variable (hre : ∀ t t' j, j < D.R.m → ∀ a ∈ GinfC _, ∀ b ∈ GinfC _, ∀ f, IsThetaFunO W.ψ _ _ f →
  W.om (.top t j) (a, b) f = W.om (.top t' j) (a, b) f) {C : BiFam G} (hC : IsRealFam W C) (t₀ : T)
include hre hC t₀
end Grid
section Col
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R)
end Col
end GlobalTheory.ColFockPf
end


