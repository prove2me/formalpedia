-- Prove2me | Definitions.hex_3c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSumLeOfLe
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSumLeOfLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:44:35.416776+00:00
-- url     : https://prove2.me/theorems/3cdf53cb-19ae-54e5-b036-5e526844ff30
-- title:
--   Norm Sum Le Of Le
-- statement:
--   Definitions and structural lemmas for Norm Sum Le Of Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormSumLeOfLe.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_c0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormEqOfMemClosure
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValCCuspOfSmul
import Definitions.hex_6d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupLatticeRationalFormMemLocalUnitBallStatement
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneTmulMemSupLatticeOfMemLocalUnitBallStatement
import Definitions.hex_91.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightVectorRealizationExistsStatement
import Definitions.hex_3a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisRationalFormsLocalUnitBallStatement
import Definitions.hex_00.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitBallFiniteUnramifiedDescentComplexPadicStatement
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteUnramifiedApproximationPadicStatement
import Definitions.hex_09.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserNormGapPadicEmbeddingStatement
import Definitions.hex_25.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisTer
import Theorems.hex_2c.hex_a8.Thm_GlobalTheory_ArcPull_IsArc_baseChange
import Theorems.hex_89.hex_e4.Thm_GlobalTheory_ArcQ_FrUniq_baseChange
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_QuadSymbol_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.GeoTie
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.GeoTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Core
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T1 : Type}
  {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T1 D.R.m} {T0 : CoreJ D} [Algebra T0.Q.c.F D.what₂.LL]
  {Rl : RealDat3 D A3 T0.Q.c.F} {cG : Formalism.L2.DIV.G0 Rl.Pg D.R.r ≃* G0g D.nd} {S : NX.RatDat D.ntw} (YS : NX.NExpRealS Rl cG S)
  {κ : ∀ j : Fin D.R.m, WeightFamilies.Wt D ((j : ℕ) + 1)} {v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec}
  (fw : FWTie T0 Rl.toRealDat κ v₀) {i : D.ntw.Tw} (iC : FractionRing (D.ntw.O i) →+* ℂ_[D.ntw.l i]) (b : Bool)
  (j : Fin D.R.m)
def coef {n : ℕ} (B : Module.Basis (Fin n) S.Ks (NX.FmK S ((j : ℕ) + 1))) (x : NX.Fm S i ((j : ℕ) + 1) b) (s : Fin n) :
    FractionRing (D.ntw.O i) :=
  (B.baseChange (NX.KB S i b)).repr x s
end Core
end GlobalTheory.GeoTie
namespace GlobalTheory.GeoTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Core2
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T1 : Type}
  {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T1 D.R.m} {T0 : CoreJ D} [Algebra T0.Q.c.F D.what₂.LL]
  {Rl : RealDat3 D A3 T0.Q.c.F} {cG : Formalism.L2.DIV.G0 Rl.Pg D.R.r ≃* G0g D.nd} {S : NX.RatDat D.ntw} (YS : NX.NExpRealS Rl cG S)
  {κ : ∀ j : Fin D.R.m, WeightFamilies.Wt D ((j : ℕ) + 1)} {v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec}
  (fw : FWTie T0 Rl.toRealDat κ v₀) {i : D.ntw.Tw} (iC : FractionRing (D.ntw.O i) →+* ℂ_[D.ntw.l i]) (b : Bool)
  (j : Fin D.R.m)
def oneK (f : NX.FmK S ((j : ℕ) + 1)) : NX.Fm S i ((j : ℕ) + 1) b := (1 : NX.KB S i b) ⊗ₜ[S.Ks] f
end Core2
end GlobalTheory.GeoTie


