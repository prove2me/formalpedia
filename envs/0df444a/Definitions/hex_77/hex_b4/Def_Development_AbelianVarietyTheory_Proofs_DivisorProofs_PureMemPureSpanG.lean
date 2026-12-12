-- Prove2me | Definitions.hex_77.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureMemPureSpanG
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureMemPureSpanG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:56:32.584718+00:00
-- url     : https://prove2.me/theorems/77b48f53-22d2-57e6-be2a-aacf5393f602
-- title:
--   Pure Mem Pure Span G
-- statement:
--   Definitions and structural lemmas for Pure Mem Pure Span G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureMemPureSpanG.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivOpSpec
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaNonvanishing
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_37.hex_28.Thm_GlobalTheory_CentralLine_mk_add
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaFibMaxG
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThetaFibMax
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
def pureSpanG (M : Model σ Y W) (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop)
    (P : Submodule ℂ (SInf F (Fin n × Fin d))) : Submodule ℂ (Fn F n d) :=
  Submodule.span ℂ {Φ | ∃ f ∈ P, ∃ φ, Gd φ ∧ Φ = pure f φ}
abbrev DG (B : Base F E) (M : Model σ Y W) (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) :
    Submodule ℂ (Fn F n d) :=
  pureSpanG M Gd (M.Pol B.ψ B.emb)
section Gen
variable (M : Model σ Y W) (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop)
end Gen
end GlobalTheory.ThetaFibMaxG
namespace GlobalTheory.ThetaFibMaxG
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThetaFibMax
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
abbrev AlgG (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
    (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) : Type :=
  Algebra.adjoin ℂ (ops B om (DG B M Gd))
theorem nrG_stable (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
    (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) (N : Submodule ℂ (Fn F n d))
    (hN : GlobalTheory.ThetaFac.WStable B om (DG B M Gd) N) :
    ∀ A ∈ ops B om (DG B M Gd), ∀ x ∈ N.comap (DG B M Gd).subtype, A x ∈ N.comap (DG B M Gd).subtype := by
  rintro A (⟨γ, hγ, hex, rfl⟩ | ⟨k, hk, hk', rfl⟩) x hx
  · exact hN.lie γ hγ x.1 hx _ (derivOp _ _ hex x).2 (derivOp_spec hex x)
  · exact hN.cpt k hk x.1 hx
set_option synthInstance.maxHeartbeats 400000
instance instTowerAlgG (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
    (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) :
    IsScalarTower ℂ (AlgG B M om Gd) (DG B M Gd) := inferInstance
def NrG (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
    (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) (N : Submodule ℂ (Fn F n d))
    (hN : GlobalTheory.ThetaFac.WStable B om (DG B M Gd) N) : Submodule (AlgG B M om Gd) (DG B M Gd) :=
  subOf _ (N.comap (DG B M Gd).subtype) (nrG_stable B M om Gd N hN)
instance instModQG (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
    (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) (N : Submodule ℂ (Fn F n d))
    (hN : GlobalTheory.ThetaFac.WStable B om (DG B M Gd) N) : Module (AlgG B M om Gd) (DG B M Gd ⧸ NrG B M om Gd N hN) :=
  inferInstance
instance instModQCG (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
    (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) (N : Submodule ℂ (Fn F n d))
    (hN : GlobalTheory.ThetaFac.WStable B om (DG B M Gd) N) : Module ℂ (DG B M Gd ⧸ NrG B M om Gd N hN) :=
  inferInstance
instance instTowerQG (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
    (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) (N : Submodule ℂ (Fn F n d))
    (hN : GlobalTheory.ThetaFac.WStable B om (DG B M Gd) N) :
    IsScalarTower ℂ (AlgG B M om Gd) (DG B M Gd ⧸ NrG B M om Gd N hN) :=
  inferInstance
def iotaG (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
    (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) (N : Submodule ℂ (Fn F n d))
    (hN : GlobalTheory.ThetaFac.WStable B om (DG B M Gd) N) (φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) (hφ : Gd φ) :
    M.Pol B.ψ B.emb →ₗ[ℂ] DG B M Gd ⧸ NrG B M om Gd N hN where
  toFun f := Submodule.Quotient.mk ⟨pure f.1 φ, Submodule.subset_span ⟨f.1, f.2, φ, hφ, rfl⟩⟩
  map_add' f g := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    apply Subtype.ext
    exact (map_add (GlobalTheory.ThetaFacInf.pureL φ) f.1 g.1)
  map_smul' c f := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    exact (map_smul (GlobalTheory.ThetaFacInf.pureL φ) c f.1)
end GlobalTheory.ThetaFibMaxG
namespace GlobalTheory.ThetaFibMaxG
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThetaFibMax
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
set_option synthInstance.maxHeartbeats 400000
section Core
variable (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
  (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) (N : Submodule ℂ (Fn F n d))
  (hN : GlobalTheory.ThetaFac.WStable B om (DG B M Gd) N)
variable {B M om Gd N hN}
end Core
end GlobalTheory.ThetaFibMaxG
end


