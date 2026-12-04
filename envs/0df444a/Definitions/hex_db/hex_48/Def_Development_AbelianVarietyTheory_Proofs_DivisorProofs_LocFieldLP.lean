-- Prove2me | Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:27:28.051467+00:00
-- url     : https://prove2.me/theorems/db485f7e-fd1f-5850-9c1f-6610a5377b39
-- title:
--   Loc Field LP
-- statement:
--   Definitions and structural lemmas for Loc Field LP, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocFieldLP.lean

import Mathlib
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfCartan
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.LiftPair
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def rtr {m : ℕ} {J : Matrix (Fin m) (Fin m) E} (x : UA σ J) (u : UA σ J → ℂ) : UA σ J → ℂ := fun y => u (y * x)
def trSpan {G : Type} [Group G] {m : ℕ} {J : Matrix (Fin m) (Fin m) E} (L : G →* UA σ J) (f : UA σ J → ℂ) :
    Submodule ℂ (UA σ J → ℂ) :=
  Submodule.span ℂ (Set.range fun g => rtr (L g) f)
def liftSk (h : IsCMExt F E σ) {v : Pl F} (τ : E →ₐ[F] Fv F v) {m : ℕ} (J : Matrix (Fin m) (Fin m) E)
    (hJ : ∀ i j, σ (J j i) = -J i j) (hd : J.det ≠ 0) : GL (Fin m) (Fv F v) →* UA σ J :=
  GlobalTheory.SplitUnitLift.liftU h τ J (-1) (fun i j => by rw [hJ, map_neg, map_one, neg_one_mul])
    (by rw [show (J.map τ).det = τ J.det from (AlgHom.map_det τ J).symm]; exact isUnit_iff_ne_zero.2 ((map_ne_zero τ).2 hd))
def thPair {n m : ℕ} {JX : Matrix (Fin n) (Fin n) E} {JY : Matrix (Fin m) (Fin m) E}
    (om : UA σ JX × UA σ JY →* Module.End ℂ ((Fin n × Fin m → AF F) → ℂ)) (g : UA σ JX) (μ : Measure (UA σ JY))
    (𝓕 : Set (UA σ JY)) (u : UA σ JY → ℂ) (Φ : (Fin n × Fin m → AF F) → ℂ) : ℂ :=
  ∫ h in 𝓕, u h * (starRingEnd ℂ) (thetaSum F (om (g, h) Φ)) ∂μ
attribute [local instance] GlobalTheory.LocalData.complRel
local instance locFieldLP (v : Pl F) : IsNonarchimedeanLocalField (Fv F v) := GlobalTheory.LocalData.isLocalField v
def modelA {v : Pl F} (α : (Fv F v)ˣ →* ℂˣ) (n : ℕ) {m : ℕ} (h : GL (Fin m) (Fv F v))
    (Ψ : Matrix (Fin n) (Fin m) (Fv F v) → ℂ) : Matrix (Fin n) (Fin m) (Fv F v) → ℂ := fun X =>
  (α (Matrix.GeneralLinearGroup.det h) : ℂ) *
    ((GlobalTheory.SplitWeil.nabs (Fv F v) (Matrix.GeneralLinearGroup.det h) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
    Ψ (X * ((h⁻¹ : GL (Fin m) (Fv F v)) : Matrix (Fin m) (Fin m) (Fv F v))ᵀ)
end GlobalTheory.ThK.LiftPair
end


