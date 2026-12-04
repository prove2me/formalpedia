-- Prove2me | Definitions.hex_37.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModTopEv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModTopEv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:25:49.156369+00:00
-- url     : https://prove2.me/theorems/3737dc81-dd6b-5476-b133-b7be06d32a4a
-- title:
--   Is Mod Top Ev
-- statement:
--   Definitions and structural lemmas for Is Mod Top Ev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsModTopEv.lean

import Mathlib
import Definitions.hex_47.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSubSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweAdelic
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.HoweNonsplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def cv (σ : E →ₐ[F] E) (v : Pl F) : Fv F v ⊗[F] E →ₐ[Fv F v] Fv F v ⊗[F] E :=
  Algebra.TensorProduct.map (AlgHom.id (Fv F v) (Fv F v)) σ
def Jv (v : Pl F) {m : ℕ} (J : Matrix (Fin m) (Fin m) E) : Matrix (Fin m) (Fin m) (Fv F v ⊗[F] E) :=
  J.map (Algebra.TensorProduct.includeRight : E →ₐ[F] Fv F v ⊗[F] E)
def liftE (v : Pl F) : Fv F v ⊗[F] E →ₗ[F] AE F E :=
  TensorProduct.map (GlobalTheory.LatVac.liftV v) LinearMap.id
instance isModTopEv (v : Pl F) : IsModuleTopology (Fv F v) (Fv F v ⊗[F] E) := ⟨rfl⟩
def IsCompIso (σ : E →ₐ[F] E) {m : ℕ} (Y : Spc F E m) (v : Pl F)
    (e : UAtGrp σ Y (evFin F v) ≃* UG (cv σ v) (Jv v Y.J)) : Prop :=
  (∀ g, (((e g : UG (cv σ v) (Jv v Y.J)) : GL (Fin m) (Fv F v ⊗[F] E)) : Matrix (Fin m) (Fin m) (Fv F v ⊗[F] E)) =
      (mat (g : UA σ Y.J)).map (compFin F E v)) ∧ Continuous e ∧ Continuous e.symm
def IsLocCo (σ : E →ₐ[F] E) {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (v : Pl F)
    (co : Darboux (symp (R := Fv F v) (cv σ v) (-1) (Jv v X.J) (Jv v W.J)) (Fin n × Fin d)) : Prop :=
  ∀ x : Matrix (Fin n) (Fin d) (Fv F v ⊗[F] E), co.e x = GlobalTheory.LatVac.locCo M.co v (x.map (liftE v))
def IsLocChr (χ : Chr F E) (v : Pl F) (χv : (Fv F v ⊗[F] E)ˣ →* Circle) : Prop :=
  ∀ a : (AE F E)ˣ, At (evFin F v) ((a : AE F E) - 1) →
    χv (Units.map (compFin F E v : AE F E →* Fv F v ⊗[F] E) a) = χ a
end GlobalTheory.HoweNonsplit


