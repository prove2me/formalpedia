-- Prove2me | Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:13:26.425156+00:00
-- url     : https://prove2.me/theorems/1f0b3408-373e-5b91-a3a4-386cdde08a10
-- title:
--   Cone Bump B
-- statement:
--   Definitions and structural lemmas for Cone Bump B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBumpB.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientIdeleScaling
import Definitions.hex_41.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_10.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_four
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ConeBumpB
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.VanishLoc (liftT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Points
variable {n n₁ d d₁ : ℕ}
def uS (σ : E →ₐ[F] E) (H : Plane E n n₁) (H' : Plane E d d₁) (v : Pl F) (s : Fv F v ⊗[F] E) :
    Matrix (Fin n) (Fin d) (AE F E) :=
  cA σ (liftT v s) • Matrix.vecMulVec (incV F H.y) (incV F H'.x)
def yAt (H' : Plane E d d₁) (v : Pl F) (y : Fin n → Fv F v ⊗[F] E) : Matrix (Fin n) (Fin d) (AE F E) :=
  Matrix.vecMulVec (fun i => liftT v (y i)) (incV F H'.x)
def atV (v : Pl F) (x : Fin n → AE F E) : Fin n → Fv F v ⊗[F] E := fun i => compFin F E v (x i)
def pairV (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (v : Pl F) (x y : Fin n → Fv F v ⊗[F] E) : Fv F v ⊗[F] E :=
  x ⬝ᵥ (J.map (inclR (F := F) (Fv F v)) *ᵥ fun i => sigR (Fv F v) σ (y i))
def dispA {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} (v : Pl F) (x₀ : Fin n → E) (k : UA σ J) (t : Fv F v ⊗[F] E) :
    Fin n → Fv F v ⊗[F] E :=
  t • atV v (mat k⁻¹ *ᵥ incV F x₀) - atV v (incV F x₀)
end Points
def evS {σ : E →ₐ[F] E} {n d n₁ d₁ m m' : ℕ} {X : Spc F E n} {W : Spc F E d} (B : Base F E) (M : Model σ X W) (v : Pl F)
    (ev : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Fin n₁ × Fin d₁ → Fv F v) → ℂ) (H : Plane E n m) (H' : Plane E d m')
    (φ : (Fin n × Fin d → Fv F v) → ℂ) (s : Fv F v ⊗[F] E) : (Fin n₁ × Fin d₁ → Fv F v) → ℂ :=
  ev (locOp v (M.co.rho B.ψ (partFin v (uS σ H H' v s))) φ)
def four (v : Pl F) (ψ : AddChar (Fv F v) ℂ) [MeasurableSpace (Fv F v ⊗[F] E)] (m : Measure (Fv F v ⊗[F] E))
    (T : Fv F v ⊗[F] E → ℂ) (t : Fv F v ⊗[F] E) : ℂ :=
  ∫ s, T s * ψ (Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (t * s)) ∂m
end GlobalTheory.ConeBumpB
end


