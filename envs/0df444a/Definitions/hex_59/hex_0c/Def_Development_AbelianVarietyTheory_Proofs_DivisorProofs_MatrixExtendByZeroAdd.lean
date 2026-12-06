-- Prove2me | Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:56:53.020899+00:00
-- url     : https://prove2.me/theorems/590c020b-4ea8-5ccd-921e-1e34b082eeb3
-- title:
--   Matrix Extend By Zero Add
-- statement:
--   Definitions and structural lemmas for Matrix Extend By Zero Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixExtendByZeroAdd.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ThK.AdaptEv
def ext0 {κ ι κ₁ R : Type} [Zero R] (eq : κ ≃ ι ⊕ κ₁) (a : κ₁ → R) : κ → R :=
  fun k => Sum.elim (fun _ => 0) a (eq k)
def prodVac {κ ι κ₁ R : Type} (eq : κ ≃ ι ⊕ κ₁) (A : (ι → R) → ℂ) (φ : (κ₁ → R) → ℂ) : (κ → R) → ℂ :=
  fun x => A (fun i => x (eq.symm (Sum.inl i))) * φ (fun j => x (eq.symm (Sum.inr j)))
def restrL {κ ι κ₁ R : Type} [Zero R] (eq : κ ≃ ι ⊕ κ₁) : ((κ → R) → ℂ) →ₗ[ℂ] (κ₁ → R) → ℂ :=
  LinearMap.funLeft ℂ ℂ (ext0 eq)
end GlobalTheory.ThK.AdaptEv
namespace GlobalTheory.ThK.AdaptEv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def isoAd {n d n₁ d₁ : ℕ} (H : Plane E n n₁) (H' : Plane E d d₁) : Set (Matrix (Fin n) (Fin d) (AE F E)) :=
  {u | ∃ y, u = Matrix.vecMulVec y (incV F H'.y)} ∪ {u | ∃ z, u = Matrix.vecMulVec (incV F H.y) (incM F H'.ι *ᵥ z)}
end GlobalTheory.ThK.AdaptEv
namespace GlobalTheory.ThK.AdaptEv
end GlobalTheory.ThK.AdaptEv


