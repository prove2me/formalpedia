-- Prove2me | Definitions.hex_fc.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SingleLocalAdele
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SingleLocalAdele
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:51:52.530597+00:00
-- url     : https://prove2.me/theorems/fc9a447e-c3b5-5afa-850d-f3da9b200718
-- title:
--   Single Local Adele
-- statement:
--   Definitions and structural lemmas for Single Local Adele, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SingleLocalAdele.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_c7.hex_34.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FourierTransformBijective
import Definitions.hex_2b.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SymmetricShiftIsUnit
import Definitions.hex_0f.hex_1a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardAdditiveCharacter
import Definitions.hex_a3.hex_18.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzFunctionGeneration
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.Reformulated.B.SingleLocalAdele
open GlobalTheory.WeilM Matrix
section Local
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [Invertible (2 : K)]
  {ψ : AddChar K ℂ} {κ : Type} [Fintype κ] [DecidableEq κ]
end Local
section Global
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def sL (v : Pl F) : Fv F v →ₗ[F] AF F := (LinearMap.inr F (Ainf F) (Af F)).comp (singleFin v)
def psiK (ψ : AddChar (AF F) ℂ) (v : Pl F) : AddChar (Fv F v) ℂ := ψ.compAddMonoidHom (sL v).toAddMonoidHom
def evp {κ : Type} (v : Pl F) (w : (κ → AF F) × (κ → AF F)) : (κ → Fv F v) × (κ → Fv F v) :=
  (fun i => evFin F v (w.1 i), fun i => evFin F v (w.2 i))
variable {n d : ℕ}
def liftM (h : IsCMExt F E σ) {v : Pl F} (t : E →ₐ[F] Fv F v)
    (p : (Fin n × Fin d → Fv F v) × (Fin n × Fin d → Fv F v)) : Matrix (Fin n) (Fin d) (AE F E) :=
  Matrix.of fun i j => LinearMap.rTensor E (sL v) ((splitAlgEquiv h t).symm (p.1 (i, j), p.2 (i, j)))
variable (h : IsCMExt F E σ) {v : Pl F} (t : E →ₐ[F] Fv F v)
end Global
section Main
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
end Main
end UpperTheory.Reformulated.B.SingleLocalAdele
end


