-- Prove2me | Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:34:46.739588+00:00
-- url     : https://prove2.me/theorems/69a5d6dd-1348-5773-a50e-3de0f838b284
-- title:
--   One Mem Fin Pt
-- statement:
--   Definitions and structural lemmas for One Mem Fin Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMemFinPt.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
namespace GlobalTheory.ThKAdm
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
variable (σ W) in

def FinPt : Set (UA σ W.J) := {g | At (fun a : AF F => a.2) (mat g - 1)}
variable (W) in

def IsLevel (L : Subgroup (UA σ W.J)) : Prop :=
  (L : Set (UA σ W.J)) ⊆ FinPt σ W ∧ ∃ U : Set (UA σ W.J), IsOpen U ∧ (1 : UA σ W.J) ∈ U ∧ U ∩ FinPt σ W ⊆ L
def IsKRep (B : Base F E) {m : ℕ} (τ : UA σ W.J → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) : Prop :=
  τ 1 = 1 ∧ (∀ k ∈ KInf σ W B.emb, ∀ k' ∈ KInf σ W B.emb, τ (k * k') = τ k * τ k') ∧
    (∀ k ∈ KInf σ W B.emb, ∀ v, ‖τ k v‖ = ‖v‖) ∧ ∀ v, ContinuousOn (fun k => τ k v) (KInf σ W B.emb)
def HasTypes (B : Base F E) (om : Rep σ Y W) {m : ℕ}
    (τ : UA σ W.J → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) (Ψ : Fn F n d) : Prop :=
  ∃ T : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] Fn F n d, (∀ k ∈ KInf σ W B.emb, ∀ v, T (τ k v) = om (1, k) (T v)) ∧
    Ψ ∈ LinearMap.range T
end GlobalTheory.ThKAdm
end


