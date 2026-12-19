-- Prove2me | Definitions.hex_f1.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_PTenInd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_PTenInd
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T15:08:36.467315+00:00
-- url     : https://prove2.me/theorems/f12d8f72-2477-5be4-921b-2d25f1452120
-- title:
--   PTen Ind
-- statement:
--   Definitions and structural lemmas for PTen Ind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PTenInd.lean

import Definitions.hex_8c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_TwistIne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix
namespace UpperTheory.V.Cu2
namespace TenInd
section Mat
variable {k : Type} [Field k]
end Mat
section Gen
variable {k : Type} [Field k] {Γ Δ : Type} [Group Γ] [Group Δ]
structure TIHyp (H : Subgroup Γ) (res : Δ →* Γ) (ρ : Γ →* GL (Fin 2) k) (κ : Δ →* kˣ)
    (Gm T : Γ →* Matrix (Fin 2) (Fin 2) k) (R : Γ →* GL (Fin 4) k) (P : GL (Fin 2) k) : Prop where
  hres : ∀ h, res h ∈ H
  hgm : ∀ x, Gm x = (P : Matrix (Fin 2) (Fin 2) k) * (ρ x : Matrix (Fin 2) (Fin 2) k) *
    ((P⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)
  hrr : ∀ x, (R x : Matrix (Fin 4) (Fin 4) k) = tn (Gm x) (T x)
  hon : ∀ x ∈ H, T x 1 1 = T x 0 0 ∧ T x 1 0 = T x 0 1
  hoff : ∀ x ∉ H, T x 1 1 = -T x 0 0 ∧ T x 1 0 = -T x 0 1
  hform : ∀ x, T x 0 0 ^ 2 - T x 1 0 ^ 2 = 1
  hkap : ∀ h, (κ h : k) = T (res h) 0 0 + T (res h) 0 1
variable {H : Subgroup Γ} {res : Δ →* Γ} {ρ : Γ →* GL (Fin 2) k} {κ : Δ →* kˣ}
  {Gm T : Γ →* Matrix (Fin 2) (Fin 2) k} {R : Γ →* GL (Fin 4) k} {P : GL (Fin 2) k}
end Gen
end TenInd
end UpperTheory.V.Cu2
end


