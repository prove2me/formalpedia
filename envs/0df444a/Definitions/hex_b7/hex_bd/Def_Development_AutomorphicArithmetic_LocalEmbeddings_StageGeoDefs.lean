-- Prove2me | Definitions.hex_b7.hex_bd.Def_Development_AutomorphicArithmetic_LocalEmbeddings_StageGeoDefs
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_StageGeoDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:02:20.672412+00:00
-- url     : https://prove2.me/theorems/b7bd5946-feb6-584b-b402-86323bb901f0
-- title:
--   Stage Geo Defs
-- statement:
--   Definitions and structural lemmas for Stage Geo Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StageGeoDefs.lean

import Mathlib
import Definitions.hex_43.hex_44.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FinMatchDefs
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ComplEquivEvW
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.Grid GlobalTheory.ChainFr GlobalTheory.SquareComm GlobalTheory.FinMatch
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Geo piW chrW unifAt latAtV At SInf)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.TripleRead (thO ptO)
open GlobalTheory.AdelicU (evFin splitPrime IsSplitBasis)
open GlobalTheory.BotMatch (evW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.StageGeo
variable {D : D7}
def AUnit {v : HeightOneSpectrum (𝓞 D.host.F)} (t : D.host.E →ₐ[D.host.F] Fv D.host.F v) : Prop :=
  (∃ a ∈ D.host.AA, Valued.v (t a) = 1) ∧ ∃ z ∈ D.host.AA⁻¹, Valued.v (t z) = 1
structure IsStageGeo (ψ : AddChar (AF D.host.F) ℂ) {T : Type} {A A' WW : HSp D} (X : Tri T A A' WW) (FA : Fr A) (FA' : Fr A')
    (FW : Fr WW) (hr : A.rank + A'.rank = WW.rank) (Bs : Base D.host.F D.host.E) (Γ : Geo D.sp.cm.sig A.rank A'.rank) : Prop where

  pairA : IsPair ψ true A WW (finCongr hr) Bs Γ.V Γ.W Γ.M

  pairB : IsPair ψ false A' WW (finCongr hr) Bs Γ.V' Γ.W Γ.M'

  latA : IsLat (finCongr hr) Γ.V Γ.W X.rA.Λ X.rW.Λ

  latB : IsLat (finCongr hr) Γ.V' Γ.W X.rA'.Λ X.rW.Λ

  cartA : IsCart true FA FW (finCongr hr) Bs Γ.V Γ.W

  cartB : IsCart false FA' FW (finCongr hr) Bs Γ.V' Γ.W

  JA : Γ.V.J = (1 : D.host.E) • A.gram

  JB : Γ.V'.J = (-1 : D.host.E) • A'.gram

  measA : Γ.M.μ = X.m.map (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU A 1 JA)

  domA : Γ.M.dom = GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU A 1 JA '' X.fd

  measB : Γ.M'.μ = X.m'.map (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU A' (-1) JB)

  domB : Γ.M'.dom = GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU A' (-1) JB '' X.fd'

  basA : ∀ v : Bs.P, ((Γ.V.bas v)⁻¹).1 = -(A.gram.map (Bs.τ v) * X.rA.β.1.map (evW (Bs.τ v)))ᵀ

  basB : ∀ v : Bs.P, ((Γ.V'.bas v)⁻¹).1 = (A'.gram.map (Bs.τ v) * X.rA'.β.1.map (evW (Bs.τ v)))ᵀ

  basW : ∀ v : Bs.P, AUnit (Bs.τ v) →
    (Γ.W.bas v).1 = (X.rW.β.1.map (evW (Bs.τ v))).submatrix (finCongr hr) (finCongr hr)
end GlobalTheory.StageGeo
end


