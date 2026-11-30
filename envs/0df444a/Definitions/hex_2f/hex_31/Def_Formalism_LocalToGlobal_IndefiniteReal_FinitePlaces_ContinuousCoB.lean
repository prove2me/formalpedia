-- Prove2me | Definitions.hex_2f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ContinuousCoB
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ContinuousCoB
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T18:47:08.483242+00:00
-- url     : https://prove2.me/theorems/2f315290-f9c0-59f9-bbca-149563aa300e
-- title:
--   Continuous Co B
-- statement:
--   Definitions and structural lemmas for Continuous Co B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ContinuousCoB.lean

import Definitions.hex_57.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LinIndepOneDelta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ae.hex_fe.Thm_Formalism_IndefR_Fin_U1_conj_mkE
import Theorems.hex_9c.hex_a4.Thm_Formalism_IndefR_Fin_U1_mkE_norm
import Theorems.hex_87.hex_f7.Thm_Formalism_IndefR_Fin_U1_mkE_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Fin.U1
variable {D : D7}
section Pts
variable (δ : D.host.E) (hδ : D.sp.cm.sig δ = -δ) (hδ0 : δ ≠ 0) (Δ : D.host.F)
  (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ)
abbrev pt (a b : AF D.host.F) : AE D := mkE (F := D.host.F) δ (AF D.host.F) a b
abbrev DA (Δ : D.host.F) : AF D.host.F := algebraMap D.host.F (AF D.host.F) Δ
include hδ in
theorem cA_pt (a b : AF D.host.F) : cA D (pt δ a b) = pt δ a (-b) :=
  conj_mkE D.sp.cm.sig δ hδ (AF D.host.F) a b
include hΔ in
theorem pt_norm (a b : AF D.host.F) :
    pt δ a b * pt δ a (-b) = pt δ (a * a - DA Δ * (b * b)) 0 :=
  mkE_norm δ Δ hΔ (AF D.host.F) a b
theorem pt_one : pt (D := D) δ 1 0 = 1 := mkE_one δ (AF D.host.F)
abbrev coA : AE D →ₗ[AF D.host.F] AF D.host.F := cP D.sp.cm.sig δ hδ hδ0 D.sp.cm.deg2 (AF D.host.F)
abbrev coB : AE D →ₗ[AF D.host.F] AF D.host.F := cQ D.sp.cm.sig δ hδ hδ0 D.sp.cm.deg2 (AF D.host.F)
end Pts
section Unit
variable (δ : D.host.E) (hδ : D.sp.cm.sig δ = -δ) (hδ0 : δ ≠ 0) (Δ : D.host.F)
  (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ)
def Con (D : D7) (Δ : D.host.F) : Set (AF D.host.F × AF D.host.F) :=
  {p | p.1 * p.1 - DA Δ * (p.2 * p.2) = 1}
include hΔ in
theorem pt_mul_conj {a b : AF D.host.F} (h : a * a - DA Δ * (b * b) = 1) :
    pt (D := D) δ a b * pt δ a (-b) = 1 := by
  rw [pt_norm δ Δ hΔ, h, pt_one]
def mkUnit {a b : AF D.host.F} (h : a * a - DA Δ * (b * b) = 1) : (AE D)ˣ :=
  ⟨pt δ a b, pt δ a (-b), pt_mul_conj δ Δ hΔ h, by rw [mul_comm]; exact pt_mul_conj δ Δ hΔ h⟩
include hδ in
theorem mkUnit_mem {a b : AF D.host.F} (h : a * a - DA Δ * (b * b) = 1) : mkUnit δ Δ hΔ h ∈ FirstPropositionFrame D := by
  show pt δ a b * cA D (pt δ a b) = 1
  rw [cA_pt δ hδ]; exact pt_mul_conj δ Δ hΔ h
def mkU {a b : AF D.host.F} (h : a * a - DA Δ * (b * b) = 1) : FirstPropositionFrame D :=
  ⟨mkUnit δ Δ hΔ h, mkUnit_mem δ hδ Δ hΔ h⟩
end Unit
end Formalism.IndefR.Fin.U1
end


