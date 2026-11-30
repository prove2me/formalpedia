-- Prove2me | solution 1 for Formalism.IndefR.principalLevelFrame.rowRep_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:28:08.710131+00:00
-- url     : https://prove2.me/submissions/4c65c2fe-b58a-4f1c-afb0-241168fb37c8

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_fc.hex_8f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsFinTyp
import Definitions.hex_0a.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelFrame
import Theorems.hex_29.hex_0b.Thm_Formalism_IndefR_principalLevelFrame_iso_transfer
import Theorems.hex_dd.hex_1a.Thm_Formalism_IndefR_principalLevelFrame_rowRep_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHost'
variable {D : Formalism.BasicNotions.D7} {V : Formalism.BasicNotions.TH.HSp D} {n : ℕ}
variable {Sp : D.what₂.Tau → SPar} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
variable {M : Mult.DSModel V Sp} {J : Set (GA D V)} {χ : GA D V → ℂ} {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}
variable {e : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)}
namespace Formalism.IndefR.principalLevelFrame
theorem _root_.solution (P : RowPsi V n) (hc : CongConj D.host.E n) (hl : LevOK P J χ) (hS : HeckeScalar P J χ Sb)
    (c c' : Mult.IxFull θ M J χ Sb e) (hI : (rowRep P hc hl c).Iso (rowRep P hc hl c')) : c = c' := by
  apply Subtype.ext
  funext Pr d
  by_cases hH : ∃ R, Mult.Hecke₂ V J χ Sb Pr d R
  · obtain ⟨R, hR⟩ := hH
    obtain ⟨x, hx, hx0, hxt, hxh⟩ := rowRep_spec P hc hl c
    obtain ⟨x', hx', hx0', hxt', hxh'⟩ := rowRep_spec P hc hl c'
    obtain ⟨y, hy, hy0, hyt, hyh⟩ := iso_transfer hI R (pre P) (c.1 Pr d) hx hx0 hxt (hxh Pr d R hR)
    obtain ⟨a, ha⟩ := hS Pr d R hR (rowRep P hc hl c')
    have e1 : c.1 Pr d • y = a • y := hyh.symm.trans (ha y hy hyt)
    have e2 : c'.1 Pr d • x' = a • x' := (hxh' Pr d R hR).symm.trans (ha x' hx' hxt')
    exact (smul_left_injective ℂ hy0 e1).trans (smul_left_injective ℂ hx0' e2).symm
  · rw [c.2.1 Pr d hH, c'.2.1 Pr d hH]
end Formalism.IndefR.principalLevelFrame
