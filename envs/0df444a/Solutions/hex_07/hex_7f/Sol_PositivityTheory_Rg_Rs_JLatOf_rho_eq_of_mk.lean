-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JLatOf.rho_eq_of_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:28:37.730244+00:00
-- url     : https://prove2.me/submissions/025039b4-3dd8-4524-9338-acbbba42e501

import Definitions.hex_34.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_LatticeHeightZeroEq
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_9c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Module
open Formalism.UG Formalism.UG.P
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JLatOf
open PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.Rs.JLatOf
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (K : Subgroup G) (x : V) (hx : ∀ κ ∈ K, ρ κ x = x) {a b : G}
    (h : (QuotientGroup.mk a : G ⧸ K) = QuotientGroup.mk b) : ρ a x = ρ b x := by
  have hk := QuotientGroup.eq.1 h
  conv_rhs => rw [show b = a * (a⁻¹ * b) by group]
  rw [map_mul, Module.End.mul_apply, hx _ hk]
end PositivityTheory.Rg.Rs.JLatOf
