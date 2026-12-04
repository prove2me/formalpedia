-- Prove2me | solution 1 for Formalism.IndefR.FWT.chiVal_of_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:00:23.922999+00:00
-- url     : https://prove2.me/submissions/b56ab67b-7af3-4e3a-b621-faa2d0a6d306

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace Formalism.IndefR.FWT
theorem _root_.solution (h : ∀ PP ∈ R.Pg, ∃ z : D.what₂.LL, IsPrimitiveRoot z (Nat.card (kP PP)ˣ))
    (hf : ∀ PP ∈ R.Pg, Finite (kP PP)) : ChiVal R := by
  intro i PP hPP x
  obtain ⟨z, hz⟩ := h PP hPP
  have := hf PP hPP
  have : NeZero (Nat.card (kP PP)ˣ) := ⟨Nat.card_pos.ne'⟩
  have h1 : ((R.chi ((i : ℕ) + 1) PP x : ℂˣ) : ℂ) ^ Nat.card (kP PP)ˣ = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  obtain ⟨k, -, hk⟩ := (hz.map_of_injective D.what₂.embLL.injective).eq_pow_of_pow_eq_one h1
  exact ⟨z ^ k, by rw [map_pow, hk]⟩
end Formalism.IndefR.FWT
