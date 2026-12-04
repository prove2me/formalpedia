-- Prove2me | solution 1 for Formalism.IndefR.FWT.jTop_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:36:44.913492+00:00
-- url     : https://prove2.me/submissions/2468d35d-eada-4556-ba32-28fba0d2df93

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
variable (T : CoreJ D)
variable [Algebra T.Q.c.F D.what₂.LL]
variable (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
namespace Formalism.IndefR.FWT
theorem _root_.solution {i : Fin D.R.m} {σ : D.what₂.LL →+* ℂ} (hσ : ¬ GoodEmb T.Q.c (res T σ))
    (hV : T.V ((i : ℕ) + 1) (resC T σ) = Wc D i) (h : JEvBarAt T R κ i σ hV) :
    ∃ v : (R.MW i σ).Vec, IsUnitV v ∧ ∀ f, evAt R i σ v (jTop T R κ v₀ i σ f) = phiBar T κ hV f := by
  have h' : ∃ hV, JEvBarAt T R κ i σ hV := ⟨hV, h⟩
  refine ⟨h'.choose_spec.choose, h'.choose_spec.choose_spec.1, fun f => ?_⟩
  rw [jTop, if_neg hσ, dif_pos h']
  exact evOr_spec h'.choose_spec.choose_spec.2 f
end Formalism.IndefR.FWT
