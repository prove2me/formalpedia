-- Prove2me | solution 1 for Formalism.IndefR.FWT.KapIs.eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:00:50.438249+00:00
-- url     : https://prove2.me/submissions/ed7d324f-b674-4841-af6b-5ce22282b1dd

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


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
namespace KapIs
theorem _root_.solution (h : KapIs κ) (hT : Nonempty D.what₂.Tau) : κ = kapTop D := by
  funext i
  obtain ⟨τ₀⟩ := hT
  have h1 : (κ i).aP = (kapTop D i).aP := funext fun τ => funext (h i τ).1
  have h2 : (κ i).aM = (kapTop D i).aM := funext fun τ => funext (h i τ).2.1
  have h3 : (κ i).n = (kapTop D i).n := (h i τ₀).2.2
  generalize κ i = w at *
  generalize kapTop D i = w' at *
  cases w
  cases w'
  congr
end KapIs
end Formalism.IndefR.FWT
