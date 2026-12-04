-- Prove2me | solution 1 for Formalism.IndefR.FWT.lIntegral_topN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:02:53.327434+00:00
-- url     : https://prove2.me/submissions/1b9ffee0-c5fb-4e7f-8665-59adba48a0bf

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_05.hex_12.Thm_Formalism_IndefR_FWT_mkStable_formsN
import Theorems.hex_2b.hex_54.Thm_Formalism_IndefR_FWT_mkFull_formsN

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
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (n : Fin D.R.m → ℕ)
namespace Formalism.IndefR.FWT
theorem _root_.solution (hb : ∀ i, HasB T.Q.c.F (Cu T κ i) (n i)) (he : R.models_HW) (hu : JUnif T R κ v₀)
    (hg : GeoAct T R κ v₀) (hl : LatFull T κ) : (topN T R κ v₀ n).LIntegral := fun i =>
  ⟨isKsForm_formsN T R κ v₀ (hb i), mkFull_formsN T R κ v₀ hl (hb i), mkStable_formsN T R κ v₀ hu he hg (hb i)⟩
end Formalism.IndefR.FWT
