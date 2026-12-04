-- Prove2me | solution 1 for Formalism.IndefR.FWT.rhoIs_jL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:23:46.976366+00:00
-- url     : https://prove2.me/submissions/b6b05b2e-542d-44f4-a1ae-dc815b61a418

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_54.hex_0f.Thm_Formalism_IndefR_FWT_rhoIs_rhoB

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
theorem _root_.solution {i : Fin D.R.m} {m : ℕ} (hb : HasB T.Q.c.F (Cu T κ i) m) {ρC : G →* (Cu T κ i →ₗ[T.Q.c.F] Cu T κ i)}
    (h : IsGeoAct T R κ v₀ i ρC) (σ : D.what₂.LL →+* ℂ) :
    RhoIs σ (jL T R κ v₀ i m σ) (R.HW i σ).e (actW R i σ) (chiTop R i) (rhoB D.what₂.LL hb.some ρC) := by
  rw [jL, bOr_eq hb]
  exact rhoIs_rhoB σ hb.some _ _ _ _ ρC (h.1 σ)
end Formalism.IndefR.FWT
