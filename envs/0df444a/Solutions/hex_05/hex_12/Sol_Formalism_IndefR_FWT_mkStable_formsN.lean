-- Prove2me | solution 1 for Formalism.IndefR.FWT.mkStable_formsN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:47:46.767965+00:00
-- url     : https://prove2.me/submissions/96c1f3c7-a55f-48a0-baea-82cb0168241d

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_ec.hex_50.Thm_Formalism_IndefR_FWT_rhoB_crd
import Theorems.hex_45.hex_a3.Thm_Formalism_IndefR_FWT_mem_MK_formsN
import Theorems.hex_d7.hex_7b.Thm_Formalism_IndefR_FWT_rho_formsN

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
theorem _root_.solution (hu : JUnif T R κ v₀) (he : R.models_HW) (hg : GeoAct T R κ v₀) {i : Fin D.R.m} {m : ℕ}
    (hb : HasB T.Q.c.F (Cu T κ i) m) : (formsN T R κ v₀ i m).MKStable := fun g x => by
  obtain ⟨ρC, h⟩ := hg i
  have h1 : ∀ f, (formsN T R κ v₀ i m).ρ g (crdOr T.Q.c.F D.what₂.LL (Cu T κ i) m f) =
      crdOr T.Q.c.F D.what₂.LL (Cu T κ i) m (ρC g f) := fun f => by
    rw [rho_formsN T R κ v₀ hu he hb h, crdOr_eq hb]
    exact rhoB_crd _ ρC g f
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, (h1 f).symm⟩
  · intro hx
    obtain ⟨f, hf, rfl⟩ := (mem_MK_formsN T R κ v₀ hb x).1 hx
    exact (mem_MK_formsN T R κ v₀ hb _).2 ⟨_, h.2 g f hf, (h1 f).symm⟩
end Formalism.IndefR.FWT
