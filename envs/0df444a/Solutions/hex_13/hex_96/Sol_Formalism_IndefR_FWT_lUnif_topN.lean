-- Prove2me | solution 1 for Formalism.IndefR.FWT.lUnif_topN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:47:45.361991+00:00
-- url     : https://prove2.me/submissions/f20b468e-a648-4034-80f5-d37b0e8f3375

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_6a.hex_f9.Thm_Formalism_IndefR_FWT_extB_indep
import Theorems.hex_83.hex_21.Thm_Formalism_IndefR_FWT_indep_bOr
import Theorems.hex_0f.hex_45.Thm_Formalism_IndefR_FWT_rhoIs_jL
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
theorem _root_.solution (hb : ∀ i, HasB T.Q.c.F (Cu T κ i) (n i)) (he : R.models_HW) (hu : JUnif T R κ v₀) (hg : GeoAct T R κ v₀) :
    (topN T R κ v₀ n).LUnif := fun i σ => by
  obtain ⟨ρC, h⟩ := hg i
  refine ⟨fun m b hm => extB_indep σ (indep_bOr T R κ v₀ hu (hb i) σ) hm, ?_, ?_⟩
  · refine top_le_iff.1 ((hu i σ).2.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨f, rfl⟩
    exact ⟨_, jL_crdOr T R κ v₀ (hb i) σ f⟩
  · have h1 := rhoIs_jL T R κ v₀ (hb i) h σ
    rw [← rho_formsN T R κ v₀ hu he (hb i) h] at h1
    exact h1
end Formalism.IndefR.FWT
