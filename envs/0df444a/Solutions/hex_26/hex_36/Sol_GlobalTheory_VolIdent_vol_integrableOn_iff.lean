-- Prove2me | solution 1 for GlobalTheory.VolIdent.vol_integrableOn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:47:53.95795+00:00
-- url     : https://prove2.me/submissions/88111beb-b19a-4edc-9d66-3e0efc538e84

import Mathlib
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_19.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBplusNeZero
import Definitions.hex_b1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolIntegrableOnIff
import Theorems.hex_db.hex_06.Thm_GlobalTheory_VolIdent_vol_nu_eq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_81.Thm_GlobalTheory_FunObj_Vol_IsAt_haar_fund
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory GlobalTheory.VolIdent
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolIdent
theorem _root_.solution {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {t : T} (M M' : Vol G)
    (hM : M.Is t) (hM' : M'.Is t) {X : Node} (hX : X.InRange D.R.m) (f : GA D (G.V X) → ℂ)
    (hf : ∀ γ ∈ GQ (G.V X), ∀ u, f (γ * u) = f u) :
    IntegrableOn f (M.fd X) (M.ν X) ↔ IntegrableOn f (M'.fd X) (M'.ν X) := by
  obtain ⟨a1, a2, a3, a4, a5, -, a7⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D (G.V X)
  have e := vol_nu_eq M M' hM hM' X hX
  have h1 := (hM.vtx X hX).haar_fund
  have h2 := (hM'.vtx X hX).haar_fund
  rw [← e] at h2 ⊢
  have := h1.1
  exact h1.2.integrableOn_iff h2.2 fun γ g => hf γ γ.2 g
end GlobalTheory.VolIdent
