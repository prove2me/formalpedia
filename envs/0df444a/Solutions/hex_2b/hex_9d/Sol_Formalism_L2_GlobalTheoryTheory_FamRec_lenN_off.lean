-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.lenN_off
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:36:08.019797+00:00
-- url     : https://prove2.me/submissions/a2398105-78d2-4881-8745-423e2d36c52a

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_f3.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_itD_le
import Theorems.hex_81.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lenAt_eq_zero
import Theorems.hex_5f.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_not_T_of_not_mem
import Theorems.hex_11.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_not_supp_of_not_mem
import Theorems.hex_b6.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plB_plF
import Theorems.hex_c7.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plF_plB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
section Rec
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
theorem locLe_zero' {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
    {w : HeightOneSpectrum (𝓞 K)} {A B : Submodule (𝓞 K) V} (h : DV.LocLe w 0 A B) :
    ∀ x ∈ A, ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • x ∈ B := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := h x hx
  rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hsx
  exact ⟨s, hs, hsx⟩
end Rec
end Formalism.L2.GlobalTheoryTheory.FamRec
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
theorem solution (hτ : TauNat L)
    (hoff : ∀ u w, w ∉ L.supp → (∀ u', D.what₂.places.resChar w ≠ (D.mem u').A.T) →
      DV.LocEq (D.plEq w) (L.NuLat u) (DV.MramL D u)) (u : D.what₂.Word) {z : slopeLatticeData.FinPl D.what₂.LL}
    (hz : z ∉ SOf L) : (slopeLatticeData.lenAt z (itD L u) (L.NuLat u)).toNat = 0 := by
  rw [lenAt_eq_zero z _ _ ?_]
  · rfl
  intro y hy
  have hyM : y ∈ DV.MramL D u := itD_le L hτ u hy
  obtain ⟨w, rfl⟩ : ∃ w, z = plF D w := ⟨plB D z, (plF_plB D z).symm⟩
  have hw1 := not_supp_of_not_mem L hz
  have hw2 := not_T_of_not_mem L hz
  rw [plB_plF] at hw1 hw2
  exact locLe_zero' (hoff u w hw1 hw2).2 y hyM
