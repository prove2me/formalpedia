-- Prove2me | solution 2 for GlobalTheory.MtIn.lvlForm_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:48:13.596331+00:00
-- url     : https://prove2.me/submissions/4dcf3f8a-d85b-4142-ac33-09e402f2ff79

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_4d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtLvlFormMemCutSp
import Theorems.hex_c3.hex_9a.Thm_GlobalTheory_MtIn_exists_lvlForm_avg
import Theorems.hex_50.hex_eb.Thm_GlobalTheory_MtIn_cutAvgL_ext
import Theorems.hex_56.hex_40.Thm_GlobalTheory_MtIn_cutAvgL_of_mem
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_11.hex_7b.Thm_Formalism_IndefR_Bridge_ClassPres_adForms_ext
import Theorems.hex_3b.hex_80.Thm_Formalism_IndefR_Bridge_ClassPres_adForms_fixed
import Theorems.hex_05.hex_6e.Thm_Formalism_IndefR_Bridge_ClassPres_coef_inj
import Theorems.hex_26.hex_61.Thm_Formalism_IndefR_Bridge_ClassPres_extMem_holds
import Theorems.hex_22.hex_de.Thm_Formalism_IndefR_Bridge_ClassPres_ext_rep
import Theorems.hex_4d.hex_cb.Thm_Formalism_IndefR_Bridge_adForms_ext
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtIn
variable {G Γ W K : Type} [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Field K] [NumberField K]
  [StarRing K] {ι : Γ →* G} {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (pres : Bridge.ClassPres ι S σ ρ J χ) {Q : Subgroup G} {ch : Q →* ℂˣ} {G₀ : Type} [Group G₀] [Fintype G₀]
  {act : Representation K G₀ S.Forms} (tie : Bridge.ActTie ι pres Q ch act) (P : Subgroup G₀) (ψ : P →* Kˣ)
namespace GlobalTheory.MtIn
theorem _root_.solution {F : G → W}
    (hF : F ∈ cutSp ι ρ J χ Q ch tie.red P ((Units.map σ.toMonoidHom).comp ψ))
    (hv : ∀ c, F (pres.y c) ∈ Set.range pres.coef) : ∃ x, F = pres.ext (lvlForm S act P ψ x).1 := by
  choose f0 hf0 using hv
  have hA := (Submodule.mem_inf.1 hF).1
  have hfix : ∀ c (g : S.Gam c), S.ρ c g (f0 c) = f0 c := by
    intro c g
    have e : pres.coef (S.ρ c g (f0 c) - f0 c) = 0 := by
      rw [map_sub, pres.coef_act, hf0, Bridge.ClassPres.adForms_fixed pres hA c g, sub_self]
    exact sub_eq_zero.1 (Bridge.ClassPres.coef_inj pres e)
  let f : S.Forms := ⟨f0, hfix⟩
  have hFf : F = pres.ext f.1 := by
    refine Bridge.ClassPres.adForms_ext pres hA (Bridge.ClassPres.extMem_holds pres f) fun c => ?_
    rw [Bridge.ClassPres.ext_rep]
    exact (hf0 c).symm
  obtain ⟨x, hx⟩ := exists_lvlForm_avg (act := act) (P := P) (ψ := ψ) f
  refine ⟨x, ?_⟩
  rw [hx, ← cutAvgL_ext pres tie P ψ f, ← hFf, cutAvgL_of_mem pres tie P ψ hF]
end GlobalTheory.MtIn
