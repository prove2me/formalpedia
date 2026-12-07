-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.galEps_of_art
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:45:28.42231+00:00
-- url     : https://prove2.me/submissions/fce2ea2b-cf7e-43bc-8e54-cca5159e6a9f

import Mathlib
import Definitions.hex_42.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_OneRatio
import Definitions.hex_9b.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalSplit
import Definitions.hex_f3.hex_ab.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalKappa
import Definitions.hex_50.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalEps
import Theorems.hex_56.hex_e0.Thm_DiscreteGroups_sglob_DzType_resIso_holds
import Theorems.hex_a7.hex_c4.Thm_DiscreteGroups_sglob_DzType_pow_prod_eq
import Theorems.hex_c9.hex_96.Thm_DiscreteGroups_sglob_DzType_eps_unr_split
import Theorems.hex_15.hex_48.Thm_DiscreteGroups_sglob_DzType_one_ratio
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel GlobalTheory.SmGL GlobalTheory.Whittaker
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (hA : ArtExists) (hT : TameRec) : GalEps := by
  intro E E' Ω _ _ _ _ _ _ _ _ _ _ _ _ g _ A w h w' h' i hi n hn2 hg hN a' ha' K _ _ red hr hk a ha ε hε ψ₀ h₀ ψ
    hψc hψ1 y hirr htame hdim ξ hξ hξf u hu χ₀ χ hχ hlc
  obtain ⟨c, hc⟩ := eps_unr_split h u hu
  rw [hc ε hε ψ hψc hψ1, hc ε hε ψ hψc hψ1]
  have hj := fun j => one_ratio resIso_holds hA hT g A w h w' h' i hi n hn2 hg hN a' ha' K red hr hk a ha ε hε ψ₀ h₀
    ψ hψc hψ1 y hirr htame hdim ξ hξ hξf χ₀ χ hχ hlc (c j)
  choose R hR0 hR using hj
  refine ⟨∏ j, R j, Finset.prod_pos fun j _ => hR0 j, ?_⟩
  have e : ∀ (e' : Fin u.lpDim → ℂˣ) (G : ℂ), ((∏ j, e' j : ℂˣ) : ℂ) * G ^ u.lpDim = ∏ j, ((e' j : ℂ) * G) := by
    intro e' G
    rw [Units.coe_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, e]
  exact pow_prod_eq R _ _ hR
end DiscreteGroups.sglob.DzType
